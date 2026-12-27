import OMAReductions.R_Erdos99_erdos_99_R3_H2_R2
import Mathlib

-- Credit: @vovakirdan
-- Credit: @ddanila for the checked strict mixed bound, reproduced below.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ad8b4e82fd8a9c8b0bee5552f01b35ebb3592173/proofs/Erdos99.erdos_99.R3.H2.R2.H2.R1.H1.R1.H2.lean

/-
# Matched diameters force a unit triangle when the minimum diameter is at least two

Credit: @vovakirdan
Source: https://www.erdosproblems.com/99
Source: https://zenodo.org/records/22768362
Source: https://pi.math.cornell.edu/~connelly/rigidity.chapter.16.pdf
Source: https://github.com/lefttosolve2/open-math-agents/pull/377268

This extends my sibling result on a rigid stress support. It works with
shared diameter endpoints. There is no lower bound on contact density
and no large cardinality assumption in regular_core.

Related earlier work: @ddanila formulated a quadratic alternative for
a matching of diameters, and @rautej1 used a force polygon, angular
velocities and polynomial arcs in that case. The projection argument
here uses a uniform Hoffman correction and compactness instead of arcs.
It gives exact feasible points with a second-order error estimate
for EVERY admissible first-order velocity.
Source: https://github.com/lefttosolve2/open-math-agents/pull/266215
Source: https://github.com/lefttosolve2/open-math-agents/pull/275740
Source: https://github.com/lefttosolve2/open-math-agents/pull/276160
Source: https://github.com/lefttosolve2/open-math-agents/pull/276512

The important geometric step is support_overlap: two rigid stresses
meet in at least two points. A path connecting a positive-tension
diameter separates the remaining long chords. A signed distance field
then rules out an isolated hinge. All active vertices synchronize.
Every remaining vertex has a full open neighborhood of independent
motions. This is a structural theorem for a hypothetical triangle-free
minimizer. It does not settle the full question.
-/

namespace RegularPacking


open Filter Metric EuclideanGeometry
open scoped InnerProductSpace Topology BigOperators

theorem forever_linear {a b : ℝ} (h : ∀ t : ℝ, 0 ≤ t → t*a ≤ b) : a ≤ 0 := by
  by_contra! hpos
  have hp := h ((|b|+1)/a) (by positivity)
  rw [div_mul_cancel₀ _ hpos.ne'] at hp
  linarith [le_abs_self b]

-- A strict finite-dimensional theorem of alternatives with a prescribed offset.
theorem strict_alternative {ι V : Type} [Fintype ι] [AddCommGroup V] [Module ℝ V]
    (F : V →ₗ[ℝ] (ι → ℝ)) (r : ι → ℝ)
    (h : ¬ ∃ x : V, ∀ i, 0 < F x i + r i) :
    ∃ μ : ι → ℝ, (∀ i, 0 ≤ μ i) ∧ 0 < ∑ i, μ i ∧
      (∀ x, (∑ i, μ i * F x i) = 0) ∧ ∑ i, μ i * r i ≤ 0 := by
  classical
  let S : Set (ι → ℝ) := {y | ∃ x, ∀ i, y i < F x i + r i}
  have ho : IsOpen S := by
    have he : S = ⋃ x : V, ⋂ i : ι, {y : ι → ℝ | y i < F x i + r i} := by
      ext y
      simp only [S, Set.mem_ofPred, Set.mem_iUnion, Set.mem_iInter]
    rw [he]
    exact isOpen_iUnion fun x => isOpen_iInter_of_finite fun i =>
      isOpen_lt (continuous_apply i) continuous_const
  have hc : Convex ℝ S := by
    rintro y ⟨x,hx⟩ z ⟨w,hw⟩ a b ha hb hab
    refine ⟨a • x + b • w, fun i => ?_⟩
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h₂ := mul_le_mul_of_nonneg_left (hw i).le hb
    rcases ha.eq_or_lt with he|ha'
    · have h' : b=1 := by linarith
      rw [← he,h']
      linarith [hw i]
    · have hh := mul_lt_mul_of_pos_left (hx i) ha'
      nlinarith only [hh,h₂,congrArg (fun t => t * r i) hab]
  have hn : (0 : ι → ℝ) ∉ S := h
  obtain ⟨f,hf⟩ := geometric_hahn_banach_open_point hc ho hn
  have hlt (x : V) (w : ι → ℝ) (hw : ∀ i, 0 < w i) : f (F x) + f r < f w := by
    have hmem : F x + r - w ∈ S := by
      refine ⟨x,fun i => ?_⟩
      simp only [Pi.sub_apply,Pi.add_apply]
      linarith [hw i]
    have hz := hf _ hmem
    rw [map_sub,map_add,map_zero] at hz
    linarith
  let e : ι → ι → ℝ := fun i j => if i=j then 1 else 0
  let μ : ι → ℝ := fun i => f (e i)
  have heq (x : ι → ℝ) : ∑ i, μ i * x i = f x := by
    have hx : (∑ i, x i • e i) = x := by
      ext j
      simp [Finset.sum_apply,e]
    calc
      _ = ∑ i, f (x i • e i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [map_smul,smul_eq_mul,mul_comm]
      _ = _ := by rw [← map_sum,hx]
  have hp (i : ι) : 0 ≤ μ i := by
    have hz : -μ i ≤ 0 := by
      apply forever_linear (b:= f (1 : ι → ℝ) - f r)
      intro t ht
      have hh := hlt 0 (1 + t • e i) (by
        intro j
        simp only [Pi.add_apply,Pi.one_apply,Pi.smul_apply,smul_eq_mul,e]
        split <;> linarith)
      rw [map_zero,map_zero,map_add,map_smul,smul_eq_mul] at hh
      unfold μ
      linarith
    linarith
  have hsum : 0 < ∑ i, μ i := by
    by_contra! hn
    have he : ∀ i, μ i = 0 := by
      intro i
      exact le_antisymm ((Finset.single_le_sum (f:=μ) (fun j _ => hp j)
        (Finset.mem_univ i)).trans hn) (hp i)
    have hz := hlt 0 1 (by intro i; simp)
    rw [map_zero,map_zero,← heq,← heq] at hz
    simp [he] at hz
  have hz (x : V) : f (F x) ≤ 0 := by
    apply forever_linear (b:=f (1 : ι → ℝ) - f r)
    intro t _
    have ht := hlt (t • x) 1 (by intro i; simp)
    rw [map_smul,map_smul,smul_eq_mul] at ht
    linarith
  refine ⟨μ,hp,hsum,?_,?_⟩
  · intro x
    rw [heq]
    have := hz (-x)
    rw [map_neg,map_neg] at this
    exact le_antisymm (hz x) (by linarith)
  · rw [heq]
    have h1 : 0 < f (1 : ι → ℝ) := by rw [← heq]; simpa using hsum
    by_contra! hpos
    have hh := hlt 0 ((f r / f 1) • (1 : ι → ℝ)) (by
      intro i
      simp only [Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]
      exact div_pos hpos h1)
    rw [map_zero,map_zero,zero_add,map_smul,smul_eq_mul,div_mul_cancel₀ _ h1.ne'] at hh
    exact (lt_irrefl _ hh)

-- A closed discrete one-form on the product of two walks has zero
-- boundary sum. Neither walk needs to be simple.
theorem rectangle_identity {V : Type} (R : V → V → Prop)
    (H W : V → V → V → ℤ) (a c b d : V)
    (hac : Relation.EqvGen R a c) (hbd : Relation.EqvGen R b d)
    (L M B D : V → ℤ)
    (hs : ∀ i j k l, R i j → R k l → Relation.EqvGen R a i → Relation.EqvGen R b k →
      H i j l - H i j k = W j k l - W i k l)
    (hb : ∀ i j, R i j → Relation.EqvGen R a i → H i j b = B j - B i)
    (hd : ∀ i j, R i j → Relation.EqvGen R a i → H i j d = D j - D i)
    (ha : ∀ k l, R k l → Relation.EqvGen R b k → W a k l = L l - L k)
    (hc : ∀ k l, R k l → Relation.EqvGen R b k → W c k l = M l - M k) :
    (D c - D a) - (B c - B a) = (M d - M b) - (L d - L b) := by
  have carry (x y) (hxy : Relation.EqvGen R x y) (hx : Relation.EqvGen R a x) :
      ∃ F : V → ℤ, F b = B y - B x ∧ F d = D y - D x ∧
        ∀ k l, R k l → Relation.EqvGen R b k → F l-F k = W y k l-W x k l := by
    induction hxy with
    | rel i j h => exact ⟨H i j,hb i j h hx,hd i j h hx,fun k l hkl hk => hs i j k l h hkl hx hk⟩
    | refl i => exact ⟨fun _ => 0,by simp,by simp,by intros; simp⟩
    | symm i j hij ih =>
      obtain ⟨F,h₁,h₂,h₃⟩ := ih (.trans _ _ _ hx (.symm _ _ hij))
      refine ⟨fun z => -F z,by dsimp only; omega,by dsimp only; omega,fun k l hkl hk => ?_⟩
      have := h₃ k l hkl hk
      dsimp only; omega
    | trans i j k hij _ ih ij =>
      obtain ⟨F,h₁,h₂,h₃⟩ := ih hx
      obtain ⟨G,g₁,g₂,g₃⟩ := ij (.trans _ _ _ hx hij)
      refine ⟨fun z => F z+G z,by dsimp only; omega,by dsimp only; omega,fun u v huv hu => ?_⟩
      have h := h₃ u v huv hu
      have g := g₃ u v huv hu
      dsimp only; omega
  obtain ⟨F,h₁,h₂,h₃⟩ := carry a c hac (.refl _)
  have he (x y) (hxy : Relation.EqvGen R x y) (hx : Relation.EqvGen R b x) :
      F y-F x = (M y-M x)-(L y-L x) := by
    induction hxy with
    | rel i j hij => rw [h₃ i j hij hx,hc i j hij hx,ha i j hij hx]
    | refl i => simp
    | symm i j hij ih =>
      have := ih (.trans _ _ _ hx (.symm _ _ hij))
      omega
    | trans i j k hij _ ih ij =>
      have := ih hx
      have h := ij (.trans _ _ _ hx hij)
      omega
  rw [← h₁,← h₂]
  exact he b d hbd (.refl _)

-- Count crossings of the positive horizontal ray. Use the same half-open
-- convention even when one endpoint lies on the horizontal line.
theorem ray_increment
    :
    ∃ J : ℝ → ℝ → ℝ → ℝ → ℤ, ∀ x y u v a b : ℝ,
      0 < a*x + b*y → 0 < a*u + b*v →
      J x y u v = (if 0 < a then (1:ℤ) else 0) *
        ((if 0 < v then 1 else 0) - (if 0 < y then 1 else 0)) := by
  classical
  let J (x y u v : ℝ) : ℤ :=
    if ∃ m : ℝ, 0 < x+m*y ∧ 0 < u+m*v
    then (if 0 < v then 1 else 0)-(if 0 < y then 1 else 0) else 0
  refine ⟨J,fun x y u v a b hx hu => ?_⟩
  by_cases ha : 0 < a
  · have hh : ∃ m : ℝ, 0 < x+m*y ∧ 0 < u+m*v := by
      refine ⟨b/a,?_,?_⟩
      · field_simp
        linarith
      · field_simp
        linarith
    simp [J,ha,hh]
  simp only [J,if_neg ha,zero_mul]
  split
  next hm =>
    obtain ⟨m,hm,hn⟩ := hm
    have h₁ : 0 < (b-a*m)*y := by nlinarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt ha) hm.le]
    have h₂ : 0 < (b-a*m)*v := by nlinarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt ha) hn.le]
    rcases (mul_pos_iff.mp h₁) with h|h
    · have h' := (pos_of_mul_pos_right h₂ h.1.le)
      simp [h.2,h']
    · have h' := neg_of_mul_pos_right h₂ h.1.le
      simp [not_lt.mpr h'.le,not_lt.mpr h.2.le]
  next => rfl

-- A terminal with outward normal proportional to (a,a*m), a=1 or -1,
-- has angular coordinate arctan(m), plus pi on the second half.
theorem terminal_index (a b m n x y : ℝ)
    (ha : a=1 ∨ a= -1) (hb : b=1 ∨ b= -1)
    (h₁ : 0 < a*(x+m*y)) (h₂ : b*(x+n*y) < 0) :
    let k := Real.arctan m + if 0 < a then 0 else Real.pi
    let l := Real.arctan n + if 0 < b then 0 else Real.pi
    k ≠ l ∧
    ((if 0 < a then (1:ℤ) else 0)-(if 0 < -b then 1 else 0)) *
      (if 0 < y then 1 else 0) = (if l < k then 1 else 0) - (if 0 < a then 0 else 1) := by
  dsimp only
  have hmn : Real.arctan m < Real.arctan n + Real.pi := by
    linarith [Real.arctan_lt_pi_div_two m, Real.neg_pi_div_two_lt_arctan n]
  have hnm : Real.arctan n < Real.arctan m + Real.pi := by
    linarith [Real.arctan_lt_pi_div_two n, Real.neg_pi_div_two_lt_arctan m]
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  · have hh : 0 < (m-n)*y := by nlinarith
    rcases mul_pos_iff.mp hh with ⟨hl,hy⟩|⟨hl,hy⟩
    · have hlt := Real.arctan_strictMono (show n < m by linarith)
      norm_num [hy,hlt,hlt.ne']
    · have hlt := Real.arctan_strictMono (show m < n by linarith)
      norm_num [not_lt.mpr hy.le,not_lt.mpr hlt.le,hlt.ne]
  · norm_num [hmn.ne,not_lt.mpr hmn.le]
  · norm_num [hnm.ne',hnm]
  · have hh : 0 < (n-m)*y := by nlinarith
    rcases mul_pos_iff.mp hh with ⟨hl,hy⟩|⟨hl,hy⟩
    · have hlt := Real.arctan_strictMono (show m < n by linarith)
      norm_num [hy,hlt.ne,not_lt.mpr hlt.le]
    · have hlt := Real.arctan_strictMono (show n < m by linarith)
      norm_num [not_lt.mpr hy.le,hlt.ne',hlt]

-- When a boundary vertex is fixed, all differences to other vertices
-- stay in one open half-plane. This turns the ray sum into endpoint data.
theorem boundary_separation {V Z : Type} (A : Set V) (R : V → V → Prop)
    (X Y : V → ℝ) (P : Z → V) (a m key : Z → ℝ)
    (hr : ∀ i j, R i j → i ∈ A ∧ j ∈ A)
    (hc : ∀ i j k l, R i j → R k l → ¬ Relation.EqvGen R i k →
      ∃ s t : ℝ, ∀ p, p=i ∨ p=j → ∀ q, q=k ∨ q=l →
        0 < s*(X p-X q)+t*(Y p-Y q))
    (hP : ∀ z, P z ∈ A) (ha : ∀ z, a z=1 ∨ a z= -1)
    (hk : ∀ z, key z = Real.arctan (m z) + if 0 < a z then 0 else Real.pi)
    (hs : ∀ z, ∀ p ∈ A, P z ≠ p →
      0 < a z*((X (P z)-X p)+m z*(Y (P z)-Y p))) :
    (∀ i j, key i=key j → P i=P j) ∧
    (∀ i j k l, key i < key j → key j < key k → key k < key l →
      Relation.EqvGen R (P i) (P k) → Relation.EqvGen R (P j) (P l) →
        Relation.EqvGen R (P i) (P j)) := by
  classical
  let Z₀ (p q : V) : ℤ := if 0 < Y p-Y q then 1 else 0
  let L (i : Z) (q : V) := (if 0 < a i then (1:ℤ) else 0)*Z₀ (P i) q
  let B (j : Z) (p : V) := (if 0 < -a j then (1:ℤ) else 0)*Z₀ p (P j)
  have hid (i j) (hne : P i ≠ P j) : key i ≠ key j ∧
      L i (P j) - B j (P i) = (if key j < key i then 1 else 0) -
        (if 0 < a i then 0 else 1) := by
    rw [hk i,hk j]
    unfold L B
    rw [← sub_mul]
    exact terminal_index _ _ _ _ _ _ (ha i) (ha j) (hs i _ (hP j) hne)
      (by linarith only [hs j _ (hP i) hne.symm])
  refine ⟨fun i j he => Classical.byContradiction (fun hn => (hid i j hn).1 he),?_⟩
  intro i j k l hij hjk hkl hik hjl
  by_contra hbad
  have hdis (x y) (hx : Relation.EqvGen R (P i) x) (hy : Relation.EqvGen R (P j) y) :
      ¬Relation.EqvGen R x y := fun h =>
    hbad (.trans _ _ _ hx (.trans _ _ _ h (.symm _ _ hy)))
  have hne (x y) (hx : Relation.EqvGen R (P i) x) (hy : Relation.EqvGen R (P j) y) :
      x ≠ y := by
    rintro rfl
    exact hdis _ _ hx hy (.refl _)
  obtain ⟨J,hJ⟩ := ray_increment
  let H (u v p : V) := J (X u-X p) (Y u-Y p) (X v-X p) (Y v-Y p)
  let W (p u v : V) := J (X p-X u) (Y p-Y u) (X p-X v) (Y p-Y v)
  have hsquare (u v x y) (hu : R u v) (hx : R x y)
      (h₁ : Relation.EqvGen R (P i) u) (h₂ : Relation.EqvGen R (P j) x) :
      H u v y - H u v x = W v x y-W u x y := by
    obtain ⟨s,t,ht⟩ := hc u v x y hu hx (hdis u x h₁ h₂)
    have hux := ht u (.inl rfl) x (.inl rfl)
    have huy := ht u (.inl rfl) y (.inr rfl)
    have hvx := ht v (.inr rfl) x (.inl rfl)
    have hvy := ht v (.inr rfl) y (.inr rfl)
    dsimp only [H,W]
    rw [hJ _ _ _ _ _ _ huy hvy,hJ _ _ _ _ _ _ hux hvx,
      hJ _ _ _ _ _ _ hvx hvy,hJ _ _ _ _ _ _ hux huy]
    ring
  have hh (z) (hz : Relation.EqvGen R (P j) (P z))
      (u v) (hu : R u v) (h₁ : Relation.EqvGen R (P i) u) :
      H u v (P z) = B z v-B z u := by
    have hpos (x) (hx : x ∈ A) (h : Relation.EqvGen R (P i) x) :
        0 < -a z*(X x-X (P z))+(-a z*m z)*(Y x-Y (P z)) := by
      linarith only [hs z _ hx (hne x _ h hz).symm]
    have hux := hpos u (hr u v hu).1 h₁
    have hvx := hpos v (hr u v hu).2 (.trans _ _ _ h₁ (.rel _ _ hu))
    unfold H B Z₀
    rw [hJ _ _ _ _ _ _ hux hvx,mul_sub]
  have hw (z) (hz : Relation.EqvGen R (P i) (P z))
      (u v) (hu : R u v) (h₁ : Relation.EqvGen R (P j) u) :
      W (P z) u v = L z v-L z u := by
    have hpos (x) (hx : x ∈ A) (h : Relation.EqvGen R (P j) x) :
        0 < a z*(X (P z)-X x)+(a z*m z)*(Y (P z)-Y x) := by
      linarith only [hs z _ hx (hne _ x hz h)]
    have hux := hpos u (hr u v hu).1 h₁
    have hvx := hpos v (hr u v hu).2 (.trans _ _ _ h₁ (.rel _ _ hu))
    unfold W L Z₀
    rw [hJ _ _ _ _ _ _ hux hvx,mul_sub]
  have hb := rectangle_identity R H W _ _ _ _ hik hjl (L i) (L k) (B j) (B l)
    hsquare (hh j (.refl _)) (hh l hjl) (hw i (.refl _)) (hw k hik)
  have h₀ := (hid i j (hne _ _ (.refl _) (.refl _))).2
  have h₁ := (hid i l (hne _ _ (.refl _) hjl)).2
  have h₂ := (hid k j (hne _ _ hik (.refl _))).2
  have h₃ := (hid k l (hne _ _ hik hjl)).2
  rw [if_neg (not_lt.mpr hij.le)] at h₀
  rw [if_neg (not_lt.mpr (hij.trans (hjk.trans hkl)).le)] at h₁
  rw [if_pos hjk] at h₂
  rw [if_neg (not_lt.mpr hkl.le)] at h₃
  omega

-- A block of a noncrossing partition, restricted to any nonempty finite
-- set of terminals, occupies an interval. Choose the latest block start.
theorem terminal_interval {Z V : Type} (R : V → V → Prop) (P : Z → V) (key : Z → ℝ)
    (htie : ∀ i j, key i=key j → P i=P j)
    (hnc : ∀ i j k l, key i < key j → key j < key k → key k < key l →
      Relation.EqvGen R (P i) (P k) → Relation.EqvGen R (P j) (P l) →
        Relation.EqvGen R (P i) (P j))
    (S : Finset Z) (hne : S.Nonempty) :
    ∃ z ∈ S, ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S,
      Relation.EqvGen R (P z) (P i) → Relation.EqvGen R (P z) (P k) →
      key i ≤ key j → key j ≤ key k → Relation.EqvGen R (P z) (P j) := by
  classical
  let T := S.filter fun i => ∀ j ∈ S, Relation.EqvGen R (P i) (P j) → key i ≤ key j
  have ht (x) (hx : x ∈ S) : ∃ y ∈ T, Relation.EqvGen R (P x) (P y) := by
    let B := S.filter fun y => Relation.EqvGen R (P x) (P y)
    obtain ⟨y,hy,hmin⟩ := Finset.exists_min_image B key
      (show B.Nonempty from ⟨x,Finset.mem_filter.mpr ⟨hx,.refl _⟩⟩)
    obtain ⟨hys,he⟩ := Finset.mem_filter.mp hy
    refine ⟨y,Finset.mem_filter.mpr ⟨hys,?_⟩,he⟩
    exact fun j hj h => hmin j (Finset.mem_filter.mpr ⟨hj,.trans _ _ _ he h⟩)
  obtain ⟨x,hx⟩ := hne
  obtain ⟨y,hy,_⟩ := ht x hx
  obtain ⟨z,hz,hmax⟩ := Finset.exists_max_image T key ⟨y,hy⟩
  obtain ⟨hzs,hmin⟩ := Finset.mem_filter.mp hz
  refine ⟨z,hzs,?_⟩
  intro i hi j hj k _ hei hek hij hjk
  obtain ⟨w,hw,hew⟩ := ht j hj
  have hwz := hmax w hw
  have hzj := (hmin _ hi hei).trans hij
  rcases hwz.eq_or_lt with he|hl
  · rw [← htie _ _ he]
    exact .symm _ _ hew
  rcases hzj.eq_or_lt with he|hm
  · rw [htie _ _ he]
    exact .refl _
  rcases hjk.eq_or_lt with he|hn
  · rw [htie _ _ he]
    exact hek
  have ho := hnc w z j k hl hm hn (.symm _ _ hew) hek
  exact .trans _ _ _ (.symm _ _ ho) (.symm _ _ hew)

-- Vanishing mass and first moment exclude a strictly separated
-- positive and negative part. This is used on external diameter forces.
theorem ordered_moments {I : Type} [Fintype I] (m r : I → ℝ)
    (h : ∀ i j, 0 < r i → r j < 0 → m j < m i)
    (h₀ : ∑ i, r i = 0) (h₁ : ∑ i, m i * r i = 0) : ∀ i, r i=0 := by
  classical
  by_cases hn : ∃ i, r i < 0
  · obtain ⟨i,hi⟩ := hn
    let S := Finset.univ.filter fun j => r j < 0
    obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image S m
      ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
    have hj' := (Finset.mem_filter.mp hj).2
    have hp (k) : 0 ≤ (m k-m j)*r k := by
      rcases lt_trichotomy (r k) 0 with hl|he|hg
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr
          (hmax _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl⟩))) hl.le
      · simp [he]
      · exact mul_nonneg (sub_nonneg.mpr (h k j hg hj').le) hg.le
    have hz : (∑ k, (m k-m j)*r k) = 0 := by
      simp only [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,h₁,h₀,mul_zero,sub_zero]
    have hnp (k) : r k ≤ 0 := by
      by_contra! hpos
      have hh := Finset.single_le_sum (f:=fun i => (m i-m j)*r i)
        (fun i _ => hp i) (Finset.mem_univ k)
      exact (mul_pos (sub_pos.mpr (h k j hpos hj')) hpos).not_ge (hh.trans_eq hz)
    intro k
    have hh := Finset.single_le_sum (f:=fun i => -r i)
      (fun i _ => neg_nonneg.mpr (hnp i)) (Finset.mem_univ k)
    rw [Finset.sum_neg_distrib,h₀,neg_zero] at hh
    exact le_antisymm (hnp k) (neg_nonpos.mp hh)
  · push Not at hn
    intro k
    exact le_antisymm ((Finset.single_le_sum (f:=r) (fun i _ => hn i)
      (Finset.mem_univ k)).trans_eq h₀) (hn k)

-- The two horizontal and vertical balance laws, summed over a component,
-- force both ends of each positive diameter into a single component.
theorem chords_connected {V I : Type} [Fintype I] (R : V → V → Prop)
    (P : I × Bool → V) (key : I × Bool → ℝ) (m g : I → ℝ)
    (hp : ∀ i, 0 < g i)
    (htie : ∀ i j, key i=key j → P i=P j)
    (hnc : ∀ i j k l, key i < key j → key j < key k → key k < key l →
      Relation.EqvGen R (P i) (P k) → Relation.EqvGen R (P j) (P l) →
        Relation.EqvGen R (P i) (P j))
    (hord : ∀ i j s, key (i,s) < key (j,s) ↔ m i < m j)
    (hsep : ∀ i j, key (i,true) < key (j,false))
    (hbal : ∀ f : V → ℝ, (∀ a b, R a b → f a=f b) →
      (∑ i, g i*(f (P (i,true))-f (P (i,false)))) = 0 ∧
      (∑ i, m i*(g i*(f (P (i,true))-f (P (i,false))))) = 0) :
    ∀ x y, Relation.EqvGen R (P x) (P y) := by
  classical
  have hedge (i : I) : Relation.EqvGen R (P (i,true)) (P (i,false)) := by
    by_contra hb
    let S := Finset.univ.filter fun z : I × Bool =>
      ¬Relation.EqvGen R (P (z.1,true)) (P (z.1,false))
    have hmem {j : I} (s : Bool)
        (hj : ¬Relation.EqvGen R (P (j,true)) (P (j,false))) : (j,s) ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩
    obtain ⟨z,hz,hint⟩ := terminal_interval R P key htie hnc S ⟨(i,true),hmem _ hb⟩
    let f (u) : ℝ := if Relation.EqvGen R (P z) u then 1 else 0
    have hc (u v) (h : Relation.EqvGen R u v) : f u = f v := by
      have hh : Relation.EqvGen R (P z) u ↔ Relation.EqvGen R (P z) v :=
        ⟨fun h' => .trans _ _ _ h' h,fun h' => .trans _ _ _ h' (.symm _ _ h)⟩
      simp only [f,hh]
    have hm := hbal f (fun u v huv => hc u v (.rel _ _ huv))
    let r (j : I) := g j * (f (P (j,true))-f (P (j,false)))
    have hd (j) (hj : r j ≠ 0) :
        ¬Relation.EqvGen R (P (j,true)) (P (j,false)) := by
      intro h
      exact hj (by dsimp only [r]; rw [hc _ _ h, sub_self,mul_zero])
    have hsign (j k) (hj : 0 < r j) (hk : r k < 0) : m k < m j := by
      have ha := hd j hj.ne'
      have hb := hd k hk.ne
      have hv : f (P (j,false)) < f (P (j,true)) :=
        sub_pos.mp (pos_of_mul_pos_right hj (hp j).le)
      have hw : f (P (k,true)) < f (P (k,false)) :=
        sub_neg.mp (neg_of_mul_neg_right hk (hp k).le)
      have hj' : Relation.EqvGen R (P z) (P (j,true)) := by
        by_contra hh
        simp only [f,if_neg hh] at hv
        split at hv <;> norm_num at hv
      have hk' : Relation.EqvGen R (P z) (P (k,false)) := by
        by_contra hh
        simp only [f,if_neg hh] at hw
        split at hw <;> norm_num at hw
      by_contra hn
      have hle : key (j,true) ≤ key (k,true) := le_of_not_gt (fun h => hn ((hord _ _ _).mp h))
      have hh := hint _ (hmem true ha) _ (hmem true hb) _ (hmem false hb)
        hj' hk' hle (hsep k k).le
      exact hb (.trans _ _ _ (.symm _ _ hh) hk')
    have he := ordered_moments m r hsign hm.1 hm.2 z.1
    have hdiff : f (P (z.1,true))=f (P (z.1,false)) :=
      sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (hp z.1).ne')
    have hne := (Finset.mem_filter.mp hz).2
    have hf : f (P z) = 1 := if_pos (.refl _)
    have h₁ : f (P (z.1,true)) = 1 ∧ f (P (z.1,false)) = 1 := by
      rcases z with ⟨j,s⟩
      cases s
      · exact ⟨hdiff.trans hf,hf⟩
      · exact ⟨hf,hdiff.symm.trans hf⟩
    have hr (u) (hu : f (P u)=1) : Relation.EqvGen R (P z) (P u) := by
      by_contra h
      simp [f,h] at hu
    exact hne (.trans _ _ _ (.symm _ _ (hr _ h₁.1)) (hr _ h₁.2))
  have hfirst (i j) (h : m i < m j) : Relation.EqvGen R (P (i,true)) (P (j,true)) :=
    hnc (i,true) (j,true) (i,false) (j,false)
      ((hord i j true).mpr h) (hsep _ _) ((hord i j false).mpr h) (hedge i) (hedge j)
  have hall (i j) : Relation.EqvGen R (P (i,true)) (P (j,true)) := by
    rcases lt_trichotomy (m i) (m j) with h|h|h
    · exact hfirst i j h
    · have he : key (i,true)=key (j,true) :=
        le_antisymm (le_of_not_gt (fun h' => h.not_gt ((hord _ _ _).mp h')))
          (le_of_not_gt (fun h' => h.not_lt ((hord _ _ _).mp h')))
      rw [htie _ _ he]
      exact .refl _
    · exact .symm _ _ (hfirst j i h)
  have hhalf (i) (s : Bool) : Relation.EqvGen R (P (i,true)) (P (i,s)) := by
    cases s
    · exact hedge i
    · exact .refl _
  rintro ⟨i,s⟩ ⟨j,t⟩
  exact .trans _ _ _ (.symm _ _ (hhalf i s)) (.trans _ _ _ (hall i j) (hhalf j t))

-- Elementary cyclic order on terminal slots. The strict relation is
-- expressed using an arbitrary cut of the circle.
theorem next_in_order {Z : Type} (k : Z → ℝ) (C : Z → Z → Z → Prop)
    (hc : ∀ a b c, C a b c ↔
      k a < k b ∧ k b < k c ∨ k b < k c ∧ k c < k a ∨ k c < k a ∧ k a < k b)
    (S : Finset Z) (x : Z) (h : ∃ w ∈ S, w ≠ x)
    (hi : Function.Injective k) :
    ∃ y ∈ S, y ≠ x ∧ ∀ z ∈ S, ¬ C x z y := by
  classical
  by_cases hp : ∃ w ∈ S, k x < k w
  · obtain ⟨w,hw,hl⟩ := hp
    obtain ⟨y,hy,hmin⟩ := Finset.exists_min_image (S.filter fun i => k x < k i)
      k ⟨w,Finset.mem_filter.mpr ⟨hw,hl⟩⟩
    obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hy
    refine ⟨y,ha,fun he => hb.ne' (congrArg k he),?_⟩
    intro z hz hcz
    obtain h₁|h₂|h₃ := (hc _ _ _).mp hcz
    · exact h₁.2.not_ge (hmin z (Finset.mem_filter.mpr ⟨hz,h₁.1⟩))
    · linarith
    · linarith
  push Not at hp
  obtain ⟨w,hw,hne⟩ := h
  obtain ⟨y,hy,hmin⟩ := Finset.exists_min_image S k ⟨w,hw⟩
  have hh : k y < k x := lt_of_le_of_lt (hmin _ hw)
    (lt_of_le_of_ne (hp w hw) (mt (@hi w x) hne))
  refine ⟨y,hy,fun he => hh.ne (congrArg k he),?_⟩
  intro z hz hcz
  have hl := hp z hz
  have hu := hmin z hz
  rw [hc] at hcz
  rcases hcz with ha|ha|ha <;> linarith

theorem order_swap {Z : Type} {k : Z → ℝ} {C : Z → Z → Z → Prop}
    (hc : ∀ a b c, C a b c ↔
      k a < k b ∧ k b < k c ∨ k b < k c ∧ k c < k a ∨ k c < k a ∧ k a < k b)
    (hi : Function.Injective k) (a b c : Z) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    C a b c ∨ C a c b := by
  have ha := mt (@hi a b) hab
  have hb := mt (@hi b c) hbc
  have hd := mt (@hi c a) hca
  rw [hc,hc]
  grind

theorem cyclic_successor {Z : Type} [Fintype Z] (k : Z → ℝ) (C : Z → Z → Z → Prop)
    (hc : ∀ a b c, C a b c ↔
      k a < k b ∧ k b < k c ∨ k b < k c ∧ k c < k a ∨ k c < k a ∧ k a < k b)
    (hi : Function.Injective k) (op : Z → Z)
    (ho : ∀ a, op (op a) = a) (hn : ∀ a, op a ≠ a)
    (hp : ∀ a b c, C (op a) (op b) (op c) ↔ C a b c) :
    ∃ σ : Equiv.Perm Z, (∀ a, σ a ≠ a) ∧ (∀ a b, ¬ C a b (σ a)) ∧
      ∀ a, σ (op a) = op (σ a) := by
  classical
  choose s h using fun x => next_in_order k C hc Finset.univ x
    ⟨op x,Finset.mem_univ _,hn x⟩ hi
  have hs (x) := (h x).2.1
  have hadj (x z) := (h x).2.2 z (Finset.mem_univ _)
  have hinj : Function.Injective s := by
    intro a b he
    by_contra ht
    have hh : b ≠ s a := he.symm ▸ (hs b).symm
    rcases order_swap hc hi a b (s a) ht hh (hs a) with h₁|h₂
    · exact hadj _ _ h₁
    · apply hadj b a
      rw [← he,hc]
      rw [hc] at h₂
      tauto
  let σ : Equiv.Perm Z := Equiv.ofBijective s (Finite.injective_iff_bijective.mp hinj)
  refine ⟨σ,hs,hadj,?_⟩
  intro a
  change s (op a) = op (s a)
  by_contra hne
  have hinjop : Function.Injective op := Function.LeftInverse.injective ho
  have hh : op (s a) ≠ op a := mt (@hinjop _ _) (hs a)
  rcases order_swap hc hi _ _ _ (hs (op a)).symm hne hh with he|he
  · have hg := (hp _ _ _).mpr he
    rw [ho,ho] at hg
    exact hadj _ _ hg
  · exact hadj _ _ he

-- In a nonnegative vector, find the consecutive zero slots on either
-- side of one positive slot, allowing the arc to wrap around the cut.
theorem positive_arc {Z : Type} [Fintype Z] (k : Z → ℝ) (C : Z → Z → Z → Prop)
    (hc : ∀ a b c, C a b c ↔
      k a < k b ∧ k b < k c ∨ k b < k c ∧ k c < k a ∨ k c < k a ∧ k a < k b)
    (hi : Function.Injective k) (f : Z → ℝ) (hf : ∀ i, 0 ≤ f i)
    (u : Z) (hu : 0 < f u)
    (hs : ∃ a b, f a = 0 ∧ f b = 0 ∧ a ≠ b) :
    ∃ a b, f a = 0 ∧ f b = 0 ∧ C a u b ∧ ∀ i, C a i b → 0 < f i := by
  classical
  let S := Finset.univ.filter fun i => f i=0
  obtain ⟨x,y,hx,hy,hne⟩ := hs
  have h : ∃ w ∈ S, w ≠ u :=
    ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩,by rintro rfl; linarith⟩
  obtain ⟨b,hb,hbu,hnext⟩ := next_in_order k C hc S u h hi
  let rev (i j k : Z) := C k j i
  have hr (a b c) : rev a b c ↔
      -k a < -k b ∧ -k b < -k c ∨ -k b < -k c ∧ -k c < -k a ∨ -k c < -k a ∧ -k a < -k b := by
    unfold rev
    rw [hc]
    grind
  have hir : Function.Injective (fun i => -k i) := by
    intro i j he; exact hi (neg_injective he)
  obtain ⟨a,ha,hau,hprev⟩ := next_in_order (fun i => -k i) rev hr S u h hir
  have hback (j) (hj : f j=0) : ¬ C a j u :=
    hprev _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)
  have hfront (j) (hj : f j=0) : ¬ C u j b :=
    hnext _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)
  have haa := (Finset.mem_filter.mp ha).2
  have hbb := (Finset.mem_filter.mp hb).2
  have hab : a ≠ b := by
    rintro rfl
    have hh (j) (hj : f j=0) : j = a := by
      by_contra hj'
      have hju : j ≠ u := by rintro rfl; linarith
      rcases order_swap hc hi a j u (Ne.symm hj') hju hau.symm with ht|ht
      · exact hback _ hj ht
      · apply hfront _ hj
        rw [hc]
        rw [hc] at ht
        tauto
    exact hne ((hh x hx).trans (hh y hy).symm)
  have hmid : C a u b := by
    rcases order_swap hc hi a u b hau hbu.symm hab.symm with ht|ht
    · exact ht
    · exact (hback b hbb ht).elim
  refine ⟨a,b,haa,hbb,hmid,?_⟩
  intro i hci
  by_contra! hle
  have he := le_antisymm hle (hf i)
  have h1 := hback _ he
  have h2 := hfront _ he
  have h3 : k i ≠ k u := by intro ht; rw [hi ht] at he; linarith
  rw [hc] at h1 h2 hci hmid
  grind

-- An elementary positivity test. Reduce the support of a nonnegative
-- vector without increasing its quadratic energy.
theorem peel_energy {Z : Type} [Fintype Z] (B : (Z → ℝ) → (Z → ℝ) → ℝ)
    (hs : ∀ f g, B f g = B g f)
    (hl : ∀ f g u (t : ℝ), B (f+t • g) u = B f u+t*B g u)
    (hconst : ∀ g, B 1 g = 0)
    (hpeel : ∀ f : Z → ℝ, (∀ i, 0 ≤ f i) → (∃ i, 0 < f i) →
      ∃ h : Z → ℝ, (∃ i, 0 < h i) ∧ (∀ i, f i = 0 → h i = 0) ∧
        ∀ w : Z → ℝ, (∀ i, 0 ≤ w i) → (∀ i, f i = 0 → w i = 0) → 0 ≤ B h w)
    (f : Z → ℝ) : 0 ≤ B f f := by
  classical
  let S := fun u : Z → ℝ => Finset.univ.filter (fun i => 0 < u i)
  have hz (v) : B 0 v = 0 := by
    have := hl 0 0 v 1
    simp at this
    exact this
  have hh (n : ℕ) (u : Z → ℝ) (hu : ∀ i, 0 ≤ u i) (hsu : (S u).card ≤ n) :
      0 ≤ B u u := by
    induction n using Nat.strong_induction_on generalizing u with
    | h n ih =>
    by_cases hp : ∃ i, 0 < u i
    · obtain ⟨v,⟨j,hj⟩,hzero,hv⟩ := hpeel u hu hp
      obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image (S v) (fun k => u k / v k)
        ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
      have hi' := (Finset.mem_filter.mp hi).2
      let t := u i / v i
      have ht : 0 ≤ t := div_nonneg (hu _) hi'.le
      let w := u + (-t) • v
      have he (k) : w k = u k - t*v k := by simp [w,sub_eq_add_neg]
      have hzw (k) (hk : u k=0) : w k=0 := by rw [he,hk,hzero k hk,mul_zero,sub_zero]
      have hw (k) : 0 ≤ w k := by
        rw [he,sub_nonneg]
        by_cases h : 0 < v k
        · exact (le_div_iff₀ h).mp (hmin k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
        · exact (mul_nonpos_of_nonneg_of_nonpos ht (le_of_not_gt h)).trans (hu k)
      have hiu : 0 < u i := lt_of_le_of_ne (hu i) (by
        intro h
        exact hi'.ne' (hzero i h.symm))
      have hiw : w i = 0 := by rw [he,show t*v i=u i from div_mul_cancel₀ _ hi'.ne',sub_self]
      have hsub : S w ⊂ S u := by
        refine ⟨?_,?_⟩
        · intro k hk
          have hp := (Finset.mem_filter.mp hk).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_of_le_of_ne (hu k)
            (fun he => hp.ne' (hzw k he.symm))⟩
        · intro h
          have hn := (Finset.mem_filter.mp (h
            (show i ∈ S u from Finset.mem_filter.mpr ⟨Finset.mem_univ _,hiu⟩))).2
          exact hn.ne' hiw
      have hr := ih _ (lt_of_lt_of_le (Finset.card_lt_card hsub) hsu) w hw le_rfl
      have ha : B w w = B u w+(-t)*B v w := hl _ _ _ _
      have hb : B w u = B u u+(-t)*B v u := hl _ _ _ _
      have h₁ := mul_nonneg ht (hv w hw hzw)
      have h₂ := mul_nonneg ht (hv u hu (fun _ h => h))
      linarith only [hs w u,hr,ha,hb,h₁,h₂]
    · push Not at hp
      have he : u=0 := funext fun i => le_antisymm (hp i) (hu i)
      rw [he,hz]
  let t := ∑ i, |f i|
  have ht (i) : 0 ≤ (f+t • (1:Z → ℝ)) i := by
    have h : |f i| ≤ t := Finset.single_le_sum (f:=fun i => |f i|)
      (fun i _ => abs_nonneg _) (Finset.mem_univ _)
    simp only [Pi.add_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]
    linarith [neg_le_abs (f i)]
  have he := hh _ (f+t • 1) ht le_rfl
  rw [hl,hconst,mul_zero,add_zero,hs,hl,hconst,mul_zero,add_zero] at he
  exact he

-- The two open sign regions of an affine cut are separated by zeros
-- on the boundary. The positive part is then a valid peeling direction.
theorem cap_direction {Z : Type} (B : (Z → ℝ) → (Z → ℝ) → ℝ)
    (hs : ∀ f g, B f g = B g f)
    (hl : ∀ f g u (t : ℝ), B (f+t • g) u = B f u+t*B g u)
    (f H : Z → ℝ) (hh : ∀ g, B H g = 0)
    (hzero : ∀ i, f i=0 → H i ≤ 0)
    (hpos : ∃ i, 0 < H i)
    (hsep : ∀ u v : Z → ℝ, (∀ i, 0 ≤ u i) → (∀ i, 0 ≤ v i) →
      (∀ i, 0 < u i → 0 < H i) → (∀ i, 0 < v i → H i < 0) → 0 ≤ B u v)
    (hnz : ∀ i, H i=0 → f i=0) :
    ∃ h : Z → ℝ, (∃ i, 0 < h i) ∧ (∀ i, f i = 0 → h i = 0) ∧
        ∀ w : Z → ℝ, (∀ i, 0 ≤ w i) → (∀ i, f i = 0 → w i = 0) → 0 ≤ B h w := by
  let u := fun i => max (H i) 0
  let v := fun i => max (-H i) 0
  obtain ⟨i,hi⟩ := hpos
  refine ⟨u,⟨i,hi.trans_le (le_max_left _ _)⟩,fun j hj => max_eq_right (hzero j hj),?_⟩
  intro w hw hz
  let r := fun j => if 0 < H j then w j else 0
  let s := fun j => if H j < 0 then w j else 0
  have hh₁ : H + (1:ℝ) • v = u := by
    ext j
    simp only [Pi.add_apply,one_smul,u,v]
    rcases le_total (H j) 0 with h|h
    · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]; ring
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]; ring
  have hh₂ : r + (1:ℝ) • s = w := by
    ext j
    simp only [one_smul,Pi.add_apply,r,s]
    rcases lt_trichotomy (H j) 0 with h|h|h
    · simp [h,not_lt.mpr h.le]
    · simp [h,hz j (hnz j h)]
    · simp [h,not_lt.mpr h.le]
  have hu (j) : 0 < u j → 0 < H j := by simp [u]
  have hv (j) : 0 < v j → H j < 0 := by simp [v]
  have hr (j) : 0 < r j → 0 < H j := by unfold r; split <;> intro h <;> first | assumption | linarith
  have ht (j) : 0 < s j → H j < 0 := by unfold s; split <;> intro h <;> first | assumption | linarith
  have hp := hsep u s (fun j => le_max_right _ _)
    (by intro j; unfold s; split; exact hw _; exact le_rfl) hu ht
  have hq := hsep r v (by intro j; unfold r; split; exact hw _; exact le_rfl)
    (fun j => le_max_right _ _) hr hv
  have h₁ : B u r = B v r := by rw [← hh₁,hl,hh,zero_add,one_mul]
  have h₂ : B u w = B r u + B s u := by rw [← hh₂,hs,hl,one_mul]
  linarith only [hs u r,hs v r,hs u s,hp,hq,h₁,h₂]

-- Polygon stress positivity in the boundary-cable / diagonal-strut case.
-- See Connelly, Theorem 16.11, for the convex polygon setting.
-- Source: https://pi.math.cornell.edu/~connelly/rigidity.chapter.16.pdf
-- We only need an inequality. Strip off a nonnegative affine cap on a
-- positive run between two zeros and use the crossed terms on its two sides.
theorem convex_boundary_energy {Z : Type} [Fintype Z]
    (k : Z → ℝ) (C : Z → Z → Z → Prop)
    (hc : ∀ a b c, C a b c ↔
      k a < k b ∧ k b < k c ∨ k b < k c ∧ k c < k a ∨ k c < k a ∧ k a < k b)
    (hi : Function.Injective k)
    (σ : Equiv.Perm Z) (hadj : ∀ i j, ¬ C i j (σ i))
    (X Y : Z → ℝ) (hvar : ∃ i j, X i ≠ X j)
    (hconv : ∀ a i b, C a i b → 0 < (X i-X a)*(Y b-Y a)-(Y i-Y a)*(X b-X a))
    (B : (Z → ℝ) → (Z → ℝ) → ℝ)
    (hs : ∀ f g, B f g = B g f)
    (hl : ∀ f g u (t : ℝ), B (f+t • g) u = B f u+t*B g u)
    (hconst : ∀ g, B 1 g = 0)
    (hx : ∀ g, B X g = 0) (hy : ∀ g, B Y g = 0)
    (hfar : ∀ u v : Z → ℝ, (∀ i, 0 ≤ u i) → (∀ i, 0 ≤ v i) →
      (∀ i j, 0 < u i → 0 < v j → i ≠ j ∧ σ i ≠ j ∧ σ j ≠ i) → 0 ≤ B u v)
    (f : Z → ℝ) : 0 ≤ B f f := by
  have ha (d s t : ℝ) (H : Z → ℝ)
      (he : ∀ i, H i = d + s*X i + t*Y i) (g) : B H g = 0 := by
    have hh : H = ((0 : Z → ℝ)+d • (1:Z → ℝ)+s • X)+t • Y := by
      ext i
      simp [he]
    have hz : B 0 g = 0 := by
      have := hl 0 0 g 1
      simp at this
      exact this
    rw [hh,hl,hl,hl,hx,hy,hconst,hz]
    ring
  apply peel_energy B hs hl hconst _ f
  intro u hu hpos
  obtain ⟨j,hj⟩ := hpos
  by_cases htwo : ∃ a b, u a=0 ∧ u b=0 ∧ a ≠ b
  · obtain ⟨a,b,ha₀,hb₀,hmid,hpos⟩ := positive_arc k C hc hi u hu j hj htwo
    have hab : a ≠ b := by
      intro he; rw [he,hc] at hmid; grind
    let H (i) := (X i-X a)*(Y b-Y a)-(Y i-Y a)*(X b-X a)
    have hh := ha (Y a*X b-X a*Y b) (Y b-Y a) (X a-X b) H
      (by intro i; unfold H; ring)
    have hcomp (i) (hi₁ : i ≠ a) (hi₂ : i ≠ b) : C a i b ∨ C b i a := by
      rcases order_swap hc hi a i b hi₁.symm hi₂ hab.symm with h|h
      · exact Or.inl h
      · right; rw [hc]; rw [hc] at h; tauto
    have hneg (i) (h : C b i a) : H i < 0 := by
      have := hconv b i a h
      unfold H
      linarith
    have hp (i) (hh : 0 < H i) : C a i b := by
      by_cases h₁ : i=a
      · simp [H,h₁] at hh
      by_cases h₂ : i=b
      · simp [H,h₂,mul_comm] at hh
      exact (hcomp i h₁ h₂).resolve_right (fun h => (hneg i h).not_ge hh.le)
    have hn (i) (hh : H i < 0) : C b i a := by
      by_cases h₁ : i=a
      · simp [H,h₁] at hh
      by_cases h₂ : i=b
      · simp [H,h₂,mul_comm] at hh
      exact (hcomp i h₁ h₂).resolve_left (fun h => hh.not_ge (hconv a i b h).le)
    refine cap_direction B hs hl u H hh ?_ ⟨j,hconv a j b hmid⟩ ?_ ?_
    · intro i he
      exact le_of_not_gt (fun h => (hpos i (hp i h)).ne' he)
    · intro r s hr hs' h₁ h₂
      apply hfar r s hr hs'
      intro i l hi hl
      have hia := hp i (h₁ i hi)
      have hlb := hn l (h₂ l hl)
      have h₃ := hadj i b
      have h₄ := hadj l a
      rw [hc] at hia hlb h₃ h₄
      grind
    · intro i he
      by_cases h₁ : i=a
      · rwa [h₁]
      by_cases h₂ : i=b
      · rwa [h₂]
      rcases hcomp _ h₁ h₂ with h|h
      · exact ((show 0 < H i from hconv _ _ _ h).ne' he).elim
      · exact ((hneg _ h).ne he).elim
  · by_cases hz : ∃ a, u a=0
    · obtain ⟨a,ha₀⟩ := hz
      obtain ⟨p,q,hpq⟩ := hvar
      have hn : ∃ j, X j ≠ X a := by
        by_contra! h
        exact hpq ((h p).trans (h q).symm)
      obtain ⟨i,hi⟩ := hn
      let H := fun t => (X i-X a)*(X t-X a)
      have hh := ha (-(X i-X a)*X a) (X i-X a) 0 H (by intro t; unfold H; ring)
      refine ⟨H,⟨i,by unfold H; exact mul_self_pos.mpr (sub_ne_zero.mpr hi)⟩,?_,
        fun w _ _ => (hh w).ge⟩
      intro z hz
      have he : z=a := by
        by_contra h
        exact htwo ⟨z,a,hz,ha₀,h⟩
      simp [H,he]
    · exact ⟨1,⟨j,by simp⟩,fun i he => (hz ⟨i,he⟩).elim,fun w _ _ => (hconst w).ge⟩

theorem no_closed_interval {Z : Type} (k : Z → ℝ) (C : Z → Z → Z → Prop)
    (hc : ∀ a b c, C a b c ↔
      k a < k b ∧ k b < k c ∨ k b < k c ∧ k c < k a ∨ k c < k a ∧ k a < k b)
    (hi : Function.Injective k) (op : Z → Z)
    (ho : ∀ a, op (op a)=a) (hn : ∀ a, op a ≠ a)
    (hp : ∀ a b c, C (op a) (op b) (op c) ↔ C a b c)
    {a b} (hab : k a < k b) :
    ∃ i, (k a < k i ∧ k i ≤ k b) ∧ ¬(k a < k (op i) ∧ k (op i) ≤ k b) := by
  by_contra! h
  have hh (i) (ha : k a < k i) (hb : k i ≤ k b) :
      k a < k (op i) ∧ k (op i) ≤ k b := by
    exact h i ⟨ha,hb⟩
  have h₁ := hh b hab le_rfl
  have h₂ : k (op b) < k b := lt_of_le_of_ne h₁.2 (mt (@hi _ _) (hn b))
  have ht : C b a (op b) := (hc _ _ _).mpr (Or.inr (Or.inl ⟨h₁.1,h₂⟩))
  have hu := (hp _ _ _).mpr ht
  rw [ho,hc] at hu
  have hv : k a < k (op a) ∧ k (op a) ≤ k b := by grind
  have := hh (op a) hv.1 hv.2
  rw [ho] at this
  exact lt_irrefl _ this.1

-- The three groups of chords are AB, AC and BC, with A,B,C
-- consecutive arcs. Every two different groups have positive cross product.
theorem ordered_groups {Z : Type} [Fintype Z] (k : Z → ℝ) (C : Z → Z → Z → Prop)
    (hc : ∀ a b c, C a b c ↔
      k a < k b ∧ k b < k c ∨ k b < k c ∧ k c < k a ∨ k c < k a ∧ k a < k b)
    (hi : Function.Injective k) (op : Z → Z)
    (ho : ∀ a, op (op a)=a) (hn : ∀ a, op a ≠ a)
    (hp : ∀ a b c, C (op a) (op b) (op c) ↔ C a b c)
    {a b c} (hab : k a < k b) (hbc : k b < k c)
    (A B X Y W : Finset Z)
    (ha : ∀ i, i ∈ A ↔ k a < k i ∧ k i ≤ k b)
    (hb : ∀ i, i ∈ B ↔ k b < k i ∧ k i ≤ k c)
    (hx : ∀ i, i ∈ X ↔ i ∈ A ∧ op i ∈ B)
    (hy : ∀ i, i ∈ Y ↔ i ∈ A ∧ op i ∉ A ∧ op i ∉ B)
    (hw : ∀ i, i ∈ W ↔ i ∈ B ∧ op i ∉ A ∧ op i ∉ B) :
    (∀ i ∈ X, ∀ j ∈ Y, C i j (op i)) ∧ (∀ i ∈ X, ∀ j ∈ W, C i j (op i)) ∧
    (∀ i ∈ Y, ∀ j ∈ W, C i j (op i)) ∧
    ((X.Nonempty ∧ Y.Nonempty) ∨ (X.Nonempty ∧ W.Nonempty) ∨ (Y.Nonempty ∧ W.Nonempty)) := by
  have hxy (i) (hi' : i ∈ X) (j) (hj : j ∈ Y ∨ j ∈ W) : C i j (op i) := by
    obtain ⟨h₁,h₂⟩ := (hx _).mp hi'
    have h₃ : j ∈ A ∨ j ∈ B :=
      hj.elim (fun h => Or.inl ((hy _).mp h).1) (fun h => Or.inr ((hw _).mp h).1)
    have h₄ : op j ∉ A ∧ op j ∉ B :=
      hj.elim (fun h => ((hy _).mp h).2) (fun h => ((hw _).mp h).2)
    have hij : i ≠ j := by rintro rfl; exact h₄.2 h₂
    have hji : j ≠ op i := by
      intro he
      rw [he,ho] at h₄
      exact h₄.1 h₁
    rcases order_swap hc hi i j (op i) hij hji (hn i) with h|h
    · exact h
    · have hnot := (hp _ _ _).mpr h
      rw [ho,hc] at hnot
      rw [ha] at h₁
      rw [hb] at h₂
      rw [ha,hb] at h₄
      grind
  have hyw (i) (hi' : i ∈ Y) (j) (hj : j ∈ W) : C i j (op i) := by
    obtain ⟨ha',ht,hu⟩ := (hy _).mp hi'
    have hb' := ((hw _).mp hj).1
    rw [ha] at ha' ht
    rw [hb] at hb' hu
    rw [hc]
    grind
  refine ⟨fun i hi j hj => hxy i hi j (.inl hj),fun i hi j hj => hxy i hi j (.inr hj),hyw,?_⟩
  have hleft : X.Nonempty ∨ Y.Nonempty := by
    obtain ⟨i,hi',hj⟩ := no_closed_interval k C hc hi op ho hn hp hab
    have hm := (ha _).mpr hi'
    by_cases h : op i ∈ B
    · exact Or.inl ⟨i,(hx _).mpr ⟨hm,h⟩⟩
    · exact Or.inr ⟨i,(hy _).mpr ⟨hm,mt (ha _).mp hj,h⟩⟩
  have hright : X.Nonempty ∨ W.Nonempty := by
    obtain ⟨i,hi',hj⟩ := no_closed_interval k C hc hi op ho hn hp hbc
    have hm := (hb _).mpr hi'
    by_cases h : op i ∈ A
    · exact Or.inl ⟨op i,(hx _).mpr ⟨h,by rw [ho]; exact hm⟩⟩
    · exact Or.inr ⟨i,(hw _).mpr ⟨hm,h,mt (hb _).mp hj⟩⟩
  have hwrap : Y.Nonempty ∨ W.Nonempty := by
    obtain ⟨i,hi',hj⟩ := no_closed_interval k C hc hi op ho hn hp (hab.trans hbc)
    have hn₁ : op i ∉ A := by rw [ha]; grind
    have hn₂ : op i ∉ B := by rw [hb]; grind
    rcases le_or_gt (k i) (k b) with h|h
    · exact Or.inl ⟨i,(hy _).mpr ⟨(ha _).mpr ⟨hi'.1,h⟩,hn₁,hn₂⟩⟩
    · exact Or.inr ⟨i,(hw _).mpr ⟨(hb _).mpr ⟨h,hi'.2⟩,hn₁,hn₂⟩⟩
  tauto

theorem chord_sum_flip {Z : Type} (op : Z → Z) (ho : ∀ i, op (op i)=i)
    (u : Z → ℝ) (hu : ∀ i, u (op i)= -u i)
    (S T : Finset Z) (he : ∀ i, i ∈ S ↔ op i ∈ T) :
    (∑ i ∈ S, u i) = -(∑ i ∈ T, u i) := by
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_bij (fun i _ => op i)
    (fun i h => (he i).mp h) (fun _ _ _ _ h => Function.LeftInverse.injective ho h)
    (fun j hj => ⟨op j,(he _).mpr (by rwa [ho]),ho j⟩) ?_
  intro i _
  simp [hu]

theorem chord_sum_groups {Z : Type} (op : Z → Z) (ho : ∀ i, op (op i)=i)
    (u : Z → ℝ) (hu : ∀ i, u (op i)= -u i)
    (A B X Y : Finset Z) (hd : ∀ i ∈ A, i ∉ B)
    (hx : ∀ i, i ∈ X ↔ i ∈ A ∧ op i ∈ B)
    (hy : ∀ i, i ∈ Y ↔ i ∈ A ∧ op i ∉ A ∧ op i ∉ B) :
    (∑ i ∈ A, u i) = (∑ i ∈ X, u i) + (∑ i ∈ Y, u i) := by
  classical
  let S := A.filter fun i => op i ∈ A
  have hh : (∑ i ∈ S, u i) = 0 := by
    have := chord_sum_flip op ho u hu S S (by intro i; simp [S,ho,and_comm])
    linarith
  let T := A.filter fun i => op i ∉ A
  have ht : A=S ∪ T := by ext i; simp only [S,T,Finset.mem_union,Finset.mem_filter]; tauto
  have hst : Disjoint S T := by
    rw [Finset.disjoint_left]
    exact fun i hi hj => (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hi).2
  have hxy : T=X ∪ Y := by
    ext i
    simp only [T,Finset.mem_filter,Finset.mem_union,hx,hy]
    have := hd (op i)
    tauto
  have hdxy : Disjoint X Y := by
    rw [Finset.disjoint_left]
    exact fun i hi hj => ((hy _).mp hj).2.2 ((hx _).mp hi).2
  rw [ht,Finset.sum_union hst,hh,zero_add,hxy,Finset.sum_union hdxy]

theorem sum_sweep {Z : Type} [Fintype Z] (k : Z → ℝ) (u : Z → ℝ)
    (a b : Z) (h : k a ≤ k b) :
    (∑ i : Z, if k i ≤ k b then u i else 0) -
      (∑ i : Z, if k i ≤ k a then u i else 0) =
      ∑ i ∈ Finset.univ.filter (fun i => k a < k i ∧ k i ≤ k b), u i := by
  rw [← Finset.sum_sub_distrib,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> grind

theorem sweep_groups {Z : Type} [Fintype Z] (k : Z → ℝ)
    (op : Z → Z) (ho : ∀ i, op (op i)=i)
    (u : Z → ℝ) (hu : ∀ i, u (op i)= -u i)
    (U : Z → ℝ) (he : ∀ t, U t = ∑ i : Z, if k i ≤ k t then u i else 0)
    {a b c} (hab : k a < k b) (hbc : k b < k c)
    (A B X Y W : Finset Z)
    (ha : ∀ i, i ∈ A ↔ k a < k i ∧ k i ≤ k b)
    (hb : ∀ i, i ∈ B ↔ k b < k i ∧ k i ≤ k c)
    (hx : ∀ i, i ∈ X ↔ i ∈ A ∧ op i ∈ B)
    (hy : ∀ i, i ∈ Y ↔ i ∈ A ∧ op i ∉ A ∧ op i ∉ B)
    (hw : ∀ i, i ∈ W ↔ i ∈ B ∧ op i ∉ A ∧ op i ∉ B) :
    U b-U a = (∑ i ∈ X,u i)+(∑ i ∈ Y,u i) ∧
    U c-U b = -(∑ i ∈ X,u i)+(∑ i ∈ W,u i) := by
  classical
  have hd (i) (ha' : i ∈ A) (hb' : i ∈ B) :=
    ((hb i).mp hb').1.not_ge ((ha i).mp ha').2
  let X' := B.filter fun i => op i ∈ A
  have hf : (∑ i ∈ X', u i) = -(∑ i ∈ X, u i) :=
    chord_sum_flip op ho u hu X' X (by intro i; simp [hx,X',ho,and_comm])
  have ha' : Finset.univ.filter (fun i => k a < k i ∧ k i ≤ k b) = A := by
    ext i; simp [ha]
  have hb' : Finset.univ.filter (fun i => k b < k i ∧ k i ≤ k c) = B := by
    ext i; simp [hb]
  constructor
  · rw [he,he,sum_sweep k u a b hab.le,ha']
    exact chord_sum_groups op ho u hu A B X Y hd hx hy
  · rw [he,he,sum_sweep k u b c hbc.le,hb',← hf]
    exact chord_sum_groups op ho u hu B A X' W (fun i hi hj => hd i hj hi)
      (fun i => Finset.mem_filter) (by intro i; rw [hw]; tauto)

theorem cross_group_positive {Z : Type} (x y : Z → ℝ) (A B : Finset Z)
    (h : ∀ i ∈ A, ∀ j ∈ B, 0 < x i*y j-y i*x j) :
    let d := (∑ i ∈ A,x i)*(∑ j ∈ B,y j) - (∑ i ∈ A,y i)*(∑ j ∈ B,x j)
    0 ≤ d ∧ (A.Nonempty → B.Nonempty → 0 < d) := by
  have he : (∑ i ∈ A,x i)*(∑ j ∈ B,y j) - (∑ i ∈ A,y i)*(∑ j ∈ B,x j) =
      ∑ i ∈ A, ∑ j ∈ B, (x i*y j-y i*x j) := by
    simp only [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul]
  dsimp only
  rw [he]
  exact ⟨Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj => (h i hi j hj).le,
    fun ha hb => Finset.sum_pos (fun i hi => Finset.sum_pos (fun j hj => h i hi j hj) hb) ha⟩

-- Integrating antipodal, angularly ordered force vectors produces a
-- strictly convex polygon. Partition each determinant into the three
-- types of diameters running between its consecutive arcs.
theorem force_polygon {Z : Type} [Fintype Z] (k : Z → ℝ) (C : Z → Z → Z → Prop)
    (hc : ∀ a b c, C a b c ↔
      k a < k b ∧ k b < k c ∨ k b < k c ∧ k c < k a ∨ k c < k a ∧ k a < k b)
    (hi : Function.Injective k) (op : Z → Z)
    (ho : ∀ a, op (op a)=a) (hn : ∀ a, op a ≠ a)
    (hp : ∀ a b c, C (op a) (op b) (op c) ↔ C a b c)
    (x y X Y : Z → ℝ) (hx : ∀ i, x (op i)= -x i) (hy : ∀ i, y (op i)= -y i)
    (hxy : ∀ i j, C i j (op i) → 0 < x i*y j-y i*x j)
    (hu : ∀ t, X t = ∑ i : Z, if k i ≤ k t then x i else 0)
    (hv : ∀ t, Y t = ∑ i : Z, if k i ≤ k t then y i else 0) :
    ∀ a b c, C a b c → 0 < (X b-X a)*(Y c-Y a)-(Y b-Y a)*(X c-X a) := by
  classical
  have ht (a b c) (hab : k a < k b) (hbc : k b < k c) :
      0 < (X b-X a)*(Y c-Y a)-(Y b-Y a)*(X c-X a) := by
    let A := Finset.univ.filter fun i => k a < k i ∧ k i ≤ k b
    let B := Finset.univ.filter fun i => k b < k i ∧ k i ≤ k c
    let R := A.filter fun i => op i ∈ B
    let S := A.filter fun i => op i ∉ A ∧ op i ∉ B
    let T := B.filter fun i => op i ∉ A ∧ op i ∉ B
    have ha (i) : i ∈ A ↔ k a < k i ∧ k i ≤ k b := by simp [A]
    have hb (i) : i ∈ B ↔ k b < k i ∧ k i ≤ k c := by simp [B]
    have hr (i) : i ∈ R ↔ i ∈ A ∧ op i ∈ B := Finset.mem_filter
    have hs (i) : i ∈ S ↔ i ∈ A ∧ op i ∉ A ∧ op i ∉ B := Finset.mem_filter
    have hm (i) : i ∈ T ↔ i ∈ B ∧ op i ∉ A ∧ op i ∉ B := Finset.mem_filter
    obtain ⟨h₁,h₂,h₃,hne⟩ :=
      ordered_groups k C hc hi op ho hn hp hab hbc A B R S T ha hb hr hs hm
    have hp₁ := cross_group_positive x y R S (fun i hi j hj => hxy i j (h₁ _ hi _ hj))
    have hp₂ := cross_group_positive x y R T (fun i hi j hj => hxy i j (h₂ _ hi _ hj))
    have hp₃ := cross_group_positive x y S T (fun i hi j hj => hxy i j (h₃ _ hi _ hj))
    obtain ⟨hx₁,hx₂⟩ := sweep_groups k op ho x hx X hu hab hbc A B R S T ha hb hr hs hm
    obtain ⟨hy₁,hy₂⟩ := sweep_groups k op ho y hy Y hv hab hbc A B R S T ha hb hr hs hm
    rw [show (X b-X a)*(Y c-Y a)-(Y b-Y a)*(X c-X a) =
      (X b-X a)*(Y c-Y b)-(Y b-Y a)*(X c-X b) by ring,hx₁,hx₂,hy₁,hy₂]
    rcases hne with ⟨hR,hS⟩|⟨hR,hT⟩|⟨hS,hT⟩
    · linarith only [hp₁.2 hR hS,hp₂.1,hp₃.1]
    · linarith only [hp₁.1,hp₂.2 hR hT,hp₃.1]
    · linarith only [hp₁.1,hp₂.1,hp₃.2 hS hT]
  intro a b c h
  rcases (hc _ _ _).mp h with h|h|h
  · exact ht a b c h.1 h.2
  · linarith only [ht b c a h.1 h.2]
  · linarith only [ht c a b h.1 h.2]

theorem force_primitive {Z : Type} [Fintype Z] (k : Z → ℝ) (C : Z → Z → Z → Prop)
    (hc : ∀ a b c, C a b c ↔
      k a < k b ∧ k b < k c ∨ k b < k c ∧ k c < k a ∨ k c < k a ∧ k a < k b)
    (hi : Function.Injective k) (op : Z → Z)
    (ho : ∀ a, op (op a)=a) (σ : Equiv.Perm Z)
    (hne : ∀ a, σ a ≠ a) (hadj : ∀ a b, ¬C a b (σ a))
    (x : Z → ℝ) (hx : ∀ i, x (op i)= -x i)
    (X : Z → ℝ) (hu : ∀ t, X t = ∑ i : Z, if k i ≤ k t then x i else 0) :
    ∀ i, X (σ i)-X i=x (σ i) := by
  classical
  intro i
  have hn : k (σ i) ≠ k i := mt (@hi _ _) (hne i)
  have he (j) := (mt (hc i j (σ i)).mpr) (hadj i j)
  rw [hu,hu]
  rcases lt_or_gt_of_ne hn with h|h
  · have hm : (∑ j : Z, if k j ≤ k (σ i) then x j else 0) = x (σ i) := by
      rw [Finset.sum_eq_single (σ i)]
      · simp
      · intro j _ hj
        have hne : k j ≠ k (σ i) := mt (@hi _ _) hj
        exact if_neg (by have := he j; grind)
      · simp
    have hz : (∑ j : Z, if k j ≤ k i then x j else 0)=0 := by
      have hh (j) : k j ≤ k i := by have := he j; grind
      simp only [if_pos (hh _)]
      have := chord_sum_flip op ho x hx Finset.univ Finset.univ (by simp)
      linarith
    rw [hm,hz,sub_zero]
  · rw [sum_sweep k x i (σ i) h.le]
    have hs : Finset.univ.filter (fun j => k i < k j ∧ k j ≤ k (σ i)) = {σ i} := by
      ext j
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
      constructor
      · intro hh
        apply hi
        have := he j
        grind
      · rintro rfl
        exact ⟨h,le_rfl⟩
    rw [hs,Finset.sum_singleton]

theorem antipodal_difference {Z : Type} (op : Z → Z) (σ : Equiv.Perm Z)
    (hc : ∀ i, σ (op i)=op (σ i)) (f : Z → ℝ) (i : Z) :
    f (op i)-f (op (σ.symm i)) = f (op i)-f (σ.symm (op i)) := by
  rw [← σ.injective (show σ (op (σ.symm i))=σ (σ.symm (op i)) by simp [hc])]

theorem summation_drops {Z H : Type} [Fintype Z] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (σ : Equiv.Perm Z) (r : Z → H) (f : Z → ℝ) :
    (∑ i, (f i-f (σ.symm i)) • r i) = ∑ i, f i • (r i-r (σ i)) := by
  simp only [sub_smul,smul_sub,Finset.sum_sub_distrib]
  congr 1
  simpa only [Equiv.symm_apply_apply] using
    (Equiv.sum_comp σ (fun j => f (σ.symm j) • r j)).symm

theorem remote_loads {Z H : Type} [Fintype Z] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (σ : Equiv.Perm Z) (r : Z → H)
    (hr : ∀ i j, i ≠ j → ⟪r i-r (σ i),r j-r (σ j)⟫_ℝ ≤ 0)
    (u v : Z → ℝ) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (h : ∀ i, 0 < u i → 0 < v i → False) :
    ⟪∑ i, (u i-u (σ.symm i)) • r i,∑ i, (v i-v (σ.symm i)) • r i⟫_ℝ ≤ 0 := by
  rw [summation_drops,summation_drops,sum_inner]
  apply Finset.sum_nonpos
  intro i _
  rw [real_inner_smul_left,inner_sum]
  by_cases hi : u i=0
  · simp [hi]
  apply mul_nonpos_of_nonneg_of_nonpos (hu i)
  apply Finset.sum_nonpos
  intro j _
  rw [inner_smul_right]
  rcases (hv j).eq_or_lt with he|hg
  · rw [← he,zero_mul]
  · have hn : i ≠ j := by
      rintro rfl
      exact h i (lt_of_le_of_ne (hu i) (Ne.symm hi)) hg
    exact mul_nonpos_of_nonneg_of_nonpos hg.le (hr i j hn)

-- The dual energy has positive off-diagonal entries away from the boundary
-- cycle. The two orientations of the current have been averaged.
theorem circuit_energy {Z H : Type} [Fintype Z] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (σ : Equiv.Perm Z) (op : Z → Z)
    (ho : ∀ i, op (op i)=i) (hc : ∀ i, σ (op i)=op (σ i))
    (r : Z → H) (b : Z → ℝ) (hb : ∀ i, 0 < b i)
    (hr : ∀ i j, i ≠ j → ⟪r i-r (σ i),r j-r (σ j)⟫_ℝ ≤ 0) :
    ∃ B : (Z → ℝ) → (Z → ℝ) → ℝ,
      (∀ f g, B f g = B g f) ∧
      (∀ f g u (t : ℝ), B (f+t • g) u = B f u+t*B g u) ∧
      (∀ g, B 1 g = 0) ∧
      (∀ u v : Z → ℝ, (∀ i, 0 ≤ u i) → (∀ i, 0 ≤ v i) →
        (∀ i j, 0 < u i → 0 < v j → i ≠ j ∧ σ i ≠ j ∧ σ j ≠ i) → 0 ≤ B u v) ∧
      (∀ X x : Z → ℝ, (∀ i, X i-X (σ.symm i)=2*b i*x i) →
        (∀ i, b (op i)*x (op i)= -(b i*x i)) →
        (∀ i, ⟪∑ j, (2*b j*x j) • r j,r i-r (op i)⟫_ℝ=x i) →
        ∀ g, B X g = 0) ∧
      (∀ F z : Z → ℝ, (∀ i, F i-F (σ.symm i)=2*b i*z i) →
        (∀ i, b (op i)*z (op i)= -(b i*z i)) →
        B F F = 2*((∑ i, b i*z i^2)-‖∑ j, (2*b j*z j) • r j‖^2)) := by
  let d (f : Z → ℝ) (i) := f i-f (σ.symm i)
  let W (f : Z → ℝ) := ∑ i, d f i • r i
  let B (f g : Z → ℝ) := (∑ i, d f i*d g i/(2*b i)) -
    ⟪W f,W g⟫_ℝ - ⟪W (f ∘ op),W (g ∘ op)⟫_ℝ
  have hw (f g : Z → ℝ) (t : ℝ) : W (f+t • g) = W f + t • W g := by
    unfold W
    rw [Finset.smul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_smul,← add_smul]
    congr 1
    simp only [d,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have hwap (f : Z → ℝ) (h : ∀ i, d f (op i) = -d f i) : W (f ∘ op) = - W f := by
    dsimp only [W]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have he : d (f ∘ op) i = -d f i := (antipodal_difference op σ hc f i).trans (h i)
    rw [he,neg_smul]
  have hwk (X x : Z → ℝ) (hd : ∀ i, X i-X (σ.symm i)=2*b i*x i)
      (hx : ∀ i, b (op i)*x (op i)= -(b i*x i)) :
      W X = (∑ j, (2*b j*x j) • r j) ∧ W (X ∘ op) = -W X := by
    refine ⟨Finset.sum_congr rfl fun j _ => by rw [← hd], hwap X ?_⟩
    intro i
    unfold d
    rw [hd,hd,mul_assoc,hx]
    ring
  refine ⟨B,?_,?_,?_,?_,?_,?_⟩
  · intro f g
    dsimp only [B]
    rw [real_inner_comm (W g) (W f), real_inner_comm (W (g ∘ op)) (W (f ∘ op))]
    simp only [mul_comm (d f _)]
  · intro f g u t
    have he : (f+t • g) ∘ op = f ∘ op + t • (g ∘ op) := rfl
    have hterm (i) :
        d (f+t • g) i*d u i/(2*b i) = d f i*d u i/(2*b i)+t*(d g i*d u i/(2*b i)) := by
      simp only [d,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      ring
    dsimp only [B]
    simp only [hterm,Finset.sum_add_distrib,← Finset.mul_sum,he,hw,inner_add_left,
      real_inner_smul_left]
    ring
  · intro g
    simp [B,W,d]
  · intro u v hu hv hsep
    have hterm (i) : d u i*d v i/(2*b i)=0 := by
      have hh (i j) (hn : i=j ∨ σ i=j ∨ σ j=i) : u i*v j=0 := by
        by_cases hi : u i=0
        · rw [hi,zero_mul]
        by_cases hj : v j=0
        · rw [hj,mul_zero]
        obtain ⟨h1,h2,h3⟩ := hsep i j (lt_of_le_of_ne (hu i) (Ne.symm hi))
          (lt_of_le_of_ne (hv j) (Ne.symm hj))
        tauto
      dsimp only [d]
      rw [sub_mul,mul_sub,mul_sub,hh i i (.inl rfl),hh i _ (.inr (.inr (σ.apply_symm_apply i))),
        hh _ i (.inr (.inl (σ.apply_symm_apply i))),hh _ _ (.inl rfl)]
      simp
    have h₁ : ⟪W u,W v⟫_ℝ ≤ 0 := remote_loads σ r hr u v hu hv
      (fun i a b => (hsep i i a b).1 rfl)
    have h₂ : ⟪W (u ∘ op),W (v ∘ op)⟫_ℝ ≤ 0 := remote_loads σ r hr _ _
      (fun i => hu _) (fun i => hv _) (fun i a b => (hsep (op i) (op i) a b).1 rfl)
    simp only [B,hterm,Finset.sum_const_zero]
    linarith
  · intro X x hd hx hfix g
    obtain ⟨he,hg⟩ := hwk X x hd hx
    have hp (i) : x i = ⟪W X,r i⟫_ℝ - ⟪W X,r (op i)⟫_ℝ := by
      rw [he,← inner_sub_right,hfix]
    have ht (i) : d X i * d g i / (2*b i) = d g i * x i := by
      have hi := hb i
      unfold d
      rw [hd]
      field_simp
    have hflip : (∑ i, d (g ∘ op) i * ⟪W X,r i⟫_ℝ) =
        ∑ i, d g i * ⟪W X,r (op i)⟫_ℝ := by
      let e : Equiv.Perm Z := ⟨op,op,ho,ho⟩
      rw [← Equiv.sum_comp e (fun i => d (g ∘ op) i * ⟪W X,r i⟫_ℝ)]
      refine Finset.sum_congr rfl fun i _ => ?_
      change d (g ∘ op) (op i) * ⟪W X,r (op i)⟫_ℝ = _
      rw [show d (g ∘ op) (op i) = d g i by
        exact (antipodal_difference op σ hc g (op i)).trans (by rw [ho])]
    have heq (v) : ⟪W X,W v⟫_ℝ = ∑ i, d v i * ⟪W X,r i⟫_ℝ := by
      change ⟪W X,∑ i, d v i • r i⟫_ℝ = _
      simp only [inner_sum,inner_smul_right]
    simp only [B,ht,hg,inner_neg_left,heq,hflip,hp,mul_sub,Finset.sum_sub_distrib]
    ring
  · intro F z hd hz
    obtain ⟨he,hg⟩ := hwk F z hd hz
    have ht (i) : d F i * d F i/(2*b i) = 2*(b i*z i^2) := by
      have hi := hb i
      unfold d
      rw [hd]
      field_simp
    simp only [B,ht,← Finset.mul_sum,hg,inner_neg_left,inner_neg_right,neg_neg,
      real_inner_self_eq_norm_sq,he]
    ring

-- Energy comparison for antipodal terminal loads on a planar network.
-- The two prescribed coordinate fields are fixed by the response.
theorem ordered_response {Z H : Type} [Fintype Z] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (k : Z → ℝ) (C : Z → Z → Z → Prop)
    (hc : ∀ a b c, C a b c ↔
      k a < k b ∧ k b < k c ∨ k b < k c ∧ k c < k a ∨ k c < k a ∧ k a < k b)
    (hi : Function.Injective k) (op : Z → Z)
    (ho : ∀ a, op (op a)=a) (hn : ∀ a, op a ≠ a)
    (hp : ∀ a b c, C (op a) (op b) (op c) ↔ C a b c)
    (σ : Equiv.Perm Z) (hne : ∀ a, σ a ≠ a) (hadj : ∀ a b, ¬C a b (σ a))
    (hcomm : ∀ a, σ (op a)=op (σ a))
    (r : Z → H) (b : Z → ℝ) (hb : ∀ i, 0 < b i) (hs : ∀ i, b (op i)=b i)
    (hr : ∀ i j, i ≠ j → ⟪r i-r (σ i),r j-r (σ j)⟫_ℝ ≤ 0)
    (x y : Z → ℝ) (hx : ∀ i, x (op i)= -x i) (hy : ∀ i, y (op i)= -y i)
    (hvar : ∃ i, x i ≠ 0)
    (hxy : ∀ i j, C i j (op i) → 0 < x i*y j-y i*x j)
    (hfx : ∀ i, ⟪∑ j, (2*b j*x j) • r j,r i-r (op i)⟫_ℝ=x i)
    (hfy : ∀ i, ⟪∑ j, (2*b j*y j) • r j,r i-r (op i)⟫_ℝ=y i)
    (z : Z → ℝ) (hz : ∀ i, z (op i)= -z i) :
    ‖∑ j, (2*b j*z j) • r j‖^2 ≤ ∑ j, b j*z j^2 := by
  let U (v : Z → ℝ) (i) := 2*b i*v i
  let X (v : Z → ℝ) (i) := ∑ j, if k j ≤ k i then U v j else 0
  have ha (v : Z → ℝ) (hv : ∀ i, v (op i)= -v i) (i) : U v (op i)= - U v i := by
    simp [U,hv,hs]
  have hw (v : Z → ℝ) (hv : ∀ i, v (op i)= -v i) (i) : b (op i)*v (op i)= -(b i*v i) :=
    by simp [hv,hs]
  have hd (v : Z → ℝ) (hv : ∀ i, v (op i)= -v i) (i) :
      X v i - X v (σ.symm i) = 2*b i*v i := by
    have := force_primitive k C hc hi op ho σ hne hadj (U v) (ha _ hv) (X v)
      (fun _ => rfl) (σ.symm i)
    rw [σ.apply_symm_apply] at this
    exact this
  have hconv := force_polygon k C hc hi op ho hn hp (U x) (U y) (X x) (X y)
    (ha _ hx) (ha _ hy) (fun i j h => by
      have ht := mul_pos (mul_pos (hb i) (hb j)) (hxy i j h)
      dsimp only [U]
      linarith only [ht]) (fun _ => rfl) (fun _ => rfl)
  obtain ⟨B,hB,hlin,h₀,hfar,hfix,hq⟩ := circuit_energy σ op ho hcomm r b hb hr
  have hv : ∃ i j, X x i ≠ X x j := by
    obtain ⟨i,hh⟩ := hvar
    refine ⟨i,σ.symm i,?_⟩
    exact sub_ne_zero.mp ((hd x hx i).symm ▸
      (show 2*b i*x i ≠ 0 from mul_ne_zero (mul_pos (by norm_num) (hb i)).ne' hh))
  have hnon := convex_boundary_energy k C hc hi σ hadj (X x) (X y) hv hconv B hB hlin h₀
    (hfix _ _ (hd x hx) (hw x hx) hfx) (hfix _ _ (hd y hy) (hw y hy) hfy) hfar (X z)
  rw [hq _ _ (hd z hz) (hw z hz)] at hnon
  linarith only [hnon]

theorem equal_on_component {V A : Type} {R : V → V → Prop} (f : V → A)
    (hf : ∀ a b, R a b → f a=f b) {a b} (h : Relation.EqvGen R a b) : f a=f b := by
  induction h with
  | rel i j h => exact hf i j h
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂

-- A terminal in a superlevel set connects to the source by a path
-- inside that set. Test Kirchhoff's identity on the indicator of its
-- component. This formulation allows repeated terminals and zero weights.
theorem network_above {V I : Type} [Fintype I] (R : V → V → Prop)
    (p q : I → V) (c : I → ℝ) (hc : ∀ i, 0 ≤ c i)
    (hr : ∀ a b, R a b ↔ ∃ i, 0 < c i ∧ p i=a ∧ q i=b)
    (a b z : V) (hz : Relation.EqvGen R z a) (f : V → ℝ)
    (hf : ∀ w : V → ℝ, (∑ i, c i*(f (p i)-f (q i))*(w (p i)-w (q i))) = w a-w b)
    (S : V → Prop) (hs : S z) (hsep : ∀ u v, S u → ¬ S v → f v < f u)
    (R' : V → V → Prop) (hr' : ∀ u v, R' u v ↔ R u v ∧ (S u ↔ S v)) :
    Relation.EqvGen R' z a := by
  classical
  by_contra hn
  let T (u) := Relation.EqvGen R' z u
  let g (u) : ℝ := if T u then 1 else 0
  have ht (u) (hu : T u) : S u := by
    have he := equal_on_component (R:=R') S
      (fun x y h => propext ((hr' x y).mp h).2) hu
    exact he ▸ hs
  have hm (i) (hi : 0 < c i) : R (p i) (q i) :=
    (hr _ _).mpr ⟨i,hi,rfl,rfl⟩
  let d (i) := c i*(f (p i)-f (q i))*(g (p i)-g (q i))
  have hdiff (i) (hi : 0 < c i) (hne : g (p i) ≠ g (q i)) : 0 < d i := by
    by_cases h : T (p i)
    · have hq : ¬T (q i) := by
        intro hq
        exact hne (by simp [g,h,hq])
      have hq' : ¬ S (q i) := fun h' => hq (.trans _ _ _ h (.rel _ _
        ((hr' _ _).mpr ⟨hm i hi,iff_of_true (ht _ h) h'⟩)))
      have hp := sub_pos.mpr (hsep _ _ (ht _ h) hq')
      simp only [d,g,if_pos h,if_neg hq,sub_zero,mul_one]
      exact mul_pos hi hp
    · have hq : T (q i) := by
        by_contra hq
        exact hne (by simp [g,h,hq])
      have hp' : ¬ S (p i) := fun h' => h (.trans _ _ _ hq (.symm _ _ (.rel _ _
        ((hr' _ _).mpr ⟨hm i hi,iff_of_true h' (ht _ hq)⟩))))
      have hp := sub_neg.mpr (hsep _ _ (ht _ hq) hp')
      simp only [d,g,if_neg h,if_pos hq,zero_sub,mul_neg_one]
      exact neg_pos.mpr (mul_neg_of_pos_of_neg hi hp)
  have hnon (i) : 0 ≤ d i := by
    by_cases he : g (p i)=g (q i)
    · simp [d,he]
    rcases (hc i).eq_or_lt with h|h
    · simp [d,← h]
    · exact (hdiff i h he).le
  have hsum : ∑ i,d i ≤ 0 := by
    have ha : g a=0 := if_neg hn
    have hb : 0 ≤ g b := by unfold g; split <;> norm_num
    exact le_trans (hf g).le (by linarith)
  have hall (u v) (huv : R u v) : g u=g v := by
    obtain ⟨i,hi,rfl,rfl⟩ := (hr _ _).mp huv
    by_contra hh
    have h := Finset.single_le_sum (f:=d) (fun j _ => hnon j) (Finset.mem_univ i)
    exact (hdiff _ hi hh).not_ge (h.trans hsum)
  have := equal_on_component g hall hz
  have hl : g z=1 := if_pos (.refl _)
  have hr₀ : g a=0 := if_neg hn
  linarith

theorem network_separation {V I : Type} [Fintype I] (R : V → V → Prop)
    (p q : I → V) (c : I → ℝ) (hc : ∀ i, 0 ≤ c i)
    (hr : ∀ a b, R a b ↔ ∃ i, 0 < c i ∧ p i=a ∧ q i=b)
    (a b z t : V) (hz : Relation.EqvGen R z a) (ht : Relation.EqvGen R t b)
    (hnc : ∀ R' : V → V → Prop, (∀ u v, R' u v → R u v) →
       Relation.EqvGen R' a z → Relation.EqvGen R' b t → Relation.EqvGen R' z t)
    (f : V → ℝ)
    (hf : ∀ w : V → ℝ, (∑ i, c i*(f (p i)-f (q i))*(w (p i)-w (q i))) = w a-w b) :
    f z ≤ f t := by
  by_contra! h
  let S := fun u => f t < f u
  let R' := fun u v => R u v ∧ (S u ↔ S v)
  have hh : Relation.EqvGen R' z a :=
    network_above R p q c hc hr a b z hz f hf S h
      (by intro u v hu hv; unfold S at hu hv; linarith) R' (fun _ _ => Iff.rfl)
  have hf' (w : V → ℝ) : (∑ i, c i*((-f) (p i)-(-f) (q i))*(w (p i)-w (q i))) = w b-w a := by
    simp only [Pi.neg_apply]
    have he : ∀ i, c i * (-f (p i) - -f (q i))*(w (p i)-w (q i)) =
        -(c i*(f (p i)-f (q i))*(w (p i)-w (q i))) := by intros; ring
    simp only [he,Finset.sum_neg_distrib,hf,neg_sub]
  have hl : Relation.EqvGen R' t b := by
    apply network_above R p q c hc hr b a t ht (-f) hf' (fun u => ¬ S u) _ _ R'
    · intro u v
      exact and_congr_right (fun _ => not_iff_not.symm)
    · exact lt_irrefl _
    · intro u v hu hv
      have hh : S v := Classical.byContradiction hv
      unfold S at hu hh
      simp only [Pi.neg_apply]
      linarith
  have he := hnc R' (fun _ _ h => h.1) (.symm _ _ hh) (.symm _ _ hl)
  have : S z = S t := equal_on_component S (fun _ _ h => propext h.2) he
  exact (lt_irrefl _ (show S t from this ▸ (show S z from h)))

-- A potential difference that vanishes on all zero-drop fields has a
-- unique representative in the space of contact drops.
theorem drop_representative {W J : Type} [AddCommGroup W] [Module ℝ W] [Fintype J]
    (C : W →ₗ[ℝ] EuclideanSpace ℝ J) (d : W →ₗ[ℝ] ℝ)
    (h : ∀ v, C v=0 → d v=0) :
    ∃ r ∈ LinearMap.range C, ∀ v, ⟪r,C v⟫_ℝ = d v := by
  let S := LinearMap.range C
  have hd : d ∈ LinearMap.range (C.rangeRestrict).dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker,Submodule.mem_dualAnnihilator]
    intro v hv
    exact h v (congrArg Subtype.val (show C.rangeRestrict v=0 from hv))
  obtain ⟨f,hf⟩ := hd
  let r : S := (InnerProductSpace.toDual ℝ S).symm f.toContinuousLinearMap
  refine ⟨r.val,r.property,fun v => ?_⟩
  change ⟪r,C.rangeRestrict v⟫_ℝ = d v
  unfold r
  rw [InnerProductSpace.toDual_symm_apply]
  exact DFunLike.congr_fun hf v

theorem consecutive_interlace {Z V : Type} (k : Z → ℝ) (C : Z → Z → Z → Prop)
    (hc : ∀ a b c, C a b c ↔
      k a < k b ∧ k b < k c ∨ k b < k c ∧ k c < k a ∨ k c < k a ∧ k a < k b)
    (hi : Function.Injective k) (σ : Equiv.Perm Z)
    (hne : ∀ a, σ a ≠ a) (hadj : ∀ a b, ¬C a b (σ a))
    (P : Z → V) (R : V → V → Prop)
    (hnc : ∀ i j k' l, k i < k j → k j < k k' → k k' < k l →
      Relation.EqvGen R (P i) (P k') → Relation.EqvGen R (P j) (P l) →
        Relation.EqvGen R (P i) (P j))
    (i j : Z) (hij : i ≠ j) (h₁ : Relation.EqvGen R (P i) (P j))
    (h₂ : Relation.EqvGen R (P (σ i)) (P (σ j))) :
    Relation.EqvGen R (P j) (P (σ j)) := by
  by_cases ha : σ i=j
  · rw [ha] at h₂
    exact h₂
  by_cases hb : σ j=i
  · rw [hb]
    exact .symm _ _ h₁
  have hh : k i < k (σ i) ∧ k (σ i) < k j ∧ k j < k (σ j) ∨
      k (σ i) < k j ∧ k j < k (σ j) ∧ k (σ j) < k i ∨
      k j < k (σ j) ∧ k (σ j) < k i ∧ k i < k (σ i) ∨
      k (σ j) < k i ∧ k i < k (σ i) ∧ k (σ i) < k j := by
    have h₃ := mt (@hi _ _) hij
    have h₄ := mt (@hi _ _) (hne i)
    have h₅ := mt (@hi _ _) (hne j)
    have h₆ := mt (@hi _ _) ha
    have h₇ := mt (@hi _ _) hb
    have h₈ : k (σ i) ≠ k (σ j) := fun h => hij (σ.injective (hi h))
    have h₉ := hadj i j
    have h₀ := hadj j i
    have ha' := hadj i (σ j)
    have hb' := hadj j (σ i)
    rw [hc] at h₉ h₀ ha' hb'
    grind
  rcases hh with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
  · have := hnc _ _ _ _ a b c h₁ h₂
    exact .trans _ _ _ (.symm _ _ h₁) (.trans _ _ _ this h₂)
  · have := hnc _ _ _ _ a b c h₂ (.symm _ _ h₁)
    exact .trans _ _ _ (.symm _ _ this) h₂
  · exact hnc _ _ _ _ a b c (.symm _ _ h₁) (.symm _ _ h₂)
  · have := hnc _ _ _ _ a b c (.symm _ _ h₂) h₁
    exact .symm _ _ (.trans _ _ _ this h₁)

theorem network_zero {V I : Type} [Fintype I] (R : V → V → Prop)
    (p q : I → V) (c : I → ℝ) (hc : ∀ i, 0 ≤ c i)
    (hr : ∀ a b, R a b ↔ ∃ i, 0 < c i ∧ p i=a ∧ q i=b)
    (C : (V → ℝ) →ₗ[ℝ] EuclideanSpace ℝ I)
    (hdot : ∀ f g, ⟪C f,C g⟫_ℝ = ∑ i, c i*(f (p i)-f (q i))*(g (p i)-g (q i)))
    (f : V → ℝ) (hf : C f=0) (a b : V) (h : Relation.EqvGen R a b) :
    f a=f b := by
  classical
  have hz := hdot f f
  rw [hf,inner_zero_left] at hz
  have hn (i) : 0 ≤ c i*(f (p i)-f (q i))*(f (p i)-f (q i)) := by
    rw [mul_assoc]
    exact mul_nonneg (hc i) (mul_self_nonneg _)
  apply equal_on_component f _ h
  intro u v huv
  obtain ⟨i,hi,rfl,rfl⟩ := (hr u v).mp huv
  have he := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hn j)).mp hz.symm i (Finset.mem_univ _)
  rw [mul_assoc] at he
  exact sub_eq_zero.mp (mul_self_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hi.ne'))

theorem boundary_dipoles {Z V I : Type} [Fintype I]
    (k : Z → ℝ) (cyc : Z → Z → Z → Prop)
    (hcyc : ∀ a b c, cyc a b c ↔
      k a < k b ∧ k b < k c ∨ k b < k c ∧ k c < k a ∨ k c < k a ∧ k a < k b)
    (hi : Function.Injective k) (σ : Equiv.Perm Z)
    (hne : ∀ a, σ a ≠ a) (hadj : ∀ a b, ¬cyc a b (σ a))
    (P : Z → V) (R : V → V → Prop)
    (hnc : ∀ R' : V → V → Prop, (∀ a b, R' a b → R a b) →
      ∀ i j k' l, k i < k j → k j < k k' → k k' < k l →
      Relation.EqvGen R' (P i) (P k') → Relation.EqvGen R' (P j) (P l) →
        Relation.EqvGen R' (P i) (P j))
    (hconn : ∀ i j, Relation.EqvGen R (P i) (P j))
    (p q : I → V) (c : I → ℝ) (hc : ∀ i, 0 ≤ c i)
    (hr : ∀ a b, R a b ↔ ∃ i, 0 < c i ∧ p i=a ∧ q i=b)
    (C : (V → ℝ) →ₗ[ℝ] EuclideanSpace ℝ I)
    (hdot : ∀ f g, ⟪C f,C g⟫_ℝ = ∑ i, c i*(f (p i)-f (q i))*(g (p i)-g (q i)))
    (z₀ : Z) :
    ∃ r : Z → EuclideanSpace ℝ I, (∀ i, r i ∈ LinearMap.range C) ∧
      (∀ i f, ⟪r i,C f⟫_ℝ = f (P i)-f (P z₀)) ∧
      ∀ i j, i ≠ j → ⟪r i-r (σ i),r j-r (σ j)⟫_ℝ ≤ 0 := by
  let d (i : Z) : (V → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => f (P i)-f (P z₀)
      map_add' := by intro f g; simp only [Pi.add_apply]; ring
      map_smul' := by intro t f; simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul]; ring }
  have hz (i f) (hf : C f = 0) : d i f = 0 :=
    sub_eq_zero.mpr (network_zero R p q c hc hr C hdot f hf _ _ (hconn i z₀))
  choose r hmem he using fun i => drop_representative C (d i) (hz i)
  have heq (i f) : ⟪r i,C f⟫_ℝ = f (P i)-f (P z₀) := he _ _
  refine ⟨r,hmem,heq,?_⟩
  intro i j hij
  obtain ⟨f,hf⟩ := (LinearMap.range C).sub_mem (hmem i) (hmem (σ i))
  have hbal (w : V → ℝ) :
      (∑ l, c l*(f (p l)-f (q l))*(w (p l)-w (q l))) = w (P i)-w (P (σ i)) := by
    rw [← hdot,hf,inner_sub_left,heq,heq]
    ring
  have hle := network_separation R p q c hc hr (P i) (P (σ i)) (P j) (P (σ j))
    (hconn _ _) (hconn _ _) (fun R' hR =>
      consecutive_interlace k cyc hcyc hi σ hne hadj P R' (hnc R' hR) i j hij) f hbal
  rw [← hf,inner_sub_right,real_inner_comm (r j) (C f),
      real_inner_comm (r (σ j)) (C f),heq,heq]
  linarith

theorem antipodal_pairing {V Z J : Type} [Fintype Z] [Fintype J]
    (P : Z → V) (b : Z → ℝ) (op : Z → Z) (ho : ∀ i, op (op i)=i)
    (hb : ∀ i, b (op i)=b i) (C : (V → ℝ) →ₗ[ℝ] EuclideanSpace ℝ J)
    (r : Z → EuclideanSpace ℝ J) (z₀ : Z)
    (hr : ∀ i f, ⟪r i,C f⟫_ℝ = f (P i)-f (P z₀))
    (x : Z → ℝ) (hx : ∀ i, x (op i)= -x i) (v : V → ℝ) :
    ⟪∑ i, (2*b i*x i) • r i,C v⟫_ℝ = ∑ i, b i*x i*(v (P i)-v (P (op i))) := by
  let e : Equiv.Perm Z := ⟨op,op,ho,ho⟩
  let d (i) := b i*x i*(v (P i)-v (P z₀))
  have hs : (∑ i, d i) = ∑ i, d (op i) := (Equiv.sum_comp e d).symm
  have he (i) : b i*x i*(v (P i)-v (P (op i))) = d i+d (op i) := by
    dsimp only [d]
    rw [hb,hx]
    ring
  simp only [sum_inner, real_inner_smul_left,hr,he,Finset.sum_add_distrib,← hs]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold d
  ring

theorem network_comparison {Z V J : Type} [Fintype Z] [Fintype J]
    (k : Z → ℝ) (cyc : Z → Z → Z → Prop)
    (hcyc : ∀ a b c, cyc a b c ↔
      k a < k b ∧ k b < k c ∨ k b < k c ∧ k c < k a ∨ k c < k a ∧ k a < k b)
    (hi : Function.Injective k) (op : Z → Z)
    (ho : ∀ a, op (op a)=a) (hn : ∀ a, op a ≠ a)
    (hp : ∀ a b c, cyc (op a) (op b) (op c) ↔ cyc a b c)
    (P : Z → V) (R : V → V → Prop)
    (hnc : ∀ R' : V → V → Prop, (∀ a b, R' a b → R a b) →
      ∀ i j k' l, k i < k j → k j < k k' → k k' < k l →
      Relation.EqvGen R' (P i) (P k') → Relation.EqvGen R' (P j) (P l) →
        Relation.EqvGen R' (P i) (P j))
    (hconn : ∀ i j, Relation.EqvGen R (P i) (P j))
    (p q : J → V) (c : J → ℝ) (hc : ∀ i, 0 ≤ c i)
    (hr : ∀ a b, R a b ↔ ∃ i, 0 < c i ∧ p i=a ∧ q i=b)
    (C : (V → ℝ) →ₗ[ℝ] EuclideanSpace ℝ J)
    (hdot : ∀ f g, ⟪C f,C g⟫_ℝ = ∑ i, c i*(f (p i)-f (q i))*(g (p i)-g (q i)))
    (b : Z → ℝ) (hb : ∀ i, 0 < b i) (hopp : ∀ i, b (op i)=b i)
    (x y : Z → ℝ) (X Y : V → ℝ)
    (hx : ∀ i, x i = X (P i)-X (P (op i)))
    (hy : ∀ i, y i = Y (P i)-Y (P (op i)))
    (hvar : ∃ i, x i ≠ 0)
    (hxy : ∀ i j, cyc i j (op i) → 0 < x i*y j-y i*x j)
    (hex : ∀ v, ⟪C X,C v⟫_ℝ = ∑ i, b i*x i*(v (P i)-v (P (op i))))
    (hey : ∀ v, ⟪C Y,C v⟫_ℝ = ∑ i, b i*y i*(v (P i)-v (P (op i))))
    (v : V → ℝ) :
    (∑ i, b i*(v (P i)-v (P (op i)))^2) ≤ ⟪C v,C v⟫_ℝ := by
  obtain ⟨σ,hne,hadj,hcomm⟩ := cyclic_successor k cyc hcyc hi op ho hn hp
  obtain ⟨z₀,hz₀⟩ := hvar
  obtain ⟨r,hmem,hrep,hsep⟩ :=
    boundary_dipoles k cyc hcyc hi σ hne hadj P R hnc hconn p q c hc hr C hdot z₀
  let z := fun i => v (P i)-v (P (op i))
  have hx' (i) : x (op i) = -x i := by rw [hx,hx,ho]; ring
  have hy' (i) : y (op i) = -y i := by rw [hy,hy,ho]; ring
  have hz (i) : z (op i) = -z i := by dsimp [z]; rw [ho]; ring
  have hfix (a : Z → ℝ) (A : V → ℝ)
      (ha : ∀ i, a i=A (P i)-A (P (op i))) (hao : ∀ i, a (op i)= -a i)
      (heq : ∀ u, ⟪C A,C u⟫_ℝ = ∑ i, b i*a i*(u (P i)-u (P (op i)))) (i) :
      ⟪∑ j, (2*b j*a j) • r j,r i-r (op i)⟫_ℝ=a i := by
    obtain ⟨w,hw⟩ := (LinearMap.range C).sub_mem (hmem i) (hmem (op i))
    rw [← hw,antipodal_pairing P b op ho hopp C r z₀ hrep a hao,← heq,hw,
      inner_sub_right,real_inner_comm (r i) (C A),real_inner_comm (r (op i)) (C A),
      hrep,hrep,ha]
    ring
  have hall := ordered_response k cyc hcyc hi op ho hn hp σ hne hadj hcomm r b hb hopp
    hsep x y hx' hy' ⟨z₀,hz₀⟩ hxy
    (hfix x X hx hx' hex) (hfix y Y hy hy' hey) z hz
  let u := ∑ j, (2*b j*z j) • r j
  have hu : ⟪u,u⟫_ℝ ≤ ∑ j, b j*z j^2 := by rw [real_inner_self_eq_norm_sq]; exact hall
  have hval : ⟪u,C v⟫_ℝ = ∑ j, b j*z j^2 := by
    dsimp only [u]
    rw [antipodal_pairing P b op ho hopp C r z₀ hrep z hz]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold z
    ring
  have hpos : 0 ≤ ⟪u-C v,u-C v⟫_ℝ := real_inner_self_nonneg
  rw [inner_sub_left,inner_sub_right,inner_sub_right,real_inner_comm u (C v)] at hpos
  change (∑ j, b j*z j^2) ≤ ⟪C v,C v⟫_ℝ
  linarith only [hpos,hval,hu]

theorem angular_order {I : Type} (m : I → ℝ) (hm : Function.Injective m)
    (k : I × Bool → ℝ)
    (hk : ∀ i, k (i,true)=Real.arctan (m i) ∧ k (i,false)=Real.arctan (m i)+Real.pi) :
    Function.Injective k ∧ (∀ i j s, k (i,s) < k (j,s) ↔ m i < m j) ∧
      ∀ i j, k (i,true) < k (j,false) := by
  have ho (i j) (s : Bool) : k (i,s) < k (j,s) ↔ m i < m j := by
    cases s
    · rw [(hk i).2,(hk j).2,add_lt_add_iff_right,Real.arctan_lt_arctan_iff]
    · rw [(hk i).1,(hk j).1,Real.arctan_lt_arctan_iff]
  have hs (i j) : k (i,true) < k (j,false) := by
    rw [(hk i).1,(hk j).2]
    linarith [Real.arctan_lt_pi_div_two (m i),Real.neg_pi_div_two_lt_arctan (m j)]
  refine ⟨?_,ho,hs⟩
  have h (i j s) (he : k (i,s)=k (j,s)) : i=j :=
    hm (le_antisymm (le_of_not_gt (fun h => he.not_gt ((ho j i s).mpr h)))
      (le_of_not_gt (fun h => he.not_lt ((ho i j s).mpr h))))
  rintro ⟨i,s⟩ ⟨j,t⟩ he
  cases s <;> cases t
  · rw [h i j false he]
  · exact ((hs j i).ne' he).elim
  · exact ((hs i j).ne he).elim
  · rw [h i j true he]

theorem angular_cycles {I : Type} (m : I → ℝ) (k : I × Bool → ℝ)
    (ho : ∀ i j s, k (i,s) < k (j,s) ↔ m i < m j)
    (hs : ∀ i j, k (i,true)<k (j,false))
    (C : I × Bool → I × Bool → I × Bool → Prop)
    (hc : ∀ a b c, C a b c ↔
      k a < k b ∧ k b < k c ∨ k b < k c ∧ k c < k a ∨ k c < k a ∧ k a < k b)
    (op : I × Bool → I × Bool) (hop : ∀ i s, op (i,s)=(i,!s))
    (x y : I × Bool → ℝ)
    (hx : ∀ i, 0 < x (i,true)) (hf : ∀ i, x (i,false)= -x (i,true))
    (hy : ∀ i s, y (i,s)=m i*x (i,s)) :
    (∀ a b c, C (op a) (op b) (op c) ↔ C a b c) ∧
    ∀ i j, C i j (op i) → 0 < x i*y j-y i*x j := by
  have hnot (i j) : ¬ k (i,false)<k (j,true) := (hs j i).not_ge ∘ le_of_lt
  constructor
  · rintro ⟨i,s⟩ ⟨j,t⟩ ⟨l,u⟩
    cases s <;> cases t <;> cases u <;>
      simp only [hop,Bool.not_false,Bool.not_true,hc,hs,hnot,ho] <;> tauto
  · rintro ⟨i,s⟩ ⟨j,t⟩ h
    have hu := mul_pos (hx i) (hx j)
    cases s <;> cases t <;>
      simp only [hop,Bool.not_false,Bool.not_true,hc,hs,hnot,ho,
        true_and,and_true,false_and,and_false,or_false,false_or] at h <;> rw [hy,hy] <;>
      try simp only [hf]
    all_goals linarith only [mul_pos (sub_pos.mpr h) hu]

theorem double_terminal_sum {I : Type} [Fintype I] (f : I × Bool → ℝ)
    (g : I → ℝ) (h : ∀ i, f (i,false)+f (i,true)=g i) :
    ∑ i, f i = ∑ i, g i := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simpa [Fintype.sum_bool,add_comm] using h i

theorem drop_map {V J : Type} [Fintype J] (p q : J → V) (c : J → ℝ)
    (hc : ∀ j, 0 ≤ c j) :
    ∃ C : (V → ℝ) →ₗ[ℝ] EuclideanSpace ℝ J, ∀ f g,
      ⟪C f,C g⟫_ℝ = ∑ i, c i*(f (p i)-f (q i))*(g (p i)-g (q i)) := by
  let C : (V → ℝ) →ₗ[ℝ] EuclideanSpace ℝ J :=
    { toFun := fun f => WithLp.toLp 2 (fun i => Real.sqrt (c i)*(f (p i)-f (q i)))
      map_add' := by
        intro f g
        ext i
        change Real.sqrt (c i)*((f (p i)+g (p i))-(f (q i)+g (q i))) =
          Real.sqrt (c i)*(f (p i)-f (q i))+Real.sqrt (c i)*(g (p i)-g (q i))
        ring
      map_smul' := by
        intro t f
        ext i
        change Real.sqrt (c i)*(t*f (p i)-t*f (q i)) = t*(Real.sqrt (c i)*(f (p i)-f (q i)))
        ring }
  refine ⟨C,fun f g => ?_⟩
  simp only [PiLp.inner_apply,RCLike.inner_apply,conj_trivial]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (Real.sqrt (c i)*(g (p i)-g (q i)))*(Real.sqrt (c i)*(f (p i)-f (q i)))=_
  rw [mul_mul_mul_comm,← sq,Real.sq_sqrt (hc i)]
  ring

-- A network is described by its positively weighted short edges and
-- one orientation of each positively weighted long chord. The two
-- coordinate balance equations imply domination on every scalar field.
set_option maxHeartbeats 1400000 in
theorem planar_stress {I J V : Type} [Fintype I] [Fintype J]
    (A : Set V) (X Y : V → ℝ) (p q : J → V) (c : J → ℝ)
    (hc : ∀ i, 0 ≤ c i) (R : V → V → Prop)
    (hr : ∀ a b, R a b ↔ ∃ i, 0 < c i ∧ p i=a ∧ q i=b)
    (hrA : ∀ u v, R u v → u ∈ A ∧ v ∈ A)
    (hplane : ∀ i j k l, R i j → R k l → i ≠ k → i ≠ l → j ≠ k → j ≠ l →
      ∃ s t : ℝ, ∀ u, u=i ∨ u=j → ∀ v, v=k ∨ v=l →
        0 < s*(X u-X v)+t*(Y u-Y v))
    (u v : I → V) (w m : I → ℝ) (hw : ∀ i, 0 < w i)
    (hm : Function.Injective m)
    (huv : ∀ i, u i ∈ A ∧ v i ∈ A ∧ 0 < X (u i)-X (v i) ∧
        Y (u i)-Y (v i)=m i*(X (u i)-X (v i)))
    (hs : ∀ i, ∀ a ∈ A,
      (u i ≠ a → 0 < X (u i)-X a + m i*(Y (u i)-Y a)) ∧
      (v i ≠ a → X (v i)-X a + m i*(Y (v i)-Y a) < 0))
    (hex : ∀ f : V → ℝ, (∑ j, c j*(X (p j)-X (q j))*(f (p j)-f (q j))) =
      ∑ i, w i*(X (u i)-X (v i))*(f (u i)-f (v i)))
    (hey : ∀ f : V → ℝ, (∑ j, c j*(Y (p j)-Y (q j))*(f (p j)-f (q j))) =
      ∑ i, w i*(Y (u i)-Y (v i))*(f (u i)-f (v i)))
    (f : V → ℝ) :
    (∑ i, w i*(f (u i)-f (v i))^2) ≤ ∑ j, c j*(f (p j)-f (q j))^2 := by
  classical
  rcases isEmpty_or_nonempty I with hI|hI
  · rw [Fintype.sum_empty]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hc j) (sq_nonneg _)
  let P (z : I × Bool) := if z.2 then u z.1 else v z.1
  let a (z : I × Bool) : ℝ := if z.2 then 1 else -1
  let b (z : I × Bool) := w z.1/2
  let op (z : I × Bool) := (z.1,!z.2)
  let k (z : I × Bool) := Real.arctan (m z.1) + if 0 < a z then 0 else Real.pi
  let cyc (i j l) := k i < k j ∧ k j < k l ∨ k j < k l ∧ k l < k i ∨ k l < k i ∧ k i < k j
  let x (z) := X (P z)-X (P (op z))
  let y (z) := Y (P z)-Y (P (op z))
  have ho (z) : op (op z)=z := by simp [op]
  have hn (z) : op z ≠ z := by rcases z with ⟨i,s⟩; cases s <;> simp [op]
  have hp (z) : P z ∈ A := by
    rcases z with ⟨i,s⟩
    cases s
    · exact (huv i).2.1
    · exact (huv i).1
  have ha (z) : a z=1 ∨ a z= -1 := by unfold a; split <;> simp
  have hs' (z) (t) (ht : t ∈ A) (hn : P z ≠ t) :
      0 < a z*((X (P z)-X t)+m z.1*(Y (P z)-Y t)) := by
    rcases z with ⟨i,s⟩
    cases s
    · simp [a,P]; linarith only [(hs i _ ht).2 hn]
    · simpa [a,P] using (hs i _ ht).1 hn
  obtain ⟨hki,hord,hsep⟩ := angular_order m hm k (by intro i; norm_num [k,a])
  have hx (i) : 0 < x (i,true) := (huv i).2.2.1
  have hfl (i) : x (i,false)= -x (i,true) := by simp [x,op,P]
  have hy (i) (s : Bool) : y (i,s) = m i*x (i,s) := by
    cases s
    · simpa [x,y,op,P] using (show Y (v i)-Y (u i)=m i*(X (v i)-X (u i)) by
        linarith only [(huv i).2.2.2])
    · exact (huv i).2.2.2
  obtain ⟨hcy,hcross⟩ := angular_cycles m k hord hsep cyc (fun _ _ _ => Iff.rfl)
    op (fun _ _ => rfl) x y hx hfl hy
  have hnc (R' : V → V → Prop) (hR : ∀ i j, R' i j → R i j) :
      ∀ i j t l, k i < k j → k j < k t → k t < k l →
      Relation.EqvGen R' (P i) (P t) → Relation.EqvGen R' (P j) (P l) →
      Relation.EqvGen R' (P i) (P j) := by
    have hcc (i j t l) (hij : R' i j) (htl : R' t l) (h : ¬Relation.EqvGen R' i t) :
        ∃ s d : ℝ, ∀ u, u=i ∨ u=j → ∀ v, v=t ∨ v=l →
          0 < s*(X u-X v)+d*(Y u-Y v) := by
      apply hplane i j t l (hR _ _ hij) (hR _ _ htl)
      · rintro rfl; exact h (.refl _)
      · rintro rfl; exact h (.symm _ _ (.rel _ _ htl))
      · rintro rfl; exact h (.rel _ _ hij)
      · rintro rfl; exact h (.trans _ _ _ (.rel _ _ hij) (.symm _ _ (.rel _ _ htl)))
    exact (boundary_separation A R' X Y P a (fun z => m z.1) k
      (fun i j h => hrA i j (hR _ _ h)) hcc hp ha (fun _ => rfl) hs').2
  let g (i) := w i * (X (u i)-X (v i))
  have hg (i) : 0 < g i := mul_pos (hw i) (hx i)
  have hbal (z : V → ℝ) (hz : ∀ a b, R a b → z a=z b) :
      (∑ i, g i*(z (P (i,true))-z (P (i,false)))) = 0 ∧
      (∑ i, m i*(g i*(z (P (i,true))-z (P (i,false))))) = 0 := by
    have hh (t : V → ℝ) : ∑ j, c j*(t (p j)-t (q j))*(z (p j)-z (q j)) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      rcases (hc j).eq_or_lt with he|hl
      · simp [← he]
      · rw [hz _ _ ((hr _ _).mpr ⟨j,hl,rfl,rfl⟩),sub_self,mul_zero]
    constructor
    · exact (hex z).symm.trans (hh X)
    · refine Eq.trans ?_ ((hey z).symm.trans (hh Y))
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [P,g]
      rw [(huv i).2.2.2]
      ring
  have hconn := chords_connected R P k m g hg (fun i j h => congrArg P (hki h))
    (hnc R (fun _ _ h => h)) hord hsep hbal
  obtain ⟨C,hdot⟩ := drop_map p q c hc
  obtain ⟨σ,hne,hadj,hcomm⟩ := cyclic_successor k cyc (fun _ _ _ => Iff.rfl) hki op ho hn hcy
  have hh (A : V → ℝ) (z : I × Bool → ℝ) (hz : ∀ i, z i=A (P i)-A (P (op i)))
      (he : ∀ f : V → ℝ, (∑ j, c j*(A (p j)-A (q j))*(f (p j)-f (q j))) =
        ∑ i, w i*(A (u i)-A (v i))*(f (u i)-f (v i))) (t : V → ℝ) :
      ⟪C A,C t⟫_ℝ=∑ i, b i*z i*(t (P i)-t (P (op i))) := by
    rw [hdot,he]
    symm
    apply double_terminal_sum
    intro i
    rw [hz,hz]
    simp [b,P,op]
    ring
  obtain ⟨i⟩ := hI
  have hle := network_comparison k cyc (fun _ _ _ => Iff.rfl) hki op ho hn hcy
    P R hnc hconn p q c hc hr C hdot b (fun z => half_pos (hw z.1)) (fun _ => rfl)
    x y X Y (fun _ => rfl) (fun _ => rfl) ⟨(i,true),(hx i).ne'⟩ hcross
    (hh X x (fun _ => rfl) hex) (hh Y y (fun _ => rfl) hey) f
  refine le_trans (le_of_eq ?_) (hle.trans_eq ?_)
  · symm
    apply double_terminal_sum
    intro j
    simp [b,op,P]
    ring
  · rw [hdot]
    exact Finset.sum_congr rfl fun j _ => by ring

theorem plane_inner (p q : ℝ²) : ⟪p,q⟫_ℝ = p 0*q 0 + p 1*q 1 := by
  simp [PiLp.inner_apply,Fin.sum_univ_two,mul_comm]

theorem plane_sq (p q : ℝ²) : dist p q ^ 2 = (p 0-q 0)^2 + (p 1-q 1)^2 := by
  rw [dist_eq_norm,← real_inner_self_eq_norm_sq,plane_inner]
  simp [sq]

-- Rotate and rescale to avoid ties in the horizontal ordering of points.
theorem general_coordinates (A : Finset ℝ²) :
    ∃ (X Y : ℝ² → ℝ) (r : ℝ) (u v : ℝ²),
      0 < r ∧ (∀ p q, (X p-X q)^2 + (Y p-Y q)^2=r*dist p q^2) ∧
      (∀ p ∈ A, ∀ q ∈ A, X p=X q → p=q) ∧
      (∀ p, X p=⟪p,u⟫_ℝ) ∧ ∀ p, Y p=⟪p,v⟫_ℝ := by
  classical
  let d (e : ℝ² × ℝ²) := (e.2 0-e.1 0)/(e.1 1-e.2 1)
  obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset ((A ×ˢ A).image d)
  let X (p : ℝ²) := p 0 + t*p 1
  let Y (p : ℝ²) := p 1 - t*p 0
  refine ⟨X,Y,1+t^2,WithLp.toLp 2 ![1,t],WithLp.toLp 2 ![-t,1],by positivity,?_,?_,?_,?_⟩
  · intro p q
    rw [plane_sq]
    unfold X Y
    ring
  · intro p hp q hq he
    unfold X at he
    by_cases h : p 1=q 1
    · rw [h] at he
      ext i
      fin_cases i
      · exact (show p 0=q 0 by linarith)
      · exact h
    · exfalso
      apply ht
      refine Finset.mem_image.mpr ⟨(p,q),Finset.mem_product.mpr ⟨hp,hq⟩,?_⟩
      change (q 0-p 0)/(p 1-q 1)=t
      exact (div_eq_iff (sub_ne_zero.mpr h)).mpr (by linarith)
  · intro p
    rw [plane_inner]
    change p 0+t*p 1=p 0*1+p 1*t
    ring
  · intro p
    rw [plane_inner]
    change p 1-t*p 0=p 0*(-t)+p 1*1
    ring

theorem contact_gap (X Y : ℝ² → ℝ) (r : ℝ) (hr : 0 < r)
    (hd : ∀ p q, (X p-X q)^2 + (Y p-Y q)^2=r*dist p q^2)
    (p q t u : ℝ²) (hpq : dist p q=1) (htu : dist t u=1)
    (hpt : 1 ≤ dist p t) (hpu : 1 ≤ dist p u) (hqt : 1 ≤ dist q t) :
    0 < (X p+X q-X t-X u)*(X p-X t)+(Y p+Y q-Y t-Y u)*(Y p-Y t) := by
  have ha (a b) (h : 1 ≤ dist a b) : r ≤ (X a-X b)^2+(Y a-Y b)^2 := by
    rw [hd]
    exact le_mul_of_one_le_right hr.le (by nlinarith)
  have he := hd p q
  have hf := hd t u
  rw [hpq] at he
  rw [htu] at hf
  linarith only [hr,ha p t hpt,ha p u hpu,ha q t hqt,he,hf]

theorem separate_contacts (A : Finset ℝ²)
    (hs : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → 1 ≤ dist i j)
    (X Y : ℝ² → ℝ) (r : ℝ) (hr : 0 < r)
    (hd : ∀ p q, (X p-X q)^2 + (Y p-Y q)^2=r*dist p q^2)
    (i j k l : ℝ²) (hi : i ∈ A) (hj : j ∈ A) (hk : k ∈ A) (hl : l ∈ A)
    (hu : dist i j=1) (hv : dist k l=1)
    (ha : i ≠ k) (hb : i ≠ l) (hc : j ≠ k) (hf : j ≠ l) :
    ∃ s t : ℝ, ∀ a, a=i ∨ a=j → ∀ b, b=k ∨ b=l →
       0 < s*(X a-X b)+t*(Y a-Y b) := by
  have hik := hs i hi k hk ha
  have hil := hs i hi l hl hb
  have hjk := hs j hj k hk hc
  have hjl := hs j hj l hl hf
  have hu' := (dist_comm _ _).trans hu
  have hv' := (dist_comm _ _).trans hv
  refine ⟨X i+X j-X k-X l,Y i+Y j-Y k-Y l,?_⟩
  rintro a (rfl|rfl) b (rfl|rfl)
  · exact contact_gap X Y r hr hd _ _ _ _ hu hv hik hil hjk
  · linarith only [contact_gap X Y r hr hd _ _ _ _ hu hv' hil hik hjl]
  · linarith only [contact_gap X Y r hr hd _ _ _ _ hu' hv hjk hjl hik]
  · linarith only [contact_gap X Y r hr hd _ _ _ _ hu' hv' hjl hjk hil]

-- A diameter exposes each of its endpoints strictly.
theorem diameter_exposes (A : Finset ℝ²) (X Y : ℝ² → ℝ)
    (r : ℝ) (hr : 0 < r) (hd : ∀ p q, (X p-X q)^2 + (Y p-Y q)^2=r*dist p q^2)
    (p q t : ℝ²) (hq : q ∈ A) (ht : t ∈ A)
    (hpq : dist p q=diam (A : Set ℝ²)) (hne : p ≠ t) :
    0 < (X p-X q)*(X p-X t)+(Y p-Y q)*(Y p-Y t) := by
  have he : dist q t ≤ dist p q := by
    rw [hpq]
    exact dist_le_diam_of_mem A.finite_toSet.isBounded hq ht
  have hh : r*dist q t^2 ≤ r*dist p q^2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg he 2) hr.le
  have hp := mul_pos hr (sq_pos_of_pos (dist_pos.mpr hne))
  linarith only [hh,hp,hd p q,hd p t,hd q t]

theorem direction_support (A : Finset ℝ²) (X Y : ℝ² → ℝ)
    (r : ℝ) (hr : 0 < r) (hd : ∀ p q, (X p-X q)^2 + (Y p-Y q)^2=r*dist p q^2)
    (p q : ℝ²) (hp : p ∈ A) (hq : q ∈ A)
    (hpq : dist p q=diam (A : Set ℝ²)) (hm : 0 < X p-X q)
    (m : ℝ) (h : Y p-Y q=m*(X p-X q)) :
    ∀ t ∈ A, (p ≠ t → 0 < X p-X t+m*(Y p-Y t)) ∧ (q ≠ t → X q-X t+m*(Y q-Y t) < 0) := by
  intro t ht
  constructor
  · intro hn
    have hh := diameter_exposes A X Y r hr hd p q t hq ht hpq hn
    rw [h] at hh
    apply pos_of_mul_pos_right _ hm.le
    linarith only [hh]
  · intro hn
    have hh := diameter_exposes A X Y r hr hd q p t hp ht ((dist_comm _ _).trans hpq) hn
    rw [show Y q-Y p= -(m*(X p-X q)) by linarith] at hh
    apply neg_of_mul_neg_right _ hm.le
    linarith only [hh]

theorem scalar_comparison {I J : Type} [Fintype I] [Fintype J] (A : Finset ℝ²)
    (hs : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → 1 ≤ dist i j)
    (X Y : ℝ² → ℝ) (r : ℝ) (hr : 0 < r)
    (hd : ∀ p q, (X p-X q)^2 + (Y p-Y q)^2=r*dist p q^2)
    (ha : ∃ t, ∀ p, X p=⟪p,t⟫_ℝ) (hb : ∃ t, ∀ p, Y p=⟪p,t⟫_ℝ)
    (p q : J → ℝ²) (c : J → ℝ) (hc : ∀ i, 0 ≤ c i)
    (hcontact : ∀ j, 0 < c j → p j ∈ A ∧ q j ∈ A ∧ dist (p j) (q j)=1)
    (u v : I → ℝ²) (w : I → ℝ) (hw : ∀ i, 0 < w i)
    (huv : ∀ i, u i ∈ A ∧ v i ∈ A ∧ X (v i)<X (u i) ∧ dist (u i) (v i)=diam (A : Set ℝ²))
    (huniq : ∀ i j, u i=u j → v i=v j → i=j)
    (heq : ∀ g : ℝ² → ℝ²,
      (∑ j, c j * ⟪p j-q j,g (p j)-g (q j)⟫_ℝ) =
      (∑ i, w i * ⟪u i-v i,g (u i)-g (v i)⟫_ℝ))
    (f : ℝ² → ℝ) :
    (∑ i, w i*(f (u i)-f (v i))^2) ≤ ∑ j, c j*(f (p j)-f (q j))^2 := by
  let R (a b : ℝ²) := ∃ i, 0 < c i ∧ p i=a ∧ q i=b
  have hh (a b) (h : R a b) : a ∈ A ∧ b ∈ A ∧ dist a b=1 := by
    obtain ⟨i,hi,rfl,rfl⟩ := h
    exact hcontact i hi
  let m (i) := (Y (u i)-Y (v i))/(X (u i)-X (v i))
  have hx (i) : 0 < X (u i)-X (v i) := sub_pos.mpr (huv i).2.2.1
  have hy (i) : Y (u i)-Y (v i) = m i*(X (u i)-X (v i)) :=
    (div_mul_cancel₀ _ (hx i).ne').symm
  have hsup (i) := direction_support A X Y r hr hd (u i) (v i) (huv i).1 (huv i).2.1
      (huv i).2.2.2 (hx i) (m i) (hy i)
  have hm : Function.Injective m := by
    intro i j he
    apply huniq
    · by_contra hn
      have h₁ := (hsup i _ (huv j).1).1 hn
      have h₂ := (hsup j _ (huv i).1).1 (Ne.symm hn)
      rw [he] at h₁
      linarith
    · by_contra hn
      have h₁ := (hsup i _ (huv j).2.1).2 hn
      have h₂ := (hsup j _ (huv i).2.1).2 (Ne.symm hn)
      rw [he] at h₁
      linarith
  have hlin (Z : ℝ² → ℝ) (hz : ∃ t, ∀ a, Z a=⟪a,t⟫_ℝ) (g : ℝ² → ℝ) :
      (∑ j, c j*(Z (p j)-Z (q j))*(g (p j)-g (q j))) =
      ∑ i, w i*(Z (u i)-Z (v i))*(g (u i)-g (v i)) := by
    obtain ⟨t,ht⟩ := hz
    have hu (a b : ℝ²) (d : ℝ) :
        d*(Z a-Z b)*(g a-g b)=d * ⟪a-b,g a • t-g b • t⟫_ℝ := by
      rw [ht,ht,← sub_smul,inner_smul_right,inner_sub_left]
      ring
    simp only [hu]
    exact heq (fun a => g a • t)
  refine planar_stress (A : Set ℝ²) X Y p q c hc R (fun _ _ => Iff.rfl)
    (fun a b h => ⟨(hh a b h).1,(hh a b h).2.1⟩) ?_ u v w m hw hm
    (fun i => ⟨(huv i).1,(huv i).2.1,hx i,hy i⟩) hsup (hlin X ha) (hlin Y hb) f
  intro i j k l hij hkl
  obtain ⟨hi,hj,he⟩ := hh _ _ hij
  obtain ⟨hk,hl,hf⟩ := hh _ _ hkl
  exact separate_contacts A hs X Y r hr hd i j k l hi hj hk hl he hf

theorem split_weights {I : Type} [Fintype I] (μ s : I → ℝ) (hn : ∀ i, 0 ≤ μ i)
    (hs : ∀ i, s i=1 ∨ s i= -1) (F : I → ℝ)
    (c : I → ℝ) (hc : ∀ i, c i=if s i=1 then μ i else 0)
    (T : Finset I) (ht : ∀ i, i ∈ T ↔ s i= -1 ∧ 0 < μ i) :
    ∑ i, μ i * s i * F i = (∑ i,c i*F i) - ∑ i : T, μ i * F i := by
  classical
  have he : (∑ i : T, μ i * F i) = ∑ i, if i ∈ T then μ i*F i else 0 := by
    rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
    exact Finset.sum_attach T (fun i => μ i*F i)
  rw [he,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases hs i with h|h
  · norm_num [hc,h,ht]
  · rcases (hn i).eq_or_lt with he|hl
    · simp [hc,h,he.symm,ht]
    · norm_num [hc,h,ht,hl]

set_option maxHeartbeats 1300000 in
theorem packing_stress_energy {I : Type} [Fintype I] (A : Finset ℝ²)
    (hs : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → 1 ≤ dist i j)
    (X Y : ℝ² → ℝ) (r : ℝ) (hr : 0 < r)
    (hd : ∀ p q, (X p-X q)^2 + (Y p-Y q)^2=r*dist p q^2)
    (ha : ∃ t, ∀ p, X p=⟪p,t⟫_ℝ) (hb : ∃ t, ∀ p, Y p=⟪p,t⟫_ℝ)
    (p q : I → ℝ²) (s : I → ℝ)
    (hm : ∀ i, p i ∈ A ∧ q i ∈ A ∧ X (q i)<X (p i) ∧
      (s i=1 ∧ dist (p i) (q i)=1 ∨ s i= -1 ∧ dist (p i) (q i)=diam (A : Set ℝ²)))
    (huniq : ∀ i j, p i=p j → q i=q j → i=j)
    (μ : I → ℝ) (hn : ∀ i, 0 ≤ μ i)
    (he : ∀ w : ℝ² → ℝ², ∑ i, μ i * s i * ⟪p i-q i,w (p i)-w (q i)⟫_ℝ =0)
    (v : ℝ² → ℝ²) :
    0 ≤ ∑ i, μ i * s i * ‖v (p i)-v (q i)‖^2 := by
  classical
  let c (i) := if s i=1 then μ i else 0
  let T := Finset.univ.filter (fun i => s i= -1 ∧ 0 < μ i)
  have ht (i) : i ∈ T ↔ s i= -1 ∧ 0 < μ i := by simp [T]
  have hpn (i) : s i=1 ∨ s i= -1 :=
    (hm i).2.2.2.imp And.left And.left
  have hsplit (F) := split_weights μ s hn hpn F c (fun _ => rfl) T ht
  have hc (i) : 0 ≤ c i := by unfold c; split; exact hn i; exact le_rfl
  have hunit (i) (hi : 0 < c i) : p i ∈ A ∧ q i ∈ A ∧ dist (p i) (q i)=1 := by
    obtain ⟨hp,hq,_,h⟩ := hm i
    refine ⟨hp,hq,?_⟩
    rcases h with h|h
    · exact h.2
    · norm_num [c,h.1] at hi
  let u := fun i : T => p i
  let w := fun i : T => q i
  let b := fun i : T => μ i
  have hpos (i) : 0 < b i := ((ht _).mp i.property).2
  have hdiam (i : T) : u i ∈ A ∧ w i ∈ A ∧ X (w i)<X (u i) ∧
      dist (u i) (w i)=diam (A : Set ℝ²) := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hm i
    have hi := ((ht _).mp i.property).1
    exact ⟨h₁,h₂,h₃,(h₄.resolve_left (by rintro ⟨h,_⟩; linarith)).2⟩
  have heq (g : ℝ² → ℝ²) : (∑ j,c j * ⟪p j-q j,g (p j)-g (q j)⟫_ℝ) =
      ∑ i, b i * ⟪u i-w i,g (u i)-g (w i)⟫_ℝ := by
    exact sub_eq_zero.mp ((hsplit (fun i => ⟪p i-q i,g (p i)-g (q i)⟫_ℝ)).symm.trans (he g))
  have h (f : ℝ² → ℝ) : 0 ≤ ∑ i, μ i*s i*(f (p i)-f (q i))^2 := by
    rw [hsplit (fun i => (f (p i)-f (q i))^2),sub_nonneg]
    exact scalar_comparison A hs X Y r hr hd ha hb p q c hc hunit u w b hpos hdiam
      (fun i j h h' => Subtype.ext (huniq _ _ h h')) heq f
  have hv (i) : ‖v (p i)-v (q i)‖^2 =
      (v (p i) 0-v (q i) 0)^2+(v (p i) 1-v (q i) 1)^2 := by
    rw [← dist_eq_norm,plane_sq]
  simp only [hv,mul_add,Finset.sum_add_distrib]
  exact add_nonneg (h (fun p => v p 0)) (h (fun p => v p 1))

theorem polar_zero {ι V : Type} [Fintype ι] [AddCommGroup V] [Module ℝ V]
    (B : V → V → ι → ℝ)
    (hexp : ∀ z v (t : ℝ) i, B (z+t • v) (z+t • v) i =
        B z z i + (2*t)*B z v i + t^2*B v v i)
    (μ : ι → ℝ) (hpos : ∀ z, 0 ≤ ∑ i, μ i * B z z i)
    {v : V} (hz : ∑ i, μ i * B v v i = 0) :
    ∀ z, ∑ i, μ i * B z v i = 0 := by
  intro z
  have h (t : ℝ) :
      0 ≤ (∑ i, μ i * B z z i) + (2*t) * ∑ i, μ i * B z v i := by
    have hh := hpos (z+t • v)
    have he (i) : μ i * B (z+t • v) (z+t • v) i =
        μ i*B z z i + (2*t)*(μ i*B z v i) + t^2*(μ i*B v v i) := by
      rw [hexp]; ring
    simp only [he,Finset.sum_add_distrib,← Finset.mul_sum,hz,mul_zero,add_zero] at hh
    exact hh
  apply le_antisymm
  · apply forever_linear (b:=∑ i, μ i * B z z i)
    intro t _
    linarith only [h (-t/2)]
  · have hh : -(∑ i, μ i * B z v i) ≤ 0 := by
      apply forever_linear (b:=∑ i, μ i * B z z i)
      intro t _
      linarith only [h (t/2)]
    linarith

-- A minimal positive dependence supports no other independent dependence.
theorem extreme_multiplier {I W : Type} [Fintype I] (a : W → I → ℝ)
    (μ : I → ℝ) (hn : ∀ i, 0 ≤ μ i) (hp : 0 < ∑ i, μ i)
    (he : ∀ w, ∑ i, μ i*a w i = 0)
    (hmin : ∀ ν : I → ℝ, (∀ i, 0 ≤ ν i) → (∀ w, ∑ i, ν i*a w i = 0) →
      0 < ∑ i, ν i → (∀ i, μ i=0 → ν i=0) → ∀ i, ν i=0 → μ i=0)
    (b : I → ℝ) (hb : ∀ w, ∑ i, μ i*b i*a w i=0) :
    ∃ t : ℝ, ∀ i, 0 < μ i → b i=t := by
  classical
  let S := Finset.univ.filter (fun i => 0 < μ i)
  have hs : S.Nonempty := by
    by_contra h
    apply hp.not_ge
    apply Finset.sum_nonpos
    exact fun i hi => le_of_not_gt (fun hm => h ⟨i,Finset.mem_filter.mpr ⟨hi,hm⟩⟩)
  obtain ⟨j,hj,hmin'⟩ := Finset.exists_min_image S b hs
  let ν := fun i => μ i*(b i-b j)
  have hq (i) (hi : 0 < μ i) : b j ≤ b i :=
    hmin' i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
  have hv (i) : 0 ≤ ν i := by
    rcases (hn i).eq_or_lt with h|h
    · simp [ν,← h]
    · exact mul_nonneg h.le (sub_nonneg.mpr (hq i h))
  have hz (w) : ∑ i, ν i*a w i = 0 := by
    have hh (i) : ν i*a w i = μ i*b i*a w i - b j*(μ i*a w i) := by unfold ν; ring
    simp only [hh,Finset.sum_sub_distrib,← Finset.mul_sum,hb,he,mul_zero,sub_zero]
  refine ⟨b j,?_⟩
  intro i hi
  by_contra h
  have ht := mul_pos hi (sub_pos.mpr (lt_of_le_of_ne (hq i hi) (Ne.symm h)))
  have ht' : 0 < ∑ i, ν i := lt_of_lt_of_le ht
    (Finset.single_le_sum (f:=ν) (fun k _ => hv k) (Finset.mem_univ _))
  have hj' := hmin ν hv hz ht' (by intro k hk; simp [ν,hk]) j (by simp [ν])
  exact (Finset.mem_filter.mp hj).2.ne' hj'

theorem quarter_turn :
    ∃ J : ℝ² → ℝ², (∀ p, J p=WithLp.toLp 2 ![-p 1,p 0]) ∧
      (∀ p q, J p-J q=J (p-q)) ∧ (∀ p q, ⟪J p,J q⟫_ℝ = ⟪p,q⟫_ℝ) ∧
      (∀ p, ⟪p,J p⟫_ℝ = 0) ∧
      ∀ p q, p ≠ 0 → ⟪p,q⟫_ℝ = 0 → ∃ t : ℝ, q=t • J p := by
  let J := fun p : ℝ² => (WithLp.toLp 2 ![-p 1,p 0] : ℝ²)
  refine ⟨J,fun _ => rfl,?_,?_,?_,?_⟩
  · intro p q
    ext i
    fin_cases i
    · change -p 1 - -q 1= -(p 1-q 1)
      ring
    · rfl
  · intro p q
    rw [plane_inner,plane_inner]
    change (-p 1)*(-q 1)+p 0*q 0=p 0*q 0+p 1*q 1
    ring
  · intro p
    rw [plane_inner]
    change p 0*(-p 1)+p 1*p 0=0
    ring
  · intro p q hn he
    rw [plane_inner] at he
    by_cases h : p 0=0
    · have hp : p 1 ≠ 0 := by
        intro h'
        apply hn
        ext i
        fin_cases i
        · exact h
        · exact h'
      rw [h,zero_mul,zero_add] at he
      have hq := (mul_eq_zero.mp he).resolve_left hp
      refine ⟨-(q 0/p 1),?_⟩
      ext i
      fin_cases i
      · change q 0= -(q 0/p 1)*(-p 1)
        rw [neg_mul_neg,div_mul_cancel₀ _ hp]
      · change q 1= -(q 0/p 1)*p 0
        rw [h,hq,mul_zero]
    · refine ⟨q 1/p 0,?_⟩
      ext i
      fin_cases i
      · change q 0=(q 1/p 0)*(-p 1)
        field_simp
        linarith
      · change q 1=(q 1/p 0)*p 0
        rw [div_mul_cancel₀ _ h]

set_option maxHeartbeats 1400000 in
theorem rigid_stress {I : Type} [Fintype I] (p q : I → ℝ²) (s μ : I → ℝ)
    (hd : ∀ i, p i ≠ q i) (hs : ∀ i, s i ≠ 0)
    (hn : ∀ i, 0 ≤ μ i) (hp : 0 < ∑ i, μ i)
    (heq : ∀ w : ℝ² → ℝ², ∑ i, μ i * s i * ⟪p i-q i,w (p i)-w (q i)⟫_ℝ = 0)
    (hm : ∀ ν : I → ℝ, (∀ i, 0 ≤ ν i) →
        (∀ w : ℝ² → ℝ², ∑ i, ν i * s i * ⟪p i-q i,w (p i)-w (q i)⟫_ℝ = 0) →
        0 < ∑ i, ν i → (∀ i, μ i=0 → ν i=0) → ∀ i, ν i=0 → μ i=0)
    (v : ℝ² → ℝ²) (hv : ∀ i, 0 ≤ s i * ⟪p i-q i,v (p i)-v (q i)⟫_ℝ)
    (hf : ∀ w : ℝ² → ℝ², ∑ i, μ i * s i * ⟪w (p i)-w (q i),v (p i)-v (q i)⟫_ℝ = 0) :
    ∃ (t : ℝ) (u : ℝ²), ∀ i, 0 < μ i →
      (v (p i) = u + t • (WithLp.toLp 2 ![-p i 1,p i 0] : ℝ²)) ∧
      (v (q i) = u + t • (WithLp.toLp 2 ![-q i 1,q i 0] : ℝ²)) := by
  classical
  let a (w : ℝ² → ℝ²) (i) := s i * ⟪p i-q i,w (p i)-w (q i)⟫_ℝ
  have he (w) : ∑ i, μ i*a w i=0 := by simpa only [a,mul_assoc] using heq w
  have hmin (ν : I → ℝ) (hn' : ∀ i, 0 ≤ ν i) (he' : ∀ w, ∑ i, ν i*a w i=0) :=
    hm ν hn' (fun w => by simpa only [a,mul_assoc] using he' w)
  obtain ⟨J,hJ,hsub,horth,_,hturn⟩ := quarter_turn
  have hperp (i) (hi : 0 < μ i) :
      ∃ t : ℝ, v (p i)-v (q i) = t • J (p i-q i) := by
    have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => mul_nonneg (hn j) (hv j))).mp (he v) i (Finset.mem_univ _)
    have h₁ := (mul_eq_zero.mp hz).resolve_left hi.ne'
    have h₂ := (mul_eq_zero.mp h₁).resolve_left (hs i)
    exact hturn _ _ (sub_ne_zero.mpr (hd i)) h₂
  choose! b hb using hperp
  have hrot (w) : ∑ i, μ i*b i*a w i=0 := by
    refine Eq.trans ?_ (hf (fun t => J (w t)))
    apply Finset.sum_congr rfl
    intro i _
    rcases (hn i).eq_or_lt with h|h
    · simp [← h]
    · dsimp only [a]
      rw [hb i h,hsub,inner_smul_right,horth,real_inner_comm (p i-q i) (w (p i)-w (q i))]
      ring
  obtain ⟨t,ht⟩ := extreme_multiplier a μ hn hp he hmin b hrot
  let g (x) := v x - t • J x
  have hg (i) (hi : 0 < μ i) : g (p i)=g (q i) := by
    have h := hb i hi
    rw [ht i hi,← hsub,smul_sub] at h
    unfold g
    rw [sub_eq_iff_eq_add.mp h]
    abel
  obtain ⟨j,hj⟩ : ∃ i, 0 < μ i := by
    by_contra! h
    exact hp.not_ge (Finset.sum_nonpos (fun i _ => h i))
  let u := g (p j)
  let d (x : ℝ²) : ℝ := if g x=u then 1 else 0
  have hc (w) : ∑ i, μ i*d (p i)*a w i=0 := by
    refine Eq.trans ?_ (heq (fun x => d x • w x))
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases (hn i).eq_or_lt with h|h
    · simp [← h]
    · have h' : d (p i)=d (q i) := by unfold d; rw [hg i h]
      dsimp only [a]
      rw [h',← smul_sub,inner_smul_right]
      ring
  obtain ⟨c,hc'⟩ := extreme_multiplier a μ hn hp he hmin (fun i => d (p i)) hc
  have h₁ : 1=c := (show d (p j)=1 from if_pos rfl).symm.trans (hc' j hj)
  refine ⟨t,u,?_⟩
  intro i hi
  have h₂ := (hc' i hi).trans h₁.symm
  have hu : g (p i)=u := by
    by_contra he
    simp [d,he] at h₂
  have hv := (hg i hi).symm.trans hu
  rw [← hJ,← hJ]
  exact ⟨sub_eq_iff_eq_add.mp hu,sub_eq_iff_eq_add.mp hv⟩

theorem axis_coordinates (a b : ℝ²) (D : ℝ) (hd : dist a b=D) (hp : 0 < D) :
    ∃ (X Y : ℝ² → ℝ) (e n : ℝ²), X a=0 ∧ X b=D ∧ Y a=0 ∧ Y b=0 ∧ n ≠ 0 ∧
      (∀ p q, X p-X q=⟪p-q,e⟫_ℝ) ∧ (∀ p q, Y p-Y q=⟪p-q,n⟫_ℝ) ∧
      (∀ p q, dist p q^2=(X p-X q)^2+(Y p-Y q)^2) := by
  let e := D⁻¹ • (b-a)
  obtain ⟨J,hJ,hsub,ho,hr,_⟩ := quarter_turn
  let n := J e
  have he : ‖e‖=1 := by
    dsimp only [e]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),← dist_eq_norm,dist_comm,hd,
      inv_mul_cancel₀ hp.ne']
  have hn : n ≠ 0 := by
    have hu := ho e e
    rw [real_inner_self_eq_norm_sq e,he] at hu
    intro hz
    rw [show J e=0 from hz,inner_zero_left] at hu
    norm_num at hu
  let X (p) := ⟪p-a,e⟫_ℝ
  let Y (p) := ⟪p-a,n⟫_ℝ
  have hb : b-a=D • e := by unfold e; rw [smul_smul,mul_inv_cancel₀ hp.ne',one_smul]
  have hx (p q) : X p-X q=⟪p-q,e⟫_ℝ := by
    dsimp only [X]; rw [← inner_sub_left,sub_sub_sub_cancel_right]
  have hy (p q) : Y p-Y q=⟪p-q,n⟫_ℝ := by
    dsimp only [Y]; rw [← inner_sub_left,sub_sub_sub_cancel_right]
  refine ⟨X,Y,e,n,by simp [X],?_,by simp [Y],?_,hn,hx,hy,?_⟩
  · dsimp only [X]
    rw [hb,real_inner_smul_left,real_inner_self_eq_norm_sq,he]
    ring
  · dsimp only [Y,n]
    rw [hb,real_inner_smul_left,hr,mul_zero]
  · intro p q
    have hunit : e 0^2+e 1^2=1 := by
      have := plane_inner e e
      rw [real_inner_self_eq_norm_sq,he] at this
      nlinarith
    rw [hx,hy,dist_eq_norm,← real_inner_self_eq_norm_sq,plane_inner,plane_inner,plane_inner]
    have hn0 : n 0= -e 1 := by unfold n; rw [hJ]; rfl
    have hn1 : n 1=e 0 := by unfold n; rw [hJ]; rfl
    rw [hn0,hn1]
    linear_combination - ((p-q) 0 ^ 2 + (p-q) 1 ^ 2) * hunit

theorem axis_lens {V : Type} [MetricSpace V] (A : Finset V) (a b : V) (D : ℝ)
    (ha : a ∈ A) (hb : b ∈ A) (hp : 0 < D)
    (hdiam : ∀ i ∈ A, ∀ j ∈ A, dist i j ≤ D)
    (X Y : V → ℝ) (hxa : X a=0) (hxb : X b=D) (hya : Y a=0) (hyb : Y b=0)
    (hd : ∀ p q, dist p q^2=(X p-X q)^2+(Y p-Y q)^2) :
    (∀ p ∈ A, 0 ≤ X p ∧ X p ≤ D ∧ (p ≠ a → 0 < X p) ∧ (p ≠ b → X p < D)) ∧
    (∀ p ∈ A, Y p=0 → ∀ q ∈ A, dist p q=D → p=a ∨ p=b) ∧
    (∀ p ∈ A, ∀ q ∈ A, dist a p=D → dist b q=D → 0 ≤ Y p*Y q) := by
  have hsq (p) (hp' : p ∈ A) (q) (hq : q ∈ A) : (X p-X q)^2+(Y p-Y q)^2 ≤ D^2 := by
    rw [← hd]
    exact pow_le_pow_left₀ dist_nonneg (hdiam _ hp' _ hq) 2
  have hbd (p) (h : p ∈ A) :
      0 ≤ X p ∧ X p ≤ D ∧ (p ≠ a → 0 < X p) ∧ (p ≠ b → X p < D) := by
    have h₁ := hsq p h a ha
    have h₂ := hsq p h b hb
    rw [hxa,hya] at h₁
    rw [hxb,hyb] at h₂
    have h₃ := hd p a
    have h₄ := hd p b
    rw [hxa,hya] at h₃
    rw [hxb,hyb] at h₄
    refine ⟨nonneg_of_mul_nonneg_right ?_ hp,?_,?_,?_⟩
    · nlinarith [sq_nonneg (X p),sq_nonneg (Y p)]
    · nlinarith [sq_nonneg (Y p)]
    · intro hne
      apply pos_of_mul_pos_right _ hp.le
      nlinarith [sq_pos_of_pos (dist_pos.mpr hne)]
    · intro hne
      apply lt_of_mul_lt_mul_left _ hp.le
      nlinarith [sq_pos_of_pos (dist_pos.mpr hne)]
  refine ⟨hbd,?_,?_⟩
  · intro p hp' hpx q hq h
    by_contra! hh
    have hl := (hbd p hp').2.2.1 hh.1
    have hu := (hbd p hp').2.2.2 hh.2
    have he := hd p q
    rw [h,hpx] at he
    rcases le_or_gt (X q) (X p) with hle|hlt
    · have h₁ := hsq b hb q hq
      rw [hxb,hyb] at h₁
      nlinarith [mul_pos (sub_pos.mpr hu) (show 0 < D+X p-2*X q by linarith)]
    · have h₁ := hsq a ha q hq
      rw [hxa,hya] at h₁
      nlinarith [mul_pos hl (show 0 < 2*X q-X p by linarith)]
  · intro p hp' q hq h₁ h₂
    have he := hd a p
    have hf := hd b q
    rw [hxa,hya,h₁] at he
    rw [hxb,hyb,h₂] at hf
    have hg := hsq p hp' q hq
    have hm := mul_nonneg (sub_nonneg.mpr (hbd p hp').2.1) (hbd q hq).1
    linarith only [he,hf,hg,hm]

theorem upper_separation {x y u v : ℝ} (hx : 0 < x) (hu : u ≤ 0) (hy : 0 < y)
    (hv : 0 < v) (hp : x^2+y^2=1) (hq : u^2+v^2=1)
    (hl : 1 ≤ (x-1)^2+y^2) (hr : 1 ≤ (u+1)^2+v^2) :
    (x-1-u)^2+(y-v)^2 < 1 := by
  have ha : x ≤ 1/2 := by linarith
  have hb : -(1/2) ≤ u := by linarith
  have hc : x-u ≤ 1 := by linarith
  have hd : 0 < x-u := by linarith
  have h : (y-v)^2 ≤ (x-u)/2 := by
    rcases le_total y v with h|h
    · nlinarith [mul_nonneg (sub_nonneg.mpr h) hy.le,
        mul_nonneg (sub_nonneg.mpr ha) hx.le,sq_nonneg u]
    · nlinarith [mul_nonneg (sub_nonneg.mpr h) hv.le,
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hb) hu,sq_nonneg x]
  nlinarith [mul_nonneg hd.le (sub_nonneg.mpr hc)]

-- If an upper contact leans forward, the next upper contact must
-- lean forward too. The endpoints cannot coincide, by triangle-freeness.
theorem next_tilt {V : Type} [MetricSpace V] (A : Finset V)
    (hs : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → 1 ≤ dist i j)
    (htri : ¬ ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A,
      dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)
    (X Y : V → ℝ) (hd : ∀ p q, dist p q^2=(X p-X q)^2+(Y p-Y q)^2)
    (i j p q : V) (hi : i ∈ A) (hj : j ∈ A) (hp : p ∈ A) (hq : q ∈ A)
    (hij : X i+1=X j) (hy : Y i=0) (hz : Y j=0)
    (hip : dist i p=1) (hjq : dist j q=1)
    (hpy : 0 < Y p) (hqy : 0 < Y q) (h : X i<X p) : X j<X q := by
  have hu : dist i j=1 := by
    have hh := hd i j
    rw [← hij,hy,hz] at hh
    nlinarith [dist_nonneg (x:=i) (y:=j)]
  have hpq : p ≠ q := by
    rintro rfl
    exact htri ⟨i,hi,j,hj,p,hp,hu,hjq,hip⟩
  have hpi := hd i p
  have hqj := hd j q
  rw [hip,hy] at hpi
  rw [hjq,hz] at hqj
  have hge (p) (hp : p ∈ A) (q) (hq : q ∈ A) (hne : p ≠ q) :
      1 ≤ (X p-X q)^2+(Y p-Y q)^2 := by
    rw [← hd]
    nlinarith [hs _ hp _ hq hne]
  have hl := hge _ hp _ hj (by intro he; rw [he,hz] at hpy; exact lt_irrefl _ hpy)
  have hr := hge _ hq _ hi (by intro he; rw [he,hy] at hqy; exact lt_irrefl _ hqy)
  rw [hz] at hl
  rw [hy] at hr
  by_contra! hle
  have hh := upper_separation (sub_pos.mpr h) (sub_nonpos.mpr hle) hpy hqy
    (by linarith only [hpi]) (by linarith only [hqj])
    (by rw [← hij] at hl; linarith only [hl])
    (by rw [← hij]; linarith only [hr])
  rw [← hij] at hh
  linarith only [hh,hge p hp q hq hpq]

set_option maxHeartbeats 650000 in
theorem side_tilts {V : Type} [MetricSpace V] (A S : Finset V) (a b : V) (D : ℝ)
    (hs : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → 1 ≤ dist i j)
    (htri : ¬ ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A,
      dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)
    (hsub : S ⊆ A) (hb : b ∈ S)
    (X Y : V → ℝ) (hd : ∀ p q, dist p q^2=(X p-X q)^2+(Y p-Y q)^2)
    (hxa : X a=0) (hxb : X b=D) (hy : ∀ p ∈ S, Y p=0)
    (hbd : ∀ p ∈ A, 0 ≤ X p ∧ X p ≤ D ∧ (p ≠ a → 0 < X p) ∧ (p ≠ b → X p < D))
    (hprev : ∀ p ∈ S, p ≠ a → ∃ q ∈ S, X q+1=X p)
    (hdiam : ∀ p ∈ A, Y p=0 → ∀ q ∈ A, dist p q=D → p=a ∨ p=b)
    (hforce : ∀ p ∈ S,
      (∃ q ∈ A, dist p q=1 ∧ 0 < Y q) ∨ (∃ q ∈ A, dist p q=D ∧ Y q < 0))
    (h₀ : ∀ q ∈ A, dist a q=D → 0 ≤ Y q) :
    (∀ p ∈ S, ∀ q ∈ A, dist p q=1 → 0 < Y q → X p<X q) ∧
    ∃ q ∈ A, dist b q=D ∧ Y q < 0 := by
  classical
  have main (p) (hp : p ∈ S) (q) (hq : q ∈ A) (h : dist p q=1)
      (hqy : 0 < Y q) : X p < X q := by
    let B := S.filter fun i => ∃ j ∈ A, dist i j=1 ∧ 0 < Y j ∧ X j ≤ X i
    by_contra! hn
    obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image B X
      ⟨p,Finset.mem_filter.mpr ⟨hp,q,hq,h,hqy,hn⟩⟩
    obtain ⟨hiS,j,hj,he,hj',hl⟩ := Finset.mem_filter.mp hi
    have hia : i ≠ a := by
      intro hh
      have hja : j ≠ a := by intro h; rw [h,← hh,hy _ hiS] at hj'; exact lt_irrefl _ hj'
      have hpos := (hbd _ hj).2.2.1 hja
      rw [hh,hxa] at hl
      linarith
    obtain ⟨k,hk,hk'⟩ := hprev i hiS hia
    have hkb : k ≠ b := by
      intro heq
      have hu := (hbd _ (hsub hiS)).2.1
      rw [heq,hxb] at hk'
      linarith
    rcases hforce _ hk with ⟨l,hla,hkl,hyl⟩|⟨l,hla,hkl,hyl⟩
    · have hlt : X k < X l := by
        by_contra! hle
        have := hmin k (Finset.mem_filter.mpr ⟨hk,l,hla,hkl,hyl,hle⟩)
        linarith
      exact hl.not_gt (next_tilt A hs htri X Y hd k i l j (hsub hk) (hsub hiS)
        hla hj hk' (hy _ hk) (hy _ hiS) hkl he hyl hj' hlt)
    · have hka := (hdiam _ (hsub hk) (hy _ hk) _ hla hkl).resolve_right hkb
      rw [hka] at hkl
      exact hyl.not_ge (h₀ _ hla hkl)
  refine ⟨main,?_⟩
  rcases hforce _ hb with ⟨q,hq,h,h'⟩|h
  · have := main _ hb _ hq h h'
    exact False.elim (this.not_ge ((hbd _ hq).2.1.trans_eq hxb.symm))
  · exact h

theorem supported_velocity (A S : Finset ℝ²) (D : ℝ) (v : ℝ² → ℝ²)
    (hz : ∀ i, i ∉ S → v i=0)
    (h : ∀ p ∈ S, ∀ q ∈ A, (dist p q=1 → 0 ≤ ⟪p-q,v p-v q⟫_ℝ) ∧
        (dist p q=D → ⟪p-q,v p-v q⟫_ℝ ≤ 0)) :
    (∀ p ∈ A, ∀ q ∈ A, dist p q=1 → 0 ≤ ⟪p-q,v p-v q⟫_ℝ) ∧
    (∀ p ∈ A, ∀ q ∈ A, dist p q=D → ⟪p-q,v p-v q⟫_ℝ ≤ 0) := by
  have hh (p) (hp : p ∈ A) (q) (hq : q ∈ A) :
      (dist p q=1 → 0 ≤ ⟪p-q,v p-v q⟫_ℝ) ∧
      (dist p q=D → ⟪p-q,v p-v q⟫_ℝ ≤ 0) := by
    by_cases h₁ : p ∈ S
    · exact h p h₁ q hq
    by_cases h₂ : q ∈ S
    · rw [dist_comm,← neg_sub q p,← neg_sub (v q) (v p),inner_neg_left,inner_neg_right,neg_neg]
      exact h q h₂ p hp
    · simp [hz p h₁,hz q h₂]
  exact ⟨fun p hp q hq => (hh _ hp _ hq).1,fun p hp q hq => (hh _ hp _ hq).2⟩

theorem escape_side (A S : Finset ℝ²) (a b k : ℝ²) (D : ℝ)
    (ha : a ∈ S) (hb : b ∈ S) (hk : k ∈ S) (hab : a ≠ b) (hak : a ≠ k) (hbk : b ≠ k)
    (hD : 1 < D) (Y : ℝ² → ℝ) (n : ℝ²) (hn : n ≠ 0)
    (hy : ∀ p ∈ S, Y p=0) (hY : ∀ p q, Y p-Y q=⟪p-q,n⟫_ℝ)
    (hlock : ∀ v : ℝ² → ℝ²,
      (∀ p ∈ A, ∀ q ∈ A, dist p q=1 → 0 ≤ ⟪p-q,v p-v q⟫_ℝ) →
      (∀ p ∈ A, ∀ q ∈ A, dist p q=D → ⟪p-q,v p-v q⟫_ℝ ≤ 0) →
      ∀ p ∈ S, ∀ q ∈ S, p ≠ q → v p=v q → ∀ r ∈ S, v r=v p) :
    ∀ p ∈ S, (∃ q ∈ A, dist p q=1 ∧ 0 < Y q) ∨ (∃ q ∈ A, dist p q=D ∧ Y q < 0) := by
  classical
  intro p hp
  by_contra! h
  let v (i : ℝ²) : ℝ² := if i=p then n else 0
  have hz (i) (hi : i ∉ ({p} : Finset ℝ²)) : v i=0 :=
    if_neg (mt Finset.mem_singleton.mpr hi)
  have he (q : ℝ²) (hneq : p ≠ q) : ⟪p-q,v p-v q⟫_ℝ = -Y q := by
    rw [show v p=n from if_pos rfl,show v q=0 from if_neg hneq.symm,
      sub_zero,← hY,hy p hp,zero_sub]
  have hboth := supported_velocity A {p} D v hz (by
    intro i hi q hq
    obtain rfl := Finset.mem_singleton.mp hi
    constructor
    · intro hd
      rw [he _ (by intro h'; rw [h',dist_self] at hd; norm_num at hd)]
      exact neg_nonneg.mpr (h.1 q hq hd)
    · intro hd
      rw [he _ (by intro h'; rw [h',dist_self] at hd; linarith)]
      exact neg_nonpos.mpr (h.2 q hq hd))
  have hfix (x y) (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) (hx' : x ≠ p) (hy' : y ≠ p) :
      False := by
    have hh := hlock v hboth.1 hboth.2 x hx y hy hxy (by simp [v,hx',hy']) p hp
    exact hn (by simpa [v,hx'] using hh)
  by_cases hpa : a=p
  · exact hfix b k hb hk hbk (by rwa [← hpa,ne_comm]) (by rw [← hpa]; exact hak.symm)
  by_cases hpb : b=p
  · exact hfix a k ha hk hak hpa (by rw [← hpb]; exact hbk.symm)
  exact hfix a b ha hb hab hpa hpb

-- A common translation strictly relaxes every external constraint.
-- A sufficiently small bend of one point then survives all of them.
set_option maxHeartbeats 850000 in
theorem slide_chain (A S : Finset ℝ²) (a b k : ℝ²) (D : ℝ)
    (ha : a ∈ S) (hb : b ∈ S) (hk : k ∈ S) (hab : a ≠ b) (hak : a ≠ k) (hbk : b ≠ k)
    (X Y : ℝ² → ℝ) (e n : ℝ²) (hn : n ≠ 0)
    (hx : ∀ p q, X p-X q=⟪p-q,e⟫_ℝ)
    (hy : ∀ p ∈ S, Y p=0) (hY : ∀ p q, Y p-Y q=⟪p-q,n⟫_ℝ)
    (hstr : ∀ p ∈ S, ∀ q ∈ A, q ∉ S →
      (dist p q=1 → X p<X q) ∧ (dist p q=D → X q<X p))
    (hlock : ∀ v : ℝ² → ℝ²,
      (∀ p ∈ A, ∀ q ∈ A, dist p q=1 → 0 ≤ ⟪p-q,v p-v q⟫_ℝ) →
      (∀ p ∈ A, ∀ q ∈ A, dist p q=D → ⟪p-q,v p-v q⟫_ℝ ≤ 0) →
      ∀ p ∈ S, ∀ q ∈ S, p ≠ q → v p=v q → ∀ r ∈ S, v r=v p) : False := by
  classical
  let w (p : ℝ²) := if p=k then n else 0
  let v (t : ℝ) (p : ℝ²) : ℝ² := if p ∈ S then -e+t • w p else 0
  have hzero (p) (hp : p ∈ S) (q) (hq : q ∈ S) (r) : ⟪p-q,w r⟫_ℝ =0 := by
    have hh := hY p q
    unfold w
    split
    · rw [← hh,hy _ hp,hy _ hq,sub_zero]
    · simp
  have happ (p) (hp : p ∈ S) (q) (hq : q ∈ A) :
      ∀ᶠ t in 𝓝[>] (0:ℝ),
        (dist p q=1 → 0 ≤ ⟪p-q,v t p-v t q⟫_ℝ) ∧
        (dist p q=D → ⟪p-q,v t p-v t q⟫_ℝ ≤ 0) := by
    by_cases h : q ∈ S
    · apply Eventually.of_forall
      intro t
      simp only [v,if_pos hp,if_pos h,add_sub_add_left_eq_sub,inner_sub_right,
        inner_smul_right,hzero p hp q h]
      simp
    · let F (t : ℝ) := - (X p-X q)+t * ⟪p-q,w p⟫_ℝ
      have hf : Continuous F := by unfold F; fun_prop
      have he (t : ℝ) : ⟪p-q,v t p-v t q⟫_ℝ =F t := by
        simp [v,hp,h,inner_add_right,inner_smul_right,F,hx]
      have hlim : Tendsto F (𝓝[>] 0) (𝓝 (F 0)) :=
        (hf.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds
      have h₁ : ∀ᶠ t in 𝓝[>] (0:ℝ), dist p q=1 → 0 ≤ F t := by
        by_cases hd : dist p q=1
        · have hf₀ : 0 < F 0 := by simp [F]; linarith [(hstr p hp q hq h).1 hd]
          filter_upwards [hlim.eventually (Ioi_mem_nhds hf₀)] with t ht _
          exact (show 0 < F t from ht).le
        · exact Eventually.of_forall (fun _ he => (hd he).elim)
      have h₂ : ∀ᶠ t in 𝓝[>] (0:ℝ), dist p q=D → F t ≤ 0 := by
        by_cases hd : dist p q=D
        · have hf₀ : F 0 < 0 := by simp [F]; linarith [(hstr p hp q hq h).2 hd]
          filter_upwards [hlim.eventually (Iio_mem_nhds hf₀)] with t ht _
          exact (show F t < 0 from ht).le
        · exact Eventually.of_forall (fun _ he => (hd he).elim)
      simp only [he]
      exact h₁.and h₂
  have hall : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ p ∈ S, ∀ q ∈ A,
      (dist p q=1 → 0 ≤ ⟪p-q,v t p-v t q⟫_ℝ) ∧
      (dist p q=D → ⟪p-q,v t p-v t q⟫_ℝ ≤ 0) :=
    (Finset.eventually_all S).mpr fun p hp =>
      (Finset.eventually_all A).mpr (happ p hp)
  obtain ⟨t,ht,ht'⟩ := (hall.and (self_mem_nhdsWithin : Set.Ioi (0:ℝ) ∈ 𝓝[>] 0)).exists
  have ht0 : 0 < t := ht'
  have hu := supported_velocity A S D (v t) (fun i hi => if_neg hi) ht
  have he := hlock (v t) hu.1 hu.2 a ha b hb hab (by simp [v,w,hak,hbk,ha,hb]) k hk
  have : t • n = 0 := by simpa [v,w,hak,ha,hk] using he
  exact (smul_ne_zero ht0.ne' hn) this

-- If no diameter leaves the left end downwards, all upper contacts lean
-- right and the right end must have a downward diameter. No upward
-- diameter can then leave the left end either. Reflecting gives the
-- same rightward tilt below. Translating the chain left creates slack.
set_option maxHeartbeats 1300000 in
theorem downward_required (A S : Finset ℝ²) (a b k : ℝ²) (D : ℝ)
    (hs : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → 1 ≤ dist i j)
    (htri : ¬ ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A,
      dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)
    (hsub : S ⊆ A) (ha : a ∈ S) (hb : b ∈ S) (hk : k ∈ S)
    (hab : a ≠ b) (hak : a ≠ k) (hbk : b ≠ k)
    (hD : 1 < D) (hdiam : ∀ i ∈ A, ∀ j ∈ A, dist i j ≤ D)
    (X Y : ℝ² → ℝ) (e n : ℝ²) (hn : n ≠ 0)
    (hx : ∀ p q, X p-X q=⟪p-q,e⟫_ℝ)
    (hy : ∀ p ∈ S, Y p=0) (hY : ∀ p q, Y p-Y q=⟪p-q,n⟫_ℝ)
    (hd : ∀ p q, dist p q^2=(X p-X q)^2+(Y p-Y q)^2)
    (hxa : X a=0) (hxb : X b=D)
    (hprev : ∀ p ∈ S, p ≠ a → ∃ q ∈ S, X q+1=X p)
    (hlock : ∀ v : ℝ² → ℝ²,
      (∀ p ∈ A, ∀ q ∈ A, dist p q=1 → 0 ≤ ⟪p-q,v p-v q⟫_ℝ) →
      (∀ p ∈ A, ∀ q ∈ A, dist p q=D → ⟪p-q,v p-v q⟫_ℝ ≤ 0) →
      ∀ p ∈ S, ∀ q ∈ S, p ≠ q → v p=v q → ∀ r ∈ S, v r=v p) :
    ∃ q ∈ A, dist a q=D ∧ Y q < 0 := by
  by_contra! hno
  obtain ⟨hbd,hdia,hcross⟩ :=
    axis_lens A a b D (hsub ha) (hsub hb) (by linarith) hdiam X Y hxa hxb
      (hy a ha) (hy b hb) hd
  have hf := escape_side A S a b k D ha hb hk hab hak hbk hD Y n hn hy hY hlock
  obtain ⟨hfwd,q,hq,hq',hneg⟩ := side_tilts A S a b D hs htri hsub hb X Y hd
    hxa hxb hy hbd hprev hdia hf hno
  have hno' (i) (hi : i ∈ A) (he : dist a i=D) : 0 ≤ -Y i := by
    by_contra! h
    exact (hcross i hi q hq he hq').not_gt (mul_neg_of_pos_of_neg (by linarith) hneg)
  have hy' (u) (hu : u ∈ S) : -Y u=0 := by rw [hy u hu,neg_zero]
  have hY' (u v) : -Y u - -Y v=⟪u-v,-n⟫_ℝ := by rw [inner_neg_right,← hY]; ring
  have hd' (u v) : dist u v^2=(X u-X v)^2+(-Y u - -Y v)^2 := by rw [hd]; ring
  have hdia' (u) (hu : u ∈ A) (he : -Y u=0) := hdia u hu (neg_eq_zero.mp he)
  have hf' := escape_side A S a b k D ha hb hk hab hak hbk hD (fun z => -Y z)
    (-n) (neg_ne_zero.mpr hn) hy' hY' hlock
  have hlow := (side_tilts A S a b D hs htri hsub hb X (fun z => -Y z) hd'
    hxa hxb hy' hbd hprev hdia' hf' hno').1
  apply slide_chain A S a b k D ha hb hk hab hak hbk X Y e n hn hx hy hY _ hlock
  intro i hi j hj hj'
  constructor
  · intro h
    rcases lt_trichotomy 0 (Y j) with hh|hh|hh
    · exact hfwd _ hi _ hj h hh
    · have h₁ := hd i j
      rw [h,hy i hi,← hh] at h₁
      by_contra! hle
      have he : X j+1=X i := by nlinarith
      have hia : i ≠ a := by
        intro h
        rw [h,hxa] at he
        linarith [(hbd j hj).1]
      obtain ⟨t,ht,he'⟩ := hprev i hi hia
      have htj : t=j := by
        have h₂ := hd t j
        rw [hy t ht,← hh,show X t=X j by linarith] at h₂
        exact dist_eq_zero.mp (by nlinarith)
      exact hj' (htj ▸ ht)
    · exact hlow _ hi _ hj h (neg_pos.mpr hh)
  · intro h
    rcases hdia _ (hsub hi) (hy _ hi) _ hj h with he|he
    · rw [he] at h
      have hh : Y j=0 := by linarith [hno j hj h,hno' j hj h]
      have h₁ := hd a j
      rw [h,hxa,hy a ha,hh] at h₁
      have ht : X j < D := (hbd j hj).2.2.2 (fun e => hj' (e.symm ▸ hb))
      have h₀ := (hbd j hj).1
      nlinarith
    · rw [he,hxb]
      exact (hbd j hj).2.2.2 (fun h => hj' (h.symm ▸ hb))

theorem unlocked_chain (A S : Finset ℝ²) (a b : ℝ²) (D : ℝ)
    (hs : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → 1 ≤ dist i j)
    (htri : ¬ ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A,
      dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)
    (hsub : S ⊆ A) (ha : a ∈ S) (hb : b ∈ S)
    (hD : 1 < D) (hdiam : ∀ i ∈ A, ∀ j ∈ A, dist i j ≤ D)
    (X Y : ℝ² → ℝ) (e n : ℝ²) (hn : n ≠ 0)
    (hx : ∀ p q, X p-X q=⟪p-q,e⟫_ℝ)
    (hy : ∀ p ∈ S, Y p=0) (hY : ∀ p q, Y p-Y q=⟪p-q,n⟫_ℝ)
    (hd : ∀ p q, dist p q^2=(X p-X q)^2+(Y p-Y q)^2)
    (hxa : X a=0) (hxb : X b=D)
    (hprev : ∀ p ∈ S, p ≠ a → ∃ q ∈ S, X q+1=X p)
    (hnext : ∀ p ∈ S, p ≠ b → ∃ q ∈ S, X p+1=X q)
    (hlock : ∀ v : ℝ² → ℝ²,
      (∀ p ∈ A, ∀ q ∈ A, dist p q=1 → 0 ≤ ⟪p-q,v p-v q⟫_ℝ) →
      (∀ p ∈ A, ∀ q ∈ A, dist p q=D → ⟪p-q,v p-v q⟫_ℝ ≤ 0) →
      ∀ p ∈ S, ∀ q ∈ S, p ≠ q → v p=v q → ∀ r ∈ S, v r=v p) :
    False := by
  have hab : a ≠ b := fun he => by rw [he,hxb] at hxa; linarith
  obtain ⟨k,hk,hk'⟩ := hnext a ha hab
  have hak : a ≠ k := fun he => by rw [← he] at hk'; linarith
  have hbk : b ≠ k := fun he => by rw [← he,hxb,hxa] at hk'; linarith
  obtain ⟨p,hp,h₁,h₂⟩ := downward_required A S a b k D hs htri hsub ha hb hk hab hak hbk
    hD hdiam X Y e n hn hx hy hY hd hxa hxb hprev hlock
  let U := fun p => D-X p
  let V := fun p => -Y p
  have hU (p q) : U p-U q=⟪p-q,-e⟫_ℝ := by unfold U; rw [inner_neg_right,← hx]; ring
  have hV (p q) : V p-V q=⟪p-q,-n⟫_ℝ := by unfold V; rw [inner_neg_right,← hY]; ring
  have hd' (p q) : dist p q^2=(U p-U q)^2+(V p-V q)^2 := by unfold U V; rw [hd]; ring
  have hb' : U b=0 := by simp [U,hxb]
  have ha' : U a=D := by simp [U,hxa]
  have hp' (p) (hp : p ∈ S) (he : p ≠ b) : ∃ q ∈ S,U q+1=U p := by
    obtain ⟨q,hq,hq'⟩ := hnext _ hp he
    exact ⟨q,hq,by unfold U; linarith⟩
  obtain ⟨q,hq,h₃,h₄⟩ := downward_required A S b a k D hs htri hsub hb ha hk hab.symm hbk hak
    hD hdiam U V (-e) (-n) (neg_ne_zero.mpr hn) hU
    (by intro i hi; simp [V,hy _ hi]) hV hd' hb' ha' hp' hlock
  obtain ⟨_,_,hcross⟩ := axis_lens A a b D (hsub ha) (hsub hb) (by linarith)
    hdiam X Y hxa hxb (hy a ha) (hy b hb) hd
  exact (hcross p hp q hq h₁ h₃).not_gt (mul_neg_of_neg_of_pos h₂ (by unfold V at h₄; linarith))

theorem equilibrium_diameter {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (E : Finset (V × V)) (g : V × V → ℝ) (hne : E.Nonempty)
    (h : ∀ e ∈ E, (0 < g e ∧ dist e.1 e.2=1) ∨ g e < 0)
    (he : ∀ w : V → V, ∑ e ∈ E, g e * ⟪e.1-e.2,w e.1-w e.2⟫_ℝ = 0) :
    ∃ e ∈ E, g e < 0 := by
  by_contra! hno
  have hp (e) (he' : e ∈ E) : 0 < g e * ⟪e.1-e.2,e.1-e.2⟫_ℝ := by
    obtain ⟨hg,hd⟩ := (h e he').resolve_right (not_lt.mpr (hno _ he'))
    rwa [real_inner_self_eq_norm_sq,← dist_eq_norm,hd,one_pow,mul_one]
  exact (Finset.sum_pos hp hne).ne' (he fun p => p)

theorem scalar_equilibrium (E : Finset (ℝ² × ℝ²)) (g : ℝ² × ℝ² → ℝ)
    (he : ∀ w : ℝ² → ℝ², ∑ e ∈ E, g e * ⟪e.1-e.2,w e.1-w e.2⟫_ℝ = 0)
    (X : ℝ² → ℝ) (u : ℝ²) (hx : ∀ p q, X p-X q=⟪p-q,u⟫_ℝ)
    (f : ℝ² → ℝ) :
    ∑ e ∈ E, g e * (X e.1-X e.2)*(f e.1-f e.2)=0 := by
  refine Eq.trans ?_ (he (fun p => f p • u))
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← sub_smul,inner_smul_right,hx]
  ring

theorem support_on_axis (E : Finset (ℝ² × ℝ²)) (g : ℝ² × ℝ² → ℝ)
    (h : ∀ e ∈ E, (0 < g e ∧ dist e.1 e.2=1) ∨ g e < 0)
    (he : ∀ w : ℝ² → ℝ², ∑ e ∈ E, g e * ⟪e.1-e.2,w e.1-w e.2⟫_ℝ = 0)
    (Y : ℝ² → ℝ) (n : ℝ²) (hy : ∀ p q, Y p-Y q=⟪p-q,n⟫_ℝ)
    (hneg : ∀ e ∈ E, g e < 0 → Y e.1=0 ∧ Y e.2=0) :
    ∀ e ∈ E, Y e.1=0 ∧ Y e.2=0 := by
  have hz := scalar_equilibrium E g he Y n hy Y
  have hn (e) (hm : e ∈ E) : 0 ≤ g e*(Y e.1-Y e.2)*(Y e.1-Y e.2) := by
    rcases h e hm with hh | hh
    · rw [mul_assoc]
      exact mul_nonneg hh.1.le (mul_self_nonneg _)
    · rw [(hneg e hm hh).1,(hneg e hm hh).2,sub_zero,mul_zero]
  have hconst (e) (hm : e ∈ E) : Y e.1=Y e.2 := by
    have hh := (Finset.sum_eq_zero_iff_of_nonneg hn).mp hz e hm
    rw [mul_assoc] at hh
    have hg : g e ≠ 0 := (h e hm).elim (fun ha => ha.1.ne') (fun ha => ha.ne)
    exact sub_eq_zero.mp (mul_self_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hg))
  let v (p) := if Y p=0 then (0:ℝ²) else p
  let d (e : ℝ² × ℝ²) := g e * ⟪e.1-e.2,v e.1-v e.2⟫_ℝ
  have hp (e) (hm : e ∈ E) (hh : Y e.1 ≠ 0) : 0 < d e := by
    obtain ⟨hg,hd⟩ := (h e hm).resolve_right (fun hs => hh (hneg e hm hs).1)
    have hne : Y e.2 ≠ 0 := (hconst e hm) ▸ hh
    unfold d v
    rwa [if_neg hh,if_neg hne,real_inner_self_eq_norm_sq,← dist_eq_norm,hd,one_pow,mul_one]
  have hnon (e) (hm : e ∈ E) : 0 ≤ d e := by
    by_cases hh : Y e.1=0
    · have h' := (hconst e hm).symm.trans hh
      simp [d,v,hh,h']
    · exact (hp e hm hh).le
  intro e hm
  have hh := (Finset.sum_eq_zero_iff_of_nonneg hnon).mp (he v) e hm
  have h₀ : Y e.1=0 := Classical.byContradiction (fun hn => (hp e hm hn).ne' hh)
  exact ⟨h₀,(hconst e hm).symm.trans h₀⟩

theorem signed_predecessor {V : Type} (S : Finset V) (E : Finset (V × V)) (g : V × V → ℝ)
    (X : V → ℝ) (a b : V) (hd : X a<X b)
    (hv : ∀ p, p ∈ S ↔ ∃ e ∈ E, e.1=p ∨ e.2=p)
    (h : ∀ e ∈ E, (0 < g e ∧ (X e.1+1=X e.2 ∨ X e.2+1=X e.1)) ∨
      (g e < 0 ∧ (e.1=a ∧ e.2=b ∨ e.1=b ∧ e.2=a)))
    (he : ∀ f : V → ℝ, ∑ e ∈ E, g e*(X e.1-X e.2)*(f e.1-f e.2)=0) :
    ∀ p ∈ S, p ≠ a → ∃ q ∈ S, X q+1=X p := by
  classical
  intro p hp hpa
  by_contra hno
  let f (z) : ℝ := if z=p then 1 else 0
  let d (e : V × V) := g e*(X e.1-X e.2)*(f e.1-f e.2)
  have he₁ (e) (hm : e ∈ E) : e.1 ≠ e.2 := by
    intro ht
    rcases h e hm with ⟨_,h'|h'⟩|⟨_,⟨h₁,h₂⟩|⟨h₁,h₂⟩⟩
    · rw [ht] at h'; linarith
    · rw [ht] at h'; linarith
    · exact hd.ne (congrArg X (h₁.symm.trans (ht.trans h₂)))
    · exact hd.ne' (congrArg X (h₁.symm.trans (ht.trans h₂)))
  have hforce (e) (hm : e ∈ E) (hit : e.1=p ∨ e.2=p) : d e < 0 := by
    rcases hit with h₁|h₂
    · have h₂ : e.2 ≠ p := fun h₂ => he₁ e hm (h₁.trans h₂.symm)
      unfold d f
      rw [if_pos h₁,if_neg h₂,sub_zero,mul_one]
      rcases h e hm with ⟨hg,h'|h'⟩|⟨hg,⟨h',h''⟩|⟨h',h''⟩⟩
      · exact mul_neg_of_pos_of_neg hg (by linarith)
      · exact (hno ⟨e.2,(hv _).mpr ⟨e,hm,.inr rfl⟩,by rwa [← h₁]⟩).elim
      · exact (hpa (h₁.symm.trans h')).elim
      · rw [h',h'']
        exact mul_neg_of_neg_of_pos hg (sub_pos.mpr hd)
    · have h₁ : e.1 ≠ p := fun h₁ => he₁ e hm (h₁.trans h₂.symm)
      unfold d f
      rw [if_neg h₁,if_pos h₂,zero_sub,mul_neg_one,neg_lt_zero]
      rcases h e hm with ⟨hg,h'|h'⟩|⟨hg,⟨h',h''⟩|⟨h',h''⟩⟩
      · exact (hno ⟨e.1,(hv _).mpr ⟨e,hm,.inl rfl⟩,by rwa [← h₂]⟩).elim
      · exact mul_pos hg (by linarith)
      · rw [h',h'']
        exact mul_pos_of_neg_of_neg hg (sub_neg.mpr hd)
      · exact (hpa (h₂.symm.trans h'')).elim
  have hnon (e) (hm : e ∈ E) : d e ≤ 0 := by
    by_cases hh : e.1=p ∨ e.2=p
    · exact (hforce e hm hh).le
    · push Not at hh
      simp [d,f,hh.1,hh.2]
  obtain ⟨e,hm,hp'⟩ := (hv _).mp hp
  have hh := (Finset.sum_eq_zero_iff_of_nonpos hnon).mp (he f) e hm
  exact (hforce e hm hp').ne hh

theorem rotation_locks (E : Finset (ℝ² × ℝ²)) (S : Finset ℝ²)
    (hv : ∀ p, p ∈ S ↔ ∃ e ∈ E, e.1=p ∨ e.2=p)
    (v : ℝ² → ℝ²) (t : ℝ) (u : ℝ²)
    (h : ∀ e ∈ E, v e.1 = u + t • (WithLp.toLp 2 ![-e.1 1,e.1 0] : ℝ²) ∧
                    v e.2 = u + t • (WithLp.toLp 2 ![-e.2 1,e.2 0] : ℝ²)) :
    ∀ p ∈ S, ∀ q ∈ S, p ≠ q → v p=v q → ∀ r ∈ S, v r=v p := by
  obtain ⟨J,hJ,hsub,ho,_,_⟩ := quarter_turn
  have hh (p) (hp : p ∈ S) : v p=u+t • J p := by
    obtain ⟨e,he,hp'⟩ := (hv _).mp hp
    rw [hJ]
    rcases hp' with rfl|rfl
    · exact (h _ he).1
    · exact (h _ he).2
  intro p hp q hq hne he r hr
  rw [hh _ hp,hh _ hq,add_right_inj] at he
  have hz : t • J (p-q)=0 := by rw [← hsub,smul_sub,he,sub_self]
  have hn : J (p-q) ≠ 0 := by
    intro ht
    have hu := ho (p-q) (p-q)
    rw [ht,inner_zero_left,real_inner_self_eq_norm_sq] at hu
    exact (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))).ne hu
  have ht := (smul_eq_zero.mp hz).resolve_right hn
  rw [hh _ hr,hh _ hp,ht,zero_smul,zero_smul]

set_option maxHeartbeats 1300000 in
theorem two_diameters (A S : Finset ℝ²)
    (hs : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → 1 ≤ dist i j)
    (htri : ¬ ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A,
      dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)
    (hD : 1 < diam (A : Set ℝ²)) (hsub : S ⊆ A)
    (E : Finset (ℝ² × ℝ²)) (g : ℝ² × ℝ² → ℝ) (hne : E.Nonempty)
    (hv : ∀ p, p ∈ S ↔ ∃ e ∈ E, e.1=p ∨ e.2=p)
    (h : ∀ e ∈ E, (0 < g e ∧ dist e.1 e.2=1) ∨ (g e < 0 ∧ dist e.1 e.2=diam (A : Set ℝ²)))
    (he : ∀ w : ℝ² → ℝ², ∑ e ∈ E, g e * ⟪e.1-e.2,w e.1-w e.2⟫_ℝ = 0)
    (hlock : ∀ v : ℝ² → ℝ²,
      (∀ p ∈ A, ∀ q ∈ A, dist p q=1 → 0 ≤ ⟪p-q,v p-v q⟫_ℝ) →
      (∀ p ∈ A, ∀ q ∈ A, dist p q=diam (A : Set ℝ²) → ⟪p-q,v p-v q⟫_ℝ ≤ 0) →
      ∀ p ∈ S, ∀ q ∈ S, p ≠ q → v p=v q → ∀ r ∈ S, v r=v p) :
    ∃ e ∈ E, ∃ f ∈ E, e ≠ f ∧ g e < 0 ∧ g f < 0 := by
  let D := diam (A : Set ℝ²)
  have h' (e) (hm : e ∈ E) := (h e hm).imp_right And.left
  obtain ⟨z,hz,hz'⟩ := equilibrium_diameter E g hne h' he
  let a := z.1
  let b := z.2
  have ha : a ∈ S := (hv _).mpr ⟨z,hz,.inl rfl⟩
  have hb : b ∈ S := (hv _).mpr ⟨z,hz,.inr rfl⟩
  have hab : dist a b=D := ((h z hz).resolve_left (fun ht => ht.1.not_ge hz'.le)).2
  by_contra hno
  have hun (e) (hm : e ∈ E) (hg : g e < 0) : e=z := by
    by_contra hn
    exact hno ⟨e,hm,z,hz,hn,hg,hz'⟩
  have hp : 0 < D := lt_trans zero_lt_one hD
  obtain ⟨X,Y,u,n,hxa,hxb,hya,hyb,hn,hx,hY,hd⟩ := axis_coordinates a b D hab hp
  have haxis := support_on_axis E g h' he Y n hY (by
    intro e hm hg; rw [hun _ hm hg]; exact ⟨hya,hyb⟩)
  have hy (p) (hp : p ∈ S) : Y p=0 := by
    obtain ⟨e,hm,hq⟩ := (hv _).mp hp
    rcases hq with rfl|rfl
    · exact (haxis e hm).1
    · exact (haxis e hm).2
  have hu (e) (hm : e ∈ E) (hh : dist e.1 e.2=1) :
      X e.1+1=X e.2 ∨ X e.2+1=X e.1 := by
    have heq := hd e.1 e.2
    rw [hh,(haxis _ hm).1,(haxis _ hm).2] at heq
    have hh' : (X e.1+1-X e.2)*(X e.2+1-X e.1)=0 := by linarith
    rcases mul_eq_zero.mp hh' with h|h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (sub_eq_zero.mp h)
  have hl : X a < X b := by rw [hxa,hxb]; exact hp
  have hl' : -X b < -X a := neg_lt_neg hl
  have hprev : ∀ p ∈ S, p ≠ a → ∃ q ∈ S, X q+1=X p := by
    refine signed_predecessor S E g X a b hl hv ?_ (scalar_equilibrium E g he X u hx)
    intro e hm
    rcases h' e hm with hh | hh
    · exact Or.inl ⟨hh.1,hu _ hm hh.2⟩
    · exact Or.inr ⟨hh,Or.inl (by rw [hun e hm hh]; exact ⟨rfl,rfl⟩)⟩
  have hx' (p q) : -X p - -X q = ⟪p-q,-u⟫_ℝ := by rw [inner_neg_right,← hx]; ring
  have hnext (p) (hp' : p ∈ S) (hhh : p ≠ b) : ∃ q ∈ S, X p+1=X q := by
    have hback : ∀ p ∈ S, p ≠ b → ∃ q ∈ S, -X q+1= -X p := by
      refine signed_predecessor S E g (fun z => -X z) b a hl' hv ?_
        (scalar_equilibrium E g he (fun z => -X z) (-u) hx')
      intro e hm
      rcases h' e hm with hh|hh
      · refine Or.inl ⟨hh.1,?_⟩
        rcases hu _ hm hh.2 with he|he
        · exact Or.inr (by linarith)
        · exact Or.inl (by linarith)
      · exact Or.inr ⟨hh,Or.inr (by rw [hun e hm hh]; exact ⟨rfl,rfl⟩)⟩
    obtain ⟨q,hq,hq'⟩ := hback p hp' hhh
    exact ⟨q,hq,by linarith⟩
  exact unlocked_chain A S a b D hs htri hsub ha hb hD
    (fun p hp q hq => dist_le_diam_of_mem A.finite_toSet.isBounded hp hq)
    X Y u n hn hx hy hY hd hxa hxb hprev hnext hlock

theorem radial_contact (E : Finset (ℝ² × ℝ²)) (g : ℝ² × ℝ² → ℝ)
    (a : ℝ²)
    (h : ∀ e ∈ E, 0 < g e ∨ g e < 0)
    (he : ∀ w : ℝ² → ℝ², ∑ e ∈ E, g e * ⟪e.1-e.2,w e.1-w e.2⟫_ℝ = 0)
    (hp : ∀ w : ℝ² → ℝ², 0 ≤ ∑ e ∈ E, g e * ‖w e.1-w e.2‖^2)
    (hstar : ∀ e ∈ E, g e < 0 → e.1=a ∨ e.2=a) :
    ∀ e ∈ E, dist e.1 e.2^2 = (dist e.1 a-dist e.2 a)^2 := by
  let f (z : ℝ²) : ℝ² := WithLp.toLp 2 ![dist z a,0]
  have hnorm (p q) : ‖f p-f q‖^2 = (dist p a-dist q a)^2 := by
    rw [← dist_eq_norm,plane_sq]
    change (dist p a-dist q a)^2+((0:ℝ)-0)^2=_
    ring
  have hh : (∑ e ∈ E, g e*dist e.1 e.2^2)=0 := by
    simpa only [id_eq,real_inner_self_eq_norm_sq,dist_eq_norm] using he id
  have hpos := hp f
  simp only [hnorm] at hpos
  let loss (e : ℝ² × ℝ²) := g e*dist e.1 e.2^2 - g e*(dist e.1 a-dist e.2 a)^2
  have hu (e) (hm : e ∈ E) : 0 ≤ loss e := by
    rcases h e hm with hg|hg
    · have hle := abs_dist_sub_le e.1 e.2 a
      unfold loss
      rw [← mul_sub]
      exact mul_nonneg hg.le (sub_nonneg.mpr (by
        nlinarith [sq_abs (dist e.1 a-dist e.2 a),abs_nonneg (dist e.1 a-dist e.2 a)]))
    · rcases hstar e hm hg with ht|ht
      · simp [loss,ht,dist_comm]
      · simp [loss,ht]
  have hz : (∑ e ∈ E, loss e)=0 := by
    apply le_antisymm _ (Finset.sum_nonneg hu)
    dsimp only [loss]
    rw [Finset.sum_sub_distrib,hh]
    linarith
  intro e hm
  have hg := (h e hm).elim (fun ha => ha.ne') (fun ha => ha.ne)
  exact mul_left_cancel₀ hg (sub_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg hu).mp hz e hm))

theorem radial_axis (a p q : ℝ²) (X Y : ℝ² → ℝ)
    (hx : X a=0) (hy : Y a=0)
    (hd : ∀ p q, dist p q^2=(X p-X q)^2+(Y p-Y q)^2)
    (he : dist p q^2=(dist p a-dist q a)^2)
    (hp : Y p=0) (hne : p ≠ a) : Y q=0 := by
  have h₁ := hd p a
  have h₂ := hd q a
  have h₃ := hd p q
  rw [hx,hy,hp] at h₁
  rw [hx,hy] at h₂
  rw [hp,he] at h₃
  have hmul : X p * X q = dist p a * dist q a := by linarith only [h₁,h₂,h₃]
  have hs : (X p)^2 * (X q)^2 = dist p a^2*dist q a^2 := by
    rw [← mul_pow,hmul,mul_pow]
  have hq : dist p a^2*(Y q)^2 = 0 := by
    rw [show (X p)^2=dist p a^2 by linarith only [h₁]] at hs
    rw [h₂] at hs
    linarith only [hs]
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hq).resolve_left (sq_pos_of_pos (dist_pos.mpr hne)).ne')

theorem ray_equilibrium (E : Finset (ℝ² × ℝ²)) (g : ℝ² × ℝ² → ℝ)
    (a : ℝ²) (X Y : ℝ² → ℝ) (hx : X a=0) (hy : Y a=0)
    (hd : ∀ p q, dist p q^2=(X p-X q)^2+(Y p-Y q)^2)
    (he : ∀ w : ℝ² → ℝ², ∑ e ∈ E, g e * ⟪e.1-e.2,w e.1-w e.2⟫_ℝ = 0)
    (hr : ∀ e ∈ E, dist e.1 e.2^2 = (dist e.1 a-dist e.2 a)^2)
    (w : ℝ² → ℝ²) :
    ∑ e ∈ E.filter (fun e => Y e.1=0 ∧ Y e.2=0),
      g e * ⟪e.1-e.2,w e.1-w e.2⟫_ℝ = 0 := by
  let u (p) := if Y p=0 then w p-w a else 0
  rw [Finset.sum_filter]
  refine Eq.trans ?_ (he u)
  apply Finset.sum_congr rfl
  intro e hm
  split
  next h =>
    simp [u,h.1,h.2,sub_sub_sub_cancel_right]
  next h =>
    have hp : u e.1=0 := by
      by_cases hh : Y e.1=0
      · have ha : e.1=a := by
          by_contra ht
          exact h ⟨hh,radial_axis a e.1 e.2 X Y hx hy hd (hr _ hm) hh ht⟩
        simp [u,ha]
      · simp [u,hh]
    have hq : u e.2=0 := by
      by_cases hh : Y e.2=0
      · have ha : e.2=a := by
          by_contra ht
          have hg : dist e.2 e.1^2=(dist e.2 a-dist e.1 a)^2 := by
            rw [dist_comm,hr _ hm]; ring
          exact h ⟨radial_axis a e.2 e.1 X Y hx hy hd hg hh ht,hh⟩
        simp [u,ha]
      · simp [u,hh]
    rw [hp,hq,sub_zero,inner_zero_right,mul_zero]

set_option maxHeartbeats 1300000 in
theorem not_a_star (A S : Finset ℝ²)
    (hs : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → 1 ≤ dist i j)
    (htri : ¬ ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A,
      dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)
    (hD : 1 < diam (A : Set ℝ²)) (hsub : S ⊆ A)
    (E : Finset (ℝ² × ℝ²)) (g : ℝ² × ℝ² → ℝ) (hne : E.Nonempty)
    (hv : ∀ p, p ∈ S ↔ ∃ e ∈ E, e.1=p ∨ e.2=p)
    (hnor : ∀ e ∈ E, (e.2,e.1) ∉ E)
    (h : ∀ e ∈ E, (0 < g e ∧ dist e.1 e.2=1) ∨ (g e < 0 ∧ dist e.1 e.2=diam (A : Set ℝ²)))
    (he : ∀ w : ℝ² → ℝ², ∑ e ∈ E, g e * ⟪e.1-e.2,w e.1-w e.2⟫_ℝ = 0)
    (hp : ∀ w : ℝ² → ℝ², 0 ≤ ∑ e ∈ E, g e * ‖w e.1-w e.2‖^2)
    (hlock : ∀ v : ℝ² → ℝ²,
      (∀ p ∈ A, ∀ q ∈ A, dist p q=1 → 0 ≤ ⟪p-q,v p-v q⟫_ℝ) →
      (∀ p ∈ A, ∀ q ∈ A, dist p q=diam (A : Set ℝ²) → ⟪p-q,v p-v q⟫_ℝ ≤ 0) →
      ∀ p ∈ S, ∀ q ∈ S, p ≠ q → v p=v q → ∀ r ∈ S, v r=v p) :
    ∀ a : ℝ², ∃ e ∈ E, g e < 0 ∧ e.1 ≠ a ∧ e.2 ≠ a := by
  classical
  intro a
  by_contra hn
  have hstar (e) (hm : e ∈ E) (hg : g e < 0) : e.1=a ∨ e.2=a := by
    by_contra! hne
    exact hn ⟨e,hm,hg,hne⟩
  have hr := radial_contact E g a (fun e hm => (h e hm).imp And.left And.left) he hp hstar
  let D := diam (A : Set ℝ²)
  have heA (e) (hm : e ∈ E) : e.1 ∈ A ∧ e.2 ∈ A :=
    ⟨hsub ((hv _).mpr ⟨e,hm,.inl rfl⟩),hsub ((hv _).mpr ⟨e,hm,.inr rfl⟩)⟩
  have hneg (e) (hm : e ∈ E) (hg : g e < 0) : dist e.1 e.2=D :=
    ((h e hm).resolve_left (fun h => h.1.not_ge hg.le)).2
  obtain ⟨z,hz,hz'⟩ :=
    equilibrium_diameter E g hne (fun e hm => (h e hm).imp_right And.left) he
  obtain ⟨b,hb,hab,heab⟩ : ∃ b ∈ A, dist a b=D ∧
      (z.1=a ∧ z.2=b ∨ z.1=b ∧ z.2=a) := by
    have hh := hneg z hz hz'
    rcases hstar z hz hz' with h|h
    · exact ⟨z.2,(heA z hz).2,by rwa [← h],.inl ⟨h,rfl⟩⟩
    · exact ⟨z.1,(heA z hz).1,by rwa [← h,dist_comm],.inr ⟨rfl,h⟩⟩
  obtain ⟨X,Y,_,n,hxa,hxb,hya,hyb,_,_,hy,hd⟩ :=
    axis_coordinates a b D hab (lt_trans zero_lt_one hD)
  let F := E.filter (fun e => Y e.1=0 ∧ Y e.2=0)
  let T := S.filter fun p => ∃ e ∈ F, e.1=p ∨ e.2=p
  have hfE : F ⊆ E := Finset.filter_subset _ _
  have htS : T ⊆ S := Finset.filter_subset _ _
  have ht (p) : p ∈ T ↔ ∃ e ∈ F, e.1=p ∨ e.2=p := by
    refine ⟨fun h => (Finset.mem_filter.mp h).2,?_⟩
    rintro ⟨e,hm,hh⟩
    exact Finset.mem_filter.mpr ⟨(hv _).mpr ⟨e,hfE hm,hh⟩,e,hm,hh⟩
  have hh : F.Nonempty := by
    refine ⟨z,Finset.mem_filter.mpr ⟨hz,?_⟩⟩
    rcases heab with h|h <;> rw [h.1,h.2] <;> exact ⟨by assumption,by assumption⟩
  have hfe := ray_equilibrium E g a X Y hxa hya hd he hr
  have hft (v) (hu : ∀ p ∈ A, ∀ q ∈ A, dist p q=1 → 0 ≤ ⟪p-q,v p-v q⟫_ℝ)
      (hd : ∀ p ∈ A, ∀ q ∈ A, dist p q=diam (A : Set ℝ²) → ⟪p-q,v p-v q⟫_ℝ ≤ 0)
      (p) (hp : p ∈ T) (q) (hq : q ∈ T) (hne : p ≠ q) (hv : v p=v q) (r) (hr : r ∈ T) :=
    hlock v hu hd p (htS hp) q (htS hq) hne hv r (htS hr)
  obtain ⟨e,he',f,hf',hef,hge,hgf⟩ := two_diameters A T hs htri hD (htS.trans hsub)
    F g hh ht (fun i hi => h i (hfE hi)) hfe hft
  have hsingle (p : ℝ²) (hp : p ∈ A) (hy : Y p=0) (hh : dist a p=D) : p=b := by
    have h₁ := hd a p
    have h₂ := hd p b
    rw [hxa,hya,hy,hh] at h₁
    rw [hxb,hy,hyb] at h₂
    have hle : dist p b ≤ D := dist_le_diam_of_mem A.finite_toSet.isBounded hp hb
    have hu : X p=D := by
      have ht : (X p-D)*(X p+D)=0 := by linarith
      rcases mul_eq_zero.mp ht with h|h
      · exact sub_eq_zero.mp h
      · have : 0 < D := lt_trans zero_lt_one hD
        nlinarith [dist_nonneg (x:=p) (y:=b)]
    rw [hu] at h₂
    exact dist_eq_zero.mp (by nlinarith)
  have hpair (e) (hm : e ∈ F) (hg : g e < 0) : e=(a,b) ∨ e=(b,a) := by
    obtain ⟨hm',h₁,h₂⟩ := Finset.mem_filter.mp hm
    have ht := hneg e hm' hg
    rcases hstar e hm' hg with h|h
    · rw [h] at ht
      exact .inl (Prod.ext h (hsingle e.2 (heA e hm').2 h₂ ht))
    · rw [h,dist_comm] at ht
      exact .inr (Prod.ext (hsingle e.1 (heA e hm').1 h₁ ht) h)
  rcases hpair e he' hge with rfl|rfl <;> rcases hpair f hf' hgf with rfl|rfl
  · exact hef rfl
  · exact hnor _ (hfE he') (hfE hf')
  · exact hnor _ (hfE he') (hfE hf')
  · exact hef rfl

theorem row_capacity (W : Finset ℝ²) (T : Finset (ℝ² × ℝ²))
    (h : ∀ v : ℝ² → ℝ², (∀ p, p ∉ W → v p=0) →
      (∀ e ∈ T, ⟪e.1-e.2,v e.1-v e.2⟫_ℝ = 0) → ∀ p ∈ W, v p=0) :
    2*W.card ≤ T.card := by
  classical
  let extendV (v : W → ℝ²) (p : ℝ²) := if hp : p ∈ W then v ⟨p,hp⟩ else 0
  have hadd (v w : W → ℝ²) (p) :
      extendV (v+w) p=extendV v p+extendV w p := by
    by_cases h : p ∈ W <;> simp [extendV,h]
  have hsm (a : ℝ) (v : W → ℝ²) (p) :
      extendV (a • v) p=a • extendV v p := by
    by_cases h : p ∈ W <;> simp [extendV,h]
  let F : (W → ℝ²) →ₗ[ℝ] (T → ℝ) :=
    { toFun := fun v e => ⟪e.val.1-e.val.2,extendV v e.val.1-extendV v e.val.2⟫_ℝ
      map_add' := by
        intro v w
        ext e
        simp only [hadd,Pi.add_apply,add_sub_add_comm,inner_add_right]
      map_smul' := by
        intro a v
        ext e
        simp only [hsm,Pi.smul_apply,RingHom.id_apply,← smul_sub,inner_smul_right,smul_eq_mul] }
  have hinj : Function.Injective F := by
    apply (injective_iff_map_eq_zero F).mpr
    intro v hv
    have hz (p) (hp : p ∉ W) : extendV v p=0 := dif_neg hp
    have hbar (e) (he : e ∈ T) : ⟪e.1-e.2,extendV v e.1-extendV v e.2⟫_ℝ = 0 :=
      congrFun hv (⟨e,he⟩ : T)
    funext p
    have hh := h (extendV v) hz hbar p.val p.property
    simpa [extendV,p.property] using hh
  have hh := LinearMap.finrank_le_finrank_of_injective hinj
  simpa only [Module.finrank_pi,Module.finrank_pi_fintype,finrank_euclideanSpace_fin,
    Fintype.card_coe, Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_comm] using hh

-- Counting each geometric pair once. The endpoint order is chosen
-- independently of the orientation of the equilibrium.
theorem symmetric_capacity (W : Finset ℝ²) (B : Finset (ℝ² × ℝ²))
    (hr : ∀ z ∈ B, z.swap ∈ B) (hd : ∀ z ∈ B, z.1 ≠ z.2)
    (e : ℝ² × ℝ²) (he : e ∈ B)
    (h : ∀ v : ℝ² → ℝ², (∀ p, p ∉ W → v p=0) →
      (∀ z ∈ B, z ≠ e → z ≠ e.swap → ⟪z.1-z.2,v z.1-v z.2⟫_ℝ = 0) →
      ∀ p ∈ W, v p=0) :
    4*W.card+2 ≤ B.card := by
  classical
  let A := B.image Prod.fst ∪ B.image Prod.snd
  obtain ⟨X,_,_,_,_,_,_,hx,_,_⟩ := general_coordinates A
  have hne (z) (hz : z ∈ B) : X z.1 ≠ X z.2 := fun hh =>
    hd _ hz (hx _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hz))
      _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz)) hh)
  let T := B.filter fun z => X z.1 < X z.2
  have hor (z) (hz : z ∈ B) : z ∈ T ∨ z.swap ∈ T := by
    rcases lt_or_gt_of_ne (hne _ hz) with h|h
    · exact .inl (Finset.mem_filter.mpr ⟨hz,h⟩)
    · exact .inr (Finset.mem_filter.mpr ⟨hr _ hz,h⟩)
  have hc : 2*T.card ≤ B.card := by
    have hsub : T ∪ T.image Prod.swap ⊆ B := by
      intro z hz
      rcases Finset.mem_union.mp hz with h|h
      · exact (Finset.mem_filter.mp h).1
      · obtain ⟨z,hzT,rfl⟩ := Finset.mem_image.mp h
        exact hr z (Finset.mem_filter.mp hzT).1
    have hdis : Disjoint T (T.image Prod.swap) := by
      rw [Finset.disjoint_left]
      intro z hz h
      obtain ⟨z,hz',rfl⟩ := Finset.mem_image.mp h
      exact (Finset.mem_filter.mp hz').2.not_ge (Finset.mem_filter.mp hz).2.le
    have hh := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdis,
      Finset.card_image_of_injective _ Prod.swap_injective] at hh
    omega
  obtain ⟨f,hf,heq⟩ : ∃ f ∈ T, f=e ∨ f=e.swap :=
    (hor _ he).elim (fun h => ⟨e,h,.inl rfl⟩) (fun h => ⟨e.swap,h,.inr rfl⟩)
  have hc' : 2*W.card ≤ (T.erase f).card := by
    apply row_capacity
    intro v hz ht
    apply h v hz
    intro z hzb he₁ he₂
    rcases hor _ hzb with hm|hm
    · have hzf : z ≠ f := by rcases heq with rfl|rfl <;> assumption
      exact ht z (Finset.mem_erase.mpr ⟨hzf,hm⟩)
    · have hzf : z.swap ≠ f := by
        intro h
        rcases heq with h₁|h₁
        · exact he₂ (by rw [← h₁,← h,Prod.swap_swap])
        · exact he₁ (Prod.swap_injective (h.trans h₁))
      have hh := ht z.swap (Finset.mem_erase.mpr ⟨hzf,hm⟩)
      change ⟪z.2-z.1,v z.2-v z.1⟫_ℝ = 0 at hh
      rw [← neg_sub z.1 z.2,← neg_sub (v z.1) (v z.2),inner_neg_left,inner_neg_right,neg_neg] at hh
      exact hh
  have ht := Finset.card_erase_add_one hf
  omega
-- A bounded direction for every realizable active pattern. For the other
-- patterns use a nonzero nonnegative dependence supported on that pattern.
theorem pattern_bound {V I : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Fintype I] (R : V →ₗ[ℝ] (I → ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : Finset I,
      (∃ h : V, ‖h‖ ≤ C ∧ ∀ i ∈ S, 1 ≤ R h i) ∨
      ∃ μ : I → ℝ, (∀ i, 0 ≤ μ i) ∧ 0 < ∑ i, μ i ∧ (∀ i, i ∉ S → μ i=0) ∧
        ∀ x, ∑ i, μ i*R x i = 0 := by
  classical
  have hc (S : Finset I) : ∃ v, (∀ i ∈ S, 1 ≤ R v i) ∨ ¬∃ x, ∀ i ∈ S, 1 ≤ R x i := by
    by_cases h : ∃ x, ∀ i ∈ S, 1 ≤ R x i
    · obtain ⟨x,hx⟩ := h
      exact ⟨x,Or.inl hx⟩
    · exact ⟨0,Or.inr h⟩
  choose v hv using hc
  let C := 1+∑ S : Finset I, ‖v S‖
  refine ⟨C,by unfold C; positivity,?_⟩
  intro S
  by_cases h : ∃ x, ∀ i ∈ S, 1 ≤ R x i
  · have hb := Finset.single_le_sum (f:=fun T => ‖v T‖)
      (fun i _ => norm_nonneg _) (Finset.mem_univ S)
    exact Or.inl ⟨v S,by dsimp only [C]; linarith,(hv S).resolve_right (fun nh => nh h)⟩
  right
  let F : V →ₗ[ℝ] (S → ℝ) :=
    { toFun := fun x i => R x i.val
      map_add' := by intro x y; ext i; simp
      map_smul' := by intro c x; ext i; simp }
  have hn : ¬∃ x, ∀ i, 0 < F x i + (-1:S → ℝ) i := by
    rintro ⟨x,hx⟩
    apply h
    refine ⟨x,fun i hi => ?_⟩
    have hh : 0 < R x i + (-1:ℝ) := hx ⟨i,hi⟩
    linarith
  obtain ⟨μ,hm,hp,he,_⟩ := strict_alternative F (-1) hn
  let w (i) := if hi : i ∈ S then μ ⟨i,hi⟩ else 0
  have hw (f : I → ℝ) : ∑ i, w i*f i = ∑ i : S, μ i*f i.val := by
    rw [← Finset.sum_subset (Finset.subset_univ S) (f:=fun i => w i*f i)
      (by intro i _ hi; simp [w,hi])]
    rw [← Finset.sum_attach S (fun i => w i*f i)]
    exact Finset.sum_congr rfl fun i _ => by simp [w,i.property]
  refine ⟨w,?_,?_,?_,?_⟩
  · intro i
    unfold w
    split
    · exact hm _
    · exact le_rfl
  · have hh := hw (fun _ => 1)
    simp only [mul_one] at hh
    rwa [hh]
  · intro i hi
    simp [w,hi]
  · intro x
    rw [hw]
    exact he x

-- Removing a dependence preserves the dual action on the linear part.
-- Select the largest admissible multiple so that the residual loses an index.
theorem finite_cone_step {I : Type} [Fintype I] (μ w : I → ℝ)
    (hm : ∀ i, 0 ≤ μ i) (hw : ∀ i, 0 ≤ w i) (hp : 0 < ∑ i, w i)
    (hs : ∀ i, μ i=0 → w i=0) :
    ∃ t : ℝ, 0 < t ∧ (∀ i, 0 ≤ μ i-t*w i) ∧
    ((Finset.univ.filter fun i => 0 < μ i-t*w i).card <
      (Finset.univ.filter fun i => 0 < μ i).card) := by
  classical
  let S := Finset.univ.filter (fun i => 0 < w i)
  have he : S.Nonempty := by
    by_contra h
    exact hp.not_ge (Finset.sum_nonpos (fun i hi => le_of_not_gt fun h' =>
      h ⟨i,Finset.mem_filter.mpr ⟨hi,h'⟩⟩))
  obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image S (fun j => μ j/w j) he
  have hwi := (Finset.mem_filter.mp hi).2
  have hmi : 0 < μ i := lt_of_le_of_ne (hm _) (fun h => hwi.ne' (hs _ h.symm))
  let t := μ i/w i
  have ht : 0 < t := div_pos hmi hwi
  refine ⟨t,ht,?_,?_⟩
  · intro j
    rcases (hw j).eq_or_lt with h|h
    · simpa [← h] using hm j
    exact sub_nonneg.mpr ((le_div_iff₀ h).mp
      (hmin _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j,h⟩)))
  · apply Finset.card_lt_card
    refine ⟨?_,?_⟩
    · intro j hj
      have hh := (Finset.mem_filter.mp hj).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by linarith [mul_nonneg ht.le (hw j)]⟩
    · intro h
      have hh := (Finset.mem_filter.mp (h (Finset.mem_filter.mpr
        ⟨Finset.mem_univ i,hmi⟩))).2
      rw [show t*w i=μ i from div_mul_cancel₀ _ hwi.ne',sub_self] at hh
      exact lt_irrefl _ hh

theorem dual_estimate {V I : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Fintype I] (R : V →ₗ[ℝ] (I → ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ b : I → ℝ, ∀ ε : ℝ, 0 ≤ ε → (∀ i, -ε ≤ b i) →
      (∀ μ : I → ℝ, (∀ i, 0 ≤ μ i) → (∀ x, ∑ i, μ i*R x i=0) → 0 ≤ ∑ i, μ i*b i) →
      ∀ μ : I → ℝ, (∀ i, 0 ≤ μ i) →
      ∃ h : V, ‖h‖ ≤ C*ε ∧ 0 ≤ ∑ i, μ i*(R h i + b i) := by
  classical
  obtain ⟨C,hC,hpat⟩ := pattern_bound R
  refine ⟨C,hC,?_⟩
  intro b ε he hb hpos μ hm
  let S (w : I → ℝ) := Finset.univ.filter fun i => 0 < w i
  suffices hh : ∀ n : ℕ, ∀ w : I → ℝ, (∀ i, 0 ≤ w i) → (S w).card = n →
      ∃ h : V, ‖h‖ ≤ C*ε ∧ 0 ≤ ∑ i, w i*(R h i+b i) from hh _ _ hm rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
  intro w hw hn
  rcases hpat (S w) with ⟨v,hv,hr⟩|⟨ν,hν,hp,hs,hnull⟩
  · refine ⟨ε • v,?_,?_⟩
    · rw [norm_smul,Real.norm_of_nonneg he,mul_comm]
      exact mul_le_mul_of_nonneg_right hv he
    · apply Finset.sum_nonneg
      intro i hi
      rcases (hw i).eq_or_lt with hz|hh
      · simp [← hz]
      apply mul_nonneg hh.le
      rw [map_smul,Pi.smul_apply,smul_eq_mul]
      have := mul_le_mul_of_nonneg_left (hr _ (Finset.mem_filter.mpr ⟨hi,hh⟩)) he
      linarith [hb i]
  · have hl (i) (hi : w i=0) : ν i=0 := hs _ (by simp [S,hi])
    obtain ⟨t,ht,hv,hlt⟩ := finite_cone_step w ν hw hν hp hl
    obtain ⟨u,hu,hu'⟩ := ih _ (lt_of_lt_of_eq hlt hn) _ hv rfl
    refine ⟨u,hu,?_⟩
    have hh : 0 ≤ ∑ i, ν i*(R u i+b i) := by
      simp only [mul_add,Finset.sum_add_distrib,hnull,zero_add]
      exact hpos ν hν hnull
    have hbound := mul_nonneg ht.le hh
    rw [Finset.mul_sum] at hbound
    simp only [sub_mul,Finset.sum_sub_distrib] at hu'
    simp only [← mul_assoc] at hbound
    exact hbound.trans (sub_nonneg.mp hu')

-- Approximate Hoffman bound, in the form needed for the nonlinear
-- projection. The constant depends only on the linear constraints.
theorem bounded_correction {V I : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Fintype I] (R : V →ₗ[ℝ] (I → ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ b : I → ℝ, ∀ ε : ℝ, 0 < ε → (∀ i, -ε ≤ b i) →
      (∀ μ : I → ℝ, (∀ i, 0 ≤ μ i) → (∀ x, ∑ i, μ i*R x i=0) → 0 ≤ ∑ i, μ i*b i) →
      ∃ h : V, ‖h‖ ≤ C*ε ∧ ∀ i, -ε/4 < R h i + b i := by
  classical
  obtain ⟨C,hC,hdual⟩ := dual_estimate R
  refine ⟨C,hC,?_⟩
  intro b ε he hb hpos
  let S := {y : I → ℝ | ∃ x, ‖x‖ ≤ C*ε ∧ ∀ i, y i < R x i + b i + ε/4}
  have ho : IsOpen S := by
    have hu : S = ⋃ x : V, ⋃ _ : ‖x‖ ≤ C*ε, ⋂ i : I,
        {y : I → ℝ | y i < R x i + b i + ε/4} := by
      ext y
      simp only [S, Set.mem_ofPred, Set.mem_iUnion, Set.mem_iInter,exists_prop]
    rw [hu]
    exact isOpen_iUnion fun x => isOpen_iUnion fun _ => isOpen_iInter_of_finite fun i =>
      isOpen_lt (continuous_apply i) continuous_const
  have hc : Convex ℝ S := by
    rintro y ⟨x,hx,hx'⟩ z ⟨w,hw,hw'⟩ a d ha hd had
    refine ⟨a • x + d • w,?_,?_⟩
    · refine (norm_add_le _ _).trans ?_
      rw [norm_smul,norm_smul,Real.norm_of_nonneg ha,Real.norm_of_nonneg hd]
      nlinarith only [mul_le_mul_of_nonneg_left hx ha,mul_le_mul_of_nonneg_left hw hd,
        congrArg (fun t => t*(C*ε)) had]
    · intro i
      simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      rcases ha.eq_or_lt with hh|ha'
      · rw [← hh,show d=1 by linarith]
        linarith only [hw' i]
      · linarith only [mul_lt_mul_of_pos_left (hx' i) ha',mul_le_mul_of_nonneg_left (hw' i).le hd,
          congrArg (fun t => t*(b i+ε/4)) had]
  suffices hh : (0 : I → ℝ) ∈ S by
    obtain ⟨x,hx,hx'⟩ := hh
    exact ⟨x,hx,fun i => by have h : (0:ℝ)<R x i+b i+ε/4 := hx' i; linarith⟩
  by_contra hn
  obtain ⟨f,hf⟩ := geometric_hahn_banach_open_point hc ho hn
  have hlt (x : V) (hx : ‖x‖ ≤ C*ε) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) :
      f (R x) + f b < f w := by
    have hm : R x + b - w ∈ S := by
      refine ⟨x,hx,fun i => ?_⟩
      simp only [Pi.sub_apply,Pi.add_apply]
      linarith [hw i]
    have hz := hf _ hm
    rw [map_sub,map_add,map_zero] at hz
    linarith
  let e : I → I → ℝ := fun i j => if i=j then 1 else 0
  let μ : I → ℝ := fun i => f (e i)
  have heq (x : I → ℝ) : ∑ i, μ i * x i = f x := by
    have hx : (∑ i, x i • e i) = x := by
      ext j
      simp [Finset.sum_apply,e]
    calc
      _ = ∑ i, f (x i • e i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [map_smul,smul_eq_mul,mul_comm]
      _ = _ := by rw [← map_sum,hx]
  have hp (i : I) : 0 ≤ μ i := by
    have hz : -μ i ≤ 0 := by
      apply forever_linear (b:= -(f b))
      intro t ht
      have hh := hlt 0 (by rw [norm_zero]; positivity) (t • e i) (by
        intro j
        simp only [Pi.smul_apply,smul_eq_mul,e]
        split <;> simp [ht])
      rw [map_zero,map_zero,map_smul,smul_eq_mul] at hh
      unfold μ
      linarith
    linarith
  obtain ⟨x,hx,hv⟩ := hdual b ε he.le hb hpos μ hp
  have hh := hlt x hx 0 (fun _ => le_rfl)
  rw [map_zero] at hh
  have hh' : 0 ≤ f (R x + b) := (heq (R x+b)) ▸ hv
  rw [map_add] at hh'
  exact hh.not_ge hh'

-- The budget set records distance spent plus the cost of eliminating
-- the remaining violation. Compactness replaces a countable iteration.
set_option maxHeartbeats 850000 in
theorem local_projection {V I : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [ProperSpace V] [Fintype I] (R : V →ₗ[ℝ] (I → ℝ)) (F : V → I → ℝ)
    (hc : ∀ i, Continuous fun x => F x i)
    (ht : ∀ y h i, F y i+R h i-8*(‖y‖+‖h‖)*‖h‖ ≤ F (y+h) i)
    (hpos : ∀ μ : I → ℝ, (∀ i, 0 ≤ μ i) → (∀ x, ∑ i, μ i*R x i=0) →
      ∀ y, 0 ≤ ∑ i, μ i*F y i) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : V, ∀ ε : ℝ, 0 ≤ ε →
      32*C*(‖x‖+2*C*ε) ≤ 1 → (∀ i, -ε ≤ F x i) →
      ∃ y : V, ‖y-x‖ ≤ 2*C*ε ∧ ∀ i, 0 ≤ F y i := by
  obtain ⟨C,hC,hcorr⟩ := bounded_correction R
  refine ⟨C,hC,?_⟩
  intro x ε he hsmall hx
  let S := {z : V × ℝ | (‖z.1-x‖+2*C*z.2 ≤ 2*C*ε) ∧ 0 ≤ z.2 ∧
    ∀ i, -z.2 ≤ F z.1 i}
  have hclosed : IsClosed S := by
    have h₁ : IsClosed {z : V × ℝ | ‖z.1-x‖+2*C*z.2 ≤ 2*C*ε} :=
      isClosed_le (by fun_prop) continuous_const
    have h₂ : IsClosed {z : V × ℝ | 0 ≤ z.2} := isClosed_le continuous_const continuous_snd
    have h₃ : IsClosed {z : V × ℝ | ∀ i, -z.2 ≤ F z.1 i} := by
      simpa only [Set.ofPred_forall,Pi.neg_apply,Function.comp_apply] using isClosed_iInter fun i : I =>
        isClosed_le (continuous_snd.neg : Continuous (fun z : V × ℝ => -z.2))
          ((hc i).comp continuous_fst)
    exact h₁.inter (h₂.inter h₃)
  have hcompact : IsCompact S := by
    refine ((isCompact_closedBall x (2*C*ε)).prod (isCompact_Icc (a:=(0:ℝ)) (b:=ε))).of_isClosed_subset
      hclosed ?_
    rintro ⟨y,t⟩ ⟨h₁,h₂,_⟩
    change ‖y-x‖+2*C*t ≤ 2*C*ε at h₁
    change 0 ≤ t at h₂
    refine ⟨?_,h₂,?_⟩
    · change dist y x ≤ 2*C*ε
      rw [dist_eq_norm]
      nlinarith
    · change t ≤ ε
      exact le_of_mul_le_mul_left (show 2*C*t ≤ 2*C*ε by linarith [norm_nonneg (y-x)])
        (by positivity)
  have hne : S.Nonempty := ⟨(x,ε),by simp [S,he,hx]⟩
  obtain ⟨⟨y,t⟩,hm,hmin⟩ := hcompact.exists_isMinOn hne
    (continuous_snd.continuousOn : ContinuousOn (fun z : V × ℝ => z.2) S)
  obtain ⟨hbudget,ht0,hbound⟩ := hm
  change ‖y-x‖+2*C*t ≤ 2*C*ε at hbudget
  change 0 ≤ t at ht0
  change ∀ i, -t ≤ F y i at hbound
  rcases ht0.eq_or_lt with heq|hp
  · subst t
    exact ⟨y,by simpa using hbudget,by simpa using hbound⟩
  obtain ⟨h,hsize,hgain⟩ := hcorr (F y) t hp hbound (fun μ hμ hz => hpos μ hμ hz y)
  have hn : ‖y‖+‖h‖ ≤ ‖x‖+2*C*ε := by
    have hh := norm_add_le (y-x) x
    rw [sub_add_cancel] at hh
    nlinarith
  have herr : 8*(‖y‖+‖h‖)*‖h‖ ≤ t/4 := by
    have ha := mul_le_mul hn hsize (norm_nonneg _) (by positivity)
    have hb := mul_le_mul_of_nonneg_right hsmall hp.le
    linarith only [ha,hb]
  have hnew : (y+h,t/2) ∈ S := by
    refine ⟨?_,half_pos hp |>.le,?_⟩
    · change ‖y+h-x‖+2*C*(t/2) ≤ 2*C*ε
      rw [show y+h-x=y-x+h by abel]
      linarith [norm_add_le (y-x) h]
    · intro i
      change -(t/2) ≤ F (y+h) i
      linarith only [ht y h i,hgain i,herr]
  have hh : t ≤ t/2 := hmin hnew
  exfalso
  linarith

-- All velocities in the one-sided linearization are realizable to
-- second-order accuracy. The error bound is uniform along a fixed ray.
set_option maxHeartbeats 850000 in
theorem realize_velocity {V I : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [ProperSpace V] [Fintype I] (R : V →ₗ[ℝ] (I → ℝ)) (F : V → I → ℝ)
    (hc : ∀ i, Continuous fun x => F x i)
    (ht : ∀ y h i, F y i+R h i-8*(‖y‖+‖h‖)*‖h‖ ≤ F (y+h) i)
    (hpos : ∀ μ : I → ℝ, (∀ i, 0 ≤ μ i) → (∀ x, ∑ i, μ i*R x i=0) →
      ∀ y, 0 ≤ ∑ i, μ i*F y i)
    (hz : ∀ i, F 0 i=0) (v : V) (hv : ∀ i, 0 ≤ R v i) :
    ∃ (K : ℝ) (w : ℝ → V), 0 ≤ K ∧ Tendsto w (𝓝[>] 0) (𝓝 v) ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), ‖w t-v‖ ≤ K*t ∧ ∀ i, 0 ≤ F (t • w t) i := by
  classical
  obtain ⟨C,hC,hproj⟩ := local_projection R F hc ht hpos
  let K := 16*C*‖v‖^2
  let δ (t : ℝ) := 8*t^2*‖v‖^2
  let g (t : ℝ) := 32*C*(‖t • v‖+2*C*δ t)
  have hg : Continuous g := by unfold g δ; fun_prop
  have hsmall : ∀ᶠ t in 𝓝[>] (0:ℝ), g t < 1 := by
    have hh : g 0 < 1 := by simp [g,δ]
    exact (hg.continuousAt.eventually (gt_mem_nhds hh)).filter_mono nhdsWithin_le_nhds
  let P (t : ℝ) (u : V) := ‖u-v‖ ≤ K*t ∧ ∀ i, 0 ≤ F (t • u) i
  have hgood : ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ u, P t u := by
    filter_upwards [hsmall,self_mem_nhdsWithin] with t hs hp
    have htp : 0 < t := hp
    have hlow (i) : -δ t ≤ F (t • v) i := by
      have hh := ht 0 (t • v) i
      rw [hz,norm_zero,zero_add,zero_add,zero_add,map_smul,Pi.smul_apply,smul_eq_mul,
        norm_smul,Real.norm_of_nonneg htp.le] at hh
      dsimp only [δ]
      linarith only [hh,mul_nonneg htp.le (hv i)]
    obtain ⟨y,hy,hv'⟩ := hproj (t • v) (δ t) (by unfold δ; positivity) hs.le hlow
    have he : t • (t⁻¹ • y)=y := by rw [smul_smul,mul_inv_cancel₀ htp.ne',one_smul]
    refine ⟨t⁻¹ • y,?_,by rwa [he]⟩
    apply le_of_mul_le_mul_left _ htp
    rw [show t*‖t⁻¹ • y-v‖=‖t • (t⁻¹ • y-v)‖ by rw [norm_smul,Real.norm_of_nonneg htp.le],smul_sub,he]
    unfold K; unfold δ at hy
    linarith only [hy]
  let w := fun t => if h : ∃ u, P t u then Classical.choose h else v
  have hw : ∀ᶠ t in 𝓝[>] (0:ℝ), P t (w t) := by
    filter_upwards [hgood] with t h
    simpa only [w,dif_pos h] using Classical.choose_spec h
  refine ⟨K,w,by unfold K; positivity,?_,hw⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun t : ℝ => K*t) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=K)).mul
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0))
  exact squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _))
    (hw.mono (fun _ h => h.1)) hlim

theorem exact_at_limit {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {v : V} {w : ℝ → V} (hw : Tendsto w (𝓝[>] 0) (𝓝 v))
    (A B : V → ℝ) (ha : Continuous A) (hb : Continuous B)
    (he : ∀ᶠ t in 𝓝[>] (0:ℝ), t*A (w t)+t^2*B (w t)=0) : A v=0 := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hh : Tendsto (fun t => A (w t)+t*B (w t)) (𝓝[>] 0) (𝓝 (A v)) := by
    simpa only [zero_mul,add_zero,Function.comp_def] using
      (ha.continuousAt.tendsto.comp hw).add (ht.mul (hb.continuousAt.tendsto.comp hw))
  have hz : ∀ᶠ t in 𝓝[>] (0:ℝ), A (w t)+t*B (w t)=0 := by
    filter_upwards [he,self_mem_nhdsWithin] with t he ht
    have hp : 0 < t := ht
    apply (mul_eq_zero.mp (show t*(A (w t)+t*B (w t))=0 by linarith only [he])).resolve_left hp.ne'
  exact tendsto_nhds_unique hh (tendsto_const_nhds.congr' (hz.mono (fun _ h => h.symm)))

theorem positive_balance {V I : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Fintype I] (R : V →ₗ[ℝ] (I → ℝ)) (h : ∀ v, (∀ i, 0 ≤ R v i) → ∀ i, R v i=0) :
    ∃ μ : I → ℝ, (∀ i, 0 < μ i) ∧ ∀ x, ∑ i, μ i*R x i = 0 := by
  classical
  have hd : Disjoint (LinearMap.range R : Set (I → ℝ)) (stdSimplex ℝ I) := by
    rw [Set.disjoint_left]
    rintro y ⟨x,rfl⟩ ⟨hx,hh⟩
    simp [h x hx] at hh
  obtain ⟨f,u,v,hu,huv,hv⟩ := geometric_hahn_banach_closed_compact
    (LinearMap.range R).convex (LinearMap.range R).closed_of_finiteDimensional
    (convex_stdSimplex ℝ I) (isCompact_stdSimplex ℝ I) hd
  have hp := hu 0 (LinearMap.range R).zero_mem
  rw [map_zero] at hp
  let e (i : I) := (Pi.single i (1:ℝ) : I → ℝ)
  let μ (i) := f (e i)
  have he (x : I → ℝ) : ∑ i, μ i*x i = f x := by
    have hh : ∑ i,x i • e i = x := by ext j; simp [e,Finset.sum_apply,Pi.single_apply]
    calc
      _ = ∑ i, f (x i • e i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [map_smul,smul_eq_mul,mul_comm]
      _ = _ := by rw [← map_sum,hh]
  have hnon (x : V) : f (R x) ≤ 0 := by
    apply forever_linear (b:=u)
    intro t _
    have ht := hu (R (t • x)) (LinearMap.mem_range_self _ _)
    rw [map_smul,map_smul,smul_eq_mul] at ht
    exact ht.le
  refine ⟨μ,fun i => (hp.trans huv).trans (hv _ (single_mem_stdSimplex ℝ i)),fun x => ?_⟩
  have hn := hnon (-x)
  rw [map_neg,map_neg] at hn
  rw [he]
  exact le_antisymm (hnon x) (neg_nonpos.mp hn)

set_option maxHeartbeats 850000 in
theorem face_velocity {V I : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [ProperSpace V] [Fintype I] (R : V →ₗ[ℝ] (I → ℝ)) (B : V → I → ℝ)
    (hr : ∀ i, Continuous fun x => R x i)
    (hb : ∀ i, Continuous fun x => B x i)
    (hscale : ∀ t : ℝ, ∀ z i, B (t • z) i=t^2*B z i)
    (ht : ∀ y h i, B y i-8*(‖y‖+‖h‖)*‖h‖ ≤ B (y+h) i)
    (hpos : ∀ μ : I → ℝ, (∀ i, 0 ≤ μ i) → (∀ x, ∑ i, μ i*R x i=0) →
      ∀ y, 0 ≤ ∑ i, μ i*B y i)
    (he : ∀ᶠ x in 𝓝 (0:V), (∀ i, 0 ≤ R x i+B x i) → ∀ i, R x i+B x i=0)
    (v : V) (hv : ∀ i, 0 ≤ R v i) :
    (∀ i, R v i=0) ∧ ∀ μ : I → ℝ, (∀ x, ∑ i, μ i*R x i=0) → ∑ i, μ i*B v i=0 := by
  let F (z) (i) := R z i+B z i
  have hc (i) : Continuous (fun x => F x i) := (hr i).add (hb i)
  have herr (y h i) : F y i+R h i-8*(‖y‖+‖h‖)*‖h‖ ≤ F (y+h) i := by
    simp only [F,map_add,Pi.add_apply]
    linarith only [ht y h i]
  have hp (μ : I → ℝ) (hm : ∀ i, 0 ≤ μ i) (hz : ∀ x, ∑ i, μ i*R x i=0) (z) :
      0 ≤ ∑ i, μ i*F z i := by
    simp only [F,mul_add,Finset.sum_add_distrib,hz,zero_add]
    exact hpos _ hm hz z
  have hz (i) : F 0 i=0 := by
    have hh := hscale 0 0 i
    simpa [F] using (show B 0 i=0 by simpa using hh)
  obtain ⟨_,w,_,hw,hw'⟩ := realize_velocity R F hc herr hp hz v hv
  have ht0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hy : Tendsto (fun t => t • w t) (𝓝[>] 0) (𝓝 (0:V)) := by simpa using ht0.smul hw
  have heq : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i, t*R (w t) i+t^2*B (w t) i=0 := by
    filter_upwards [hw',hy.eventually he] with t hh h i
    have := h hh.2 i
    rwa [map_smul,Pi.smul_apply,smul_eq_mul,hscale] at this
  refine ⟨fun i => exact_at_limit hw (fun x => R x i) (fun x => B x i)
      (hr i) (hb i) (heq.mono (fun _ h => h i)),?_⟩
  intro μ hμ
  have hfun : Continuous (fun x => ∑ i, μ i*B x i) :=
    continuous_finsetSum _ (fun i _ => continuous_const.mul (hb i))
  have hzero : ∀ᶠ t in 𝓝[>] (0:ℝ), ∑ i, μ i*B (w t) i=0 := by
    filter_upwards [heq,self_mem_nhdsWithin] with t he ht
    have htp : 0 < t := ht
    have hm : t*(∑ i, μ i*R (w t) i) + t^2*(∑ i, μ i*B (w t) i)=0 := by
      rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero
      intro i _
      linear_combination μ i * he i
    rw [hμ,mul_zero,zero_add] at hm
    exact (mul_eq_zero.mp hm).resolve_left (sq_pos_of_pos htp).ne'
  exact tendsto_nhds_unique (hfun.continuousAt.tendsto.comp hw)
    (tendsto_const_nhds.congr' (hzero.mono (fun _ h => h.symm)))

theorem stable_margins {I : Type} [Fintype I] (x : I → ℝ²) (D : ℝ)
    (hs : ∀ i j, i ≠ j → 1 ≤ dist (x i) (x j))
    (hd : ∀ i j, dist (x i) (x j) ≤ D) :
    ∀ᶠ h : I → ℝ² in 𝓝 0, ∀ i j,
      (i ≠ j → dist (x i) (x j) ≠ 1 → 1 < dist ((x+h) i) ((x+h) j)) ∧
      (dist (x i) (x j) ≠ D → dist ((x+h) i) ((x+h) j) < D) := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  have hlim : Tendsto (fun h => dist ((x+h) i) ((x+h) j)) (𝓝 0)
      (𝓝 (dist (x i) (x j))) := by
    have hc : Continuous (fun h => dist ((x+h) i) ((x+h) j)) := by fun_prop
    simpa using (hc.continuousAt (x:=0)).tendsto
  apply Eventually.and
  · by_cases hi : i ≠ j ∧ dist (x i) (x j) ≠ 1
    · have hlt : 1 < dist (x i) (x j) := lt_of_le_of_ne (hs i j hi.1) hi.2.symm
      exact (hlim.eventually (Ioi_mem_nhds hlt)).mono (fun _ hh _ _ => hh)
    exact Eventually.of_forall (fun _ h he => (hi ⟨h,he⟩).elim)
  · by_cases hi : dist (x i) (x j)=D
    · exact Eventually.of_forall (fun _ h => (h hi).elim)
    · exact (hlim.eventually (Iio_mem_nhds (lt_of_le_of_ne (hd i j) hi))).mono
        (fun _ hh _ => hh)

set_option maxHeartbeats 1300000 in
theorem thin_face {I : Type} [Fintype I] (x₀ : I → ℝ²) (D δ : ℝ)
    (_hD : 1 < D) (hδ : 0 < δ)
    (hs : ∀ i j, i ≠ j → 1 ≤ dist (x₀ i) (x₀ j))
    (hd : ∀ i j, dist (x₀ i) (x₀ j) ≤ D) :
    ∃ x : I → ℝ², ‖x-x₀‖ < δ ∧
      (∀ i j, i ≠ j → 1 ≤ dist (x i) (x j)) ∧
      (∀ i j, dist (x i) (x j) ≤ D) ∧
      (∀ i j, dist (x i) (x j)=1 → dist (x₀ i) (x₀ j)=1) ∧
      (∀ i j, dist (x i) (x j)=D → dist (x₀ i) (x₀ j)=D) ∧
      ∀ᶠ h : I → ℝ² in 𝓝 0,
        (∀ i j, dist (x i) (x j)=1 → 1 ≤ dist ((x+h) i) ((x+h) j)) →
        (∀ i j, dist (x i) (x j)=D → dist ((x+h) i) ((x+h) j) ≤ D) →
        ∀ i j, dist (x i) (x j)=1 ∨ dist (x i) (x j)=D →
          dist ((x+h) i) ((x+h) j)=dist (x i) (x j) := by
  classical
  let G (x : I → ℝ²) := ‖x-x₀‖<δ ∧
      (∀ i j, i ≠ j → 1 ≤ dist (x i) (x j)) ∧
      (∀ i j, dist (x i) (x j) ≤ D) ∧
      (∀ i j, dist (x i) (x j)=1 → dist (x₀ i) (x₀ j)=1) ∧
      (∀ i j, dist (x i) (x j)=D → dist (x₀ i) (x₀ j)=D)
  let A (x : I → ℝ²) := Finset.univ.filter (fun z : I × I =>
    dist (x z.1) (x z.2)=1 ∨ dist (x z.1) (x z.2)=D)
  let S := {n : ℕ | ∃ x, G x ∧ (A x).card=n}
  have hne : S.Nonempty := ⟨_,x₀,⟨by simpa using hδ,hs,hd,fun _ _ h => h,fun _ _ h => h⟩,rfl⟩
  obtain ⟨x,⟨hx,hsep,hdiam,h₁,h₂⟩,hmin⟩ :=
    (show ∃ x, G x ∧ (A x).card=sInf S from Nat.sInf_mem hne)
  have hc : Continuous (fun h => ‖x+h-x₀‖) := by fun_prop
  have hh : ∀ᶠ h : I → ℝ² in 𝓝 0, ‖x+h-x₀‖<δ :=
    hc.continuousAt.eventually (gt_mem_nhds (by simpa using hx : ‖x+0-x₀‖<δ))
  refine ⟨x,hx,hsep,hdiam,h₁,h₂,?_⟩
  filter_upwards [hh,stable_margins x D hsep hdiam] with h hh hm hu hl
  have hunit (i j) (he : dist ((x+h) i) ((x+h) j)=1) : dist (x i) (x j)=1 := by
    by_contra ht
    have hne : i ≠ j := by rintro rfl; simp at he
    exact ((hm i j).1 hne ht).ne' he
  have hlong (i j) (he : dist ((x+h) i) ((x+h) j)=D) : dist (x i) (x j)=D := by
    by_contra ht
    exact ((hm i j).2 ht).ne he
  have hgood : G (x+h) := by
    refine ⟨hh,?_,?_,fun i j he => h₁ i j (hunit i j he),fun i j he => h₂ i j (hlong i j he)⟩
    · intro i j hij
      by_cases he : dist (x i) (x j)=1
      · exact hu i j he
      · exact ((hm i j).1 hij he).le
    · intro i j
      by_cases he : dist (x i) (x j)=D
      · exact hl i j he
      · exact ((hm i j).2 he).le
  have hsub : A (x+h) ⊆ A x := by
    intro z hz
    obtain ⟨hm,he⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨hm,he.imp (hunit _ _) (hlong _ _)⟩
  have hhsize : (A x).card ≤ (A (x+h)).card :=
    hmin.trans_le (Nat.sInf_le (show (A (x+h)).card ∈ S from ⟨_,hgood,rfl⟩))
  have heq := Finset.eq_of_subset_of_card_le hsub hhsize
  intro i j he
  have hmem : (i,j) ∈ A (x+h) := by
    rw [heq]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩
  rcases (Finset.mem_filter.mp hmem).2 with H|H
  · exact H.trans (hunit i j H).symm
  · exact H.trans (hlong i j H).symm

theorem finite_diameter_hit (A : Finset ℝ²) (hne : A.Nonempty) :
    ∃ p ∈ A, ∃ q ∈ A, dist p q = diam (A : Set ℝ²) := by
  obtain ⟨z,hm,hmax⟩ := Finset.exists_max_image (A ×ˢ A)
    (fun z : ℝ² × ℝ² => dist z.1 z.2) (hne.product hne)
  obtain ⟨hp,hq⟩ := Finset.mem_product.mp hm
  exact ⟨z.1,hp,z.2,hq,le_antisymm (dist_le_diam_of_mem A.finite_toSet.isBounded hp hq)
    (diam_le_of_forall_dist_le dist_nonneg
      (fun p hp q hq => hmax (p,q) (Finset.mem_product.mpr ⟨hp,hq⟩)))⟩

set_option maxHeartbeats 1500000 in
theorem regular_configuration (A : Finset ℝ²) (D δ : ℝ)
    (_hne : A.Nonempty) (hD : 1 < D) (hδ : 0 < δ)
    (hd : diam (A : Set ℝ²)=D)
    (hs : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → 1 ≤ dist i j)
    (hm : ∀ B : Finset ℝ², B.card=A.card →
      (∀ i ∈ B, ∀ j ∈ B, i ≠ j → 1 ≤ dist i j) → D ≤ diam (B : Set ℝ²))
    (ht : ¬∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, dist p q=1 ∧ dist q r=1 ∧ dist p r=1) :
    ∃ B : Finset ℝ², B.card=A.card ∧ diam (B : Set ℝ²)=D ∧
      (∀ p ∈ A, ∃ q ∈ B, dist p q < δ) ∧
      (∀ i ∈ B, ∀ j ∈ B, i ≠ j → 1 ≤ dist i j) ∧
      (¬∃ p ∈ B, ∃ q ∈ B, ∃ r ∈ B, dist p q=1 ∧ dist q r=1 ∧ dist p r=1) ∧
      ((B ×ˢ B).filter (fun z => dist z.1 z.2=1)).card ≤
        ((A ×ˢ A).filter (fun z => dist z.1 z.2=1)).card ∧
      ((¬∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, q ≠ r ∧ dist p q=D ∧ dist p r=D) →
       (¬∃ p ∈ B, ∃ q ∈ B, ∃ r ∈ B, q ≠ r ∧ dist p q=D ∧ dist p r=D)) ∧
      ∀ᶠ h : B → ℝ² in 𝓝 0,
        (∀ i j : B, dist i.val j.val=1 → 1 ≤ dist (i.val+h i) (j.val+h j)) →
        (∀ i j : B, dist i.val j.val=D → dist (i.val+h i) (j.val+h j) ≤ D) →
        ∀ i j : B, dist i.val j.val=1 ∨ dist i.val j.val=D →
          dist (i.val+h i) (j.val+h j)=dist i.val j.val := by
  classical
  have hh (i j : A) (hn : i ≠ j) : 1 ≤ dist i.val j.val :=
    hs _ i.property _ j.property (fun he => hn (Subtype.ext he))
  have hu (i j : A) : dist i.val j.val ≤ D := hd ▸
    dist_le_diam_of_mem A.finite_toSet.isBounded i.property j.property
  obtain ⟨x,hx,hsep,hdiam,h₁,h₂,hflat⟩ :=
    thin_face (fun i : A => i.val) D δ hD hδ hh hu
  let B := Finset.univ.image x
  have hmem (i) : x i ∈ B := Finset.mem_image_of_mem x (Finset.mem_univ _)
  have hinj : Function.Injective x := by
    intro i j he
    by_contra hn
    have := hsep i j hn
    rw [he,dist_self] at this
    norm_num at this
  have hcard : B.card=A.card := by
    simp [B,Finset.card_image_of_injective _ hinj]
  have hb (p) (hp : p ∈ B) (q) (hq : q ∈ B) (hne : p ≠ q) : 1 ≤ dist p q := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hq
    exact hsep i j (fun h => hne (congrArg x h))
  have hbD : diam (B : Set ℝ²)=D := by
    apply le_antisymm _ (hm B hcard hb)
    apply diam_le_of_forall_dist_le (by linarith : 0 ≤ D)
    intro p hp q hq
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hq
    exact hdiam _ _
  let y (p : ℝ²) := if hp : p ∈ A then x ⟨p,hp⟩ else p
  have hy (i : A) : y i.val=x i := dif_pos i.property
  let j := fun i : A => (⟨x i,hmem i⟩ : B)
  have hj : Function.Surjective j := by
    rintro ⟨p,hp⟩
    obtain ⟨i,_,he⟩ := Finset.mem_image.mp hp
    exact ⟨i,Subtype.ext he⟩
  refine ⟨B,hcard,hbD,?_,hb,?_,?_,?_,?_⟩
  · intro p hp
    refine ⟨x ⟨p,hp⟩,hmem _,?_⟩
    rw [dist_comm,dist_eq_norm]
    exact lt_of_le_of_lt (norm_le_pi_norm (x-fun i : A => i.val) (⟨p,hp⟩ : A)) hx
  · rintro ⟨p,hp,q,hq,r,hr,h₁',h₂',h₃'⟩
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hr
    exact ht ⟨_,i.property,_,j.property,_,k.property,h₁ i j h₁',h₁ j k h₂',h₁ i k h₃'⟩
  · let U := (A ×ˢ A).filter (fun z => dist z.1 z.2=1)
    have hsub : (B ×ˢ B).filter (fun z => dist z.1 z.2=1) ⊆ U.image (Prod.map y y) := by
      rintro ⟨p,q⟩ hpq
      obtain ⟨hm,hpq'⟩ := Finset.mem_filter.mp hpq
      obtain ⟨hp,hq⟩ := Finset.mem_product.mp hm
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hq
      exact Finset.mem_image.mpr ⟨(i.val,j.val),Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨i.property,j.property⟩,h₁ i j hpq'⟩,Prod.ext (hy i) (hy j)⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  · intro hm
    rintro ⟨p,hp,q,hq,r,hr,hne,hpq,hpr⟩
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hr
    exact hm ⟨_,i.property,_,j.property,_,k.property,
      (fun he => hne (congrArg x (Subtype.ext he))),h₂ i j hpq,h₂ i k hpr⟩
  · let L (h : B → ℝ²) := fun i : A => h (j i)
    have hc : Continuous L := by unfold L; fun_prop
    have hlim : Tendsto L (𝓝 0) (𝓝 0) := hc.continuousAt
    filter_upwards [hlim.eventually hflat] with h hh hunit hlong p q hpq
    obtain ⟨i,rfl⟩ := hj p
    obtain ⟨k,rfl⟩ := hj q
    exact hh (fun i j' => hunit (j i) (j j')) (fun i j' => hlong (j i) (j j')) i k hpq

theorem signed_increment {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (s : ℝ) (hs : s=1 ∨ s= -1) (x y : V) (a b : ℝ) (hx : ‖x‖ ≤ 2*a) (hy : ‖y‖ ≤ 2*b)
    (ha : 0 ≤ a) (_hb : 0 ≤ b) :
    s*‖x‖^2-8*(a+b)*b ≤ s*‖x+y‖^2 := by
  have hxy : |⟪x,y⟫_ℝ| ≤ 2*a*(2*b) :=
    (abs_real_inner_le_norm x y).trans (mul_le_mul hx hy (norm_nonneg _) (by positivity))
  have hy' := pow_le_pow_left₀ (norm_nonneg _) hy 2
  rw [norm_add_sq_real]
  rcases hs with rfl|rfl <;> nlinarith [(abs_le.mp hxy).1,(abs_le.mp hxy).2]

theorem signed_flatness {I J : Type} [Fintype I] [Fintype J] (x : I → ℝ²)
    (D : ℝ) (hD : 1 < D) (p q : J → I) (s : J → ℝ)
    (hs : ∀ i, s i=1 ∧ dist (x (p i)) (x (q i))=1 ∨
      s i= -1 ∧ dist (x (p i)) (x (q i))=D)
    (hcover : ∀ i j, dist (x i) (x j)=1 ∨ dist (x i) (x j)=D →
      ∃ e, (p e=i ∧ q e=j) ∨ (p e=j ∧ q e=i))
    (hflat : ∀ᶠ h : I → ℝ² in 𝓝 0,
        (∀ i j, dist (x i) (x j)=1 → 1 ≤ dist (x i+h i) (x j+h j)) →
        (∀ i j, dist (x i) (x j)=D → dist (x i+h i) (x j+h j) ≤ D) →
        ∀ i j, dist (x i) (x j)=1 ∨ dist (x i) (x j)=D →
          dist (x i+h i) (x j+h j)=dist (x i) (x j)) :
    ∀ᶠ h : I → ℝ² in 𝓝 0,
      (∀ i, 0 ≤ s i*(2 * ⟪x (p i)-x (q i),h (p i)-h (q i)⟫_ℝ)+s i*‖h (p i)-h (q i)‖^2) →
      ∀ i, s i*(2 * ⟪x (p i)-x (q i),h (p i)-h (q i)⟫_ℝ)+s i*‖h (p i)-h (q i)‖^2=0 := by
  filter_upwards [hflat] with h hh hfeas
  have he (i) :
      s i*(2 * ⟪x (p i)-x (q i),h (p i)-h (q i)⟫_ℝ)+s i*‖h (p i)-h (q i)‖^2 =
        s i*((dist (x (p i)+h (p i)) (x (q i)+h (q i)))^2-dist (x (p i)) (x (q i))^2) := by
    rw [dist_eq_norm,dist_eq_norm,add_sub_add_comm,norm_add_sq_real]
    ring
  have hslot (i j) (hij : dist (x i) (x j)=1 ∨ dist (x i) (x j)=D) :
      ∃ l, dist (x (p l)) (x (q l))=dist (x i) (x j) ∧
        dist (x (p l)+h (p l)) (x (q l)+h (q l))=dist (x i+h i) (x j+h j) := by
    obtain ⟨l,hl⟩ := hcover _ _ hij
    refine ⟨l,?_⟩
    rcases hl with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · simp [h₁,h₂]
    · rw [h₁,h₂]
      exact ⟨dist_comm _ _,dist_comm _ _⟩
  have h₁ (i j) (hij : dist (x i) (x j)=1) : 1 ≤ dist (x i+h i) (x j+h j) := by
    obtain ⟨l,hd,hu⟩ := hslot i j (.inl hij)
    have hsign : s l=1 := ((hs l).resolve_right (by rintro ⟨_,h⟩; linarith)).1
    have := hfeas l
    rw [he,hsign,hd,hu,hij] at this
    nlinarith [dist_nonneg (x:=x i+h i) (y:=x j+h j)]
  have h₂ (i j) (hij : dist (x i) (x j)=D) : dist (x i+h i) (x j+h j) ≤ D := by
    obtain ⟨l,hd,hu⟩ := hslot i j (.inr hij)
    have hsign : s l= -1 := ((hs l).resolve_left (by rintro ⟨_,h⟩; linarith)).1
    have := hfeas l
    rw [he,hsign,hd,hu,hij] at this
    nlinarith
  intro i
  rw [he,hh h₁ h₂ _ _ ((hs i).imp And.right And.right),sub_self,mul_zero]

set_option maxHeartbeats 1500000 in
theorem active_regular {I J : Type} [Fintype I] [Fintype J] (x : I → ℝ²)
    (D : ℝ) (hD : 1 < D) (p q : J → I) (s : J → ℝ)
    (hs : ∀ i, s i=1 ∧ dist (x (p i)) (x (q i))=1 ∨
      s i= -1 ∧ dist (x (p i)) (x (q i))=D)
    (hcover : ∀ i j, dist (x i) (x j)=1 ∨ dist (x i) (x j)=D →
      ∃ e, (p e=i ∧ q e=j) ∨ (p e=j ∧ q e=i))
    (hflat : ∀ᶠ h : I → ℝ² in 𝓝 0,
        (∀ i j, dist (x i) (x j)=1 → 1 ≤ dist (x i+h i) (x j+h j)) →
        (∀ i j, dist (x i) (x j)=D → dist (x i+h i) (x j+h j) ≤ D) →
        ∀ i j, dist (x i) (x j)=1 ∨ dist (x i) (x j)=D →
          dist (x i+h i) (x j+h j)=dist (x i) (x j))
    (hpsd : ∀ μ : J → ℝ, (∀ i, 0 ≤ μ i) →
      (∀ w : I → ℝ², ∑ i, μ i * s i * ⟪x (p i)-x (q i),w (p i)-w (q i)⟫_ℝ = 0) →
      ∀ v : I → ℝ², 0 ≤ ∑ i, μ i * s i * ‖v (p i)-v (q i)‖^2) :
    (∃ μ : J → ℝ, (∀ i, 0 < μ i) ∧
      ∀ w : I → ℝ², ∑ i, μ i * s i * ⟪x (p i)-x (q i),w (p i)-w (q i)⟫_ℝ = 0) ∧
    ∀ v : I → ℝ², (∀ i, 0 ≤ s i * ⟪x (p i)-x (q i),v (p i)-v (q i)⟫_ℝ) →
      (∀ i, ⟪x (p i)-x (q i),v (p i)-v (q i)⟫_ℝ = 0) ∧
      ∀ μ : J → ℝ, (∀ w : I → ℝ², ∑ i, μ i * s i * ⟪x (p i)-x (q i),w (p i)-w (q i)⟫_ℝ = 0) →
       ∑ i, μ i * s i * ‖v (p i)-v (q i)‖^2 = 0 := by
  let R : (I → ℝ²) →ₗ[ℝ] (J → ℝ) :=
    { toFun := fun v i => s i*(2 * ⟪x (p i)-x (q i),v (p i)-v (q i)⟫_ℝ)
      map_add' := by
        intro a b; ext i; simp only [Pi.add_apply,add_sub_add_comm,inner_add_right]; ring
      map_smul' := by
        intro a b; ext i; simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul,← smul_sub,
          inner_smul_right]; ring }
  let B (v : I → ℝ²) (i) := s i*‖v (p i)-v (q i)‖^2
  have ht (y h i) : B y i-8*(‖y‖+‖h‖)*‖h‖ ≤ B (y+h) i := by
    have hh (v : I → ℝ²) : ‖v (p i)-v (q i)‖ ≤ 2*‖v‖ :=
      (norm_sub_le _ _).trans (by linarith [norm_le_pi_norm v (p i),norm_le_pi_norm v (q i)])
    dsimp only [B,Pi.add_apply]
    rw [add_sub_add_comm (y (p i))]
    exact signed_increment (s i) ((hs i).imp And.left And.left) _ _ _ _ (hh y) (hh h)
      (norm_nonneg _) (norm_nonneg _)
  have he (μ : J → ℝ) (w : I → ℝ²) : (∑ i, μ i*R w i)=0 ↔
      (∑ i, μ i*s i * ⟪x (p i)-x (q i),w (p i)-w (q i)⟫_ℝ)=0 := by
    have hh : (∑ i, μ i*R w i) =
        2*∑ i, μ i*s i * ⟪x (p i)-x (q i),w (p i)-w (q i)⟫_ℝ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      dsimp [R]; ring
    rw [hh]
    simp
  have hp (μ : J → ℝ) (hm : ∀ i, 0 ≤ μ i) (hμ : ∀ z, ∑ i, μ i*R z i=0) (v) :
      0 ≤ ∑ i, μ i * B v i := by
    simpa only [B,mul_assoc] using hpsd _ hm (fun z => (he _ _).mp (hμ z)) v
  have hh := face_velocity R B
    (by intro i; unfold R; simp only [LinearMap.coe_mk,AddHom.coe_mk]; fun_prop)
    (by intro i; unfold B; fun_prop)
    (by
      intro t v i
      simp only [B,Pi.smul_apply,← smul_sub,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
      ring)
    ht hp (signed_flatness x D hD p q s hs hcover hflat)
  obtain ⟨μ,hm,hμ⟩ := positive_balance R (fun v hv => (hh v hv).1)
  refine ⟨⟨μ,hm,fun w => (he _ _).mp (hμ w)⟩,?_⟩
  intro v hv
  have hnon (i) : 0 ≤ R v i := by
    dsimp only [R,LinearMap.coe_mk,AddHom.coe_mk]
    linarith only [hv i]
  obtain ⟨hl,hr⟩ := hh _ hnon
  constructor
  · intro i
    have hi := hl i
    dsimp [R] at hi
    rcases (hs i).imp And.left And.left with h|h <;> rw [h] at hi <;> linarith
  · intro ν hν
    simpa only [B,mul_assoc] using hr ν (fun w => (he _ _).mpr (hν w))

theorem minimal_through {I W : Type} [Fintype I] (a : W → I → ℝ)
    (u : I → ℝ) (hu : ∀ i, 0 < u i) (he : ∀ w, ∑ i, u i*a w i=0) (j : I) :
    ∃ μ : I → ℝ, (∀ i, 0 ≤ μ i) ∧ (∀ w, ∑ i, μ i*a w i=0) ∧ 0 < μ j ∧
      ∀ ν : I → ℝ, (∀ i, 0 ≤ ν i) → (∀ w, ∑ i, ν i*a w i=0) →
        0 < ∑ i, ν i → (∀ i, μ i=0 → ν i=0) → ∀ i, ν i=0 → μ i=0 := by
  classical
  let S := fun v : I → ℝ => Finset.univ.filter fun i => 0 < v i
  let G := fun v : I → ℝ => (∀ i, 0 ≤ v i) ∧ (∀ w, ∑ i, v i*a w i=0) ∧ 0 < v j
  let B := {n : ℕ | ∃ v, G v ∧ (S v).card=n}
  have hB : B.Nonempty := ⟨_,u,⟨fun i => (hu i).le,he,hu j⟩,rfl⟩
  obtain ⟨μ,⟨hm,hz,hj⟩,hh⟩ := (show ∃ v, G v ∧ (S v).card=sInf B from Nat.sInf_mem hB)
  have hmin (v) (hv : G v) : (S μ).card ≤ (S v).card :=
    hh.trans_le (Nat.sInf_le (show (S v).card ∈ B from ⟨v,hv,rfl⟩))
  refine ⟨μ,hm,hz,hj,?_⟩
  intro ν hn hν hp hs
  have hj' : 0 < ν j := by
    by_contra! hle
    have he : ν j=0 := le_antisymm hle (hn _)
    obtain ⟨t,_,hv,hlt⟩ := finite_cone_step μ ν hm hn hp hs
    let v := fun i => μ i-t*ν i
    have hg : G v := by
      refine ⟨hv,?_,by simpa [v,he] using hj⟩
      intro w
      dsimp only [v]
      simp only [sub_mul,mul_assoc,Finset.sum_sub_distrib,← Finset.mul_sum,hz,hν,mul_zero,sub_zero]
    exact hlt.not_ge (hmin v hg)
  have hsub : S ν ⊆ S μ := by
    intro i hi
    have hv := (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_of_le_of_ne (hm _)
      (fun he => hv.ne' (hs _ he.symm))⟩
  have heq := Finset.eq_of_subset_of_card_le hsub (hmin ν ⟨hn,hν,hj'⟩)
  intro i hi
  by_contra hh
  have hp : i ∈ S μ := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,lt_of_le_of_ne (hm i) (Ne.symm hh)⟩
  rw [← heq] at hp
  exact (Finset.mem_filter.mp hp).2.ne' hi

set_option maxHeartbeats 950000 in
theorem locked_through {I : Type} [Fintype I] (p q : I → ℝ²) (s : I → ℝ)
    (hd : ∀ i, p i ≠ q i) (hs : ∀ i, s i ≠ 0)
    (hpos : ∀ μ : I → ℝ, (∀ i, 0 ≤ μ i) →
      (∀ w : ℝ² → ℝ², ∑ i, μ i * s i * ⟪p i-q i,w (p i)-w (q i)⟫_ℝ = 0) →
      ∀ v : ℝ² → ℝ², 0 ≤ ∑ i, μ i * s i * ‖v (p i)-v (q i)‖^2)
    (hu : ∃ μ : I → ℝ, (∀ i, 0 < μ i) ∧
      ∀ w : ℝ² → ℝ², ∑ i, μ i * s i * ⟪p i-q i,w (p i)-w (q i)⟫_ℝ = 0)
    (hflat : ∀ v : ℝ² → ℝ², (∀ i, 0 ≤ s i * ⟪p i-q i,v (p i)-v (q i)⟫_ℝ) →
       ∀ μ : I → ℝ, (∀ w : ℝ² → ℝ², ∑ i, μ i * s i * ⟪p i-q i,w (p i)-w (q i)⟫_ℝ = 0) →
        ∑ i, μ i * s i * ‖v (p i)-v (q i)‖^2 = 0)
    (j : I) :
    ∃ μ : I → ℝ, (∀ i, 0 ≤ μ i) ∧ 0 < μ j ∧
      (∀ w : ℝ² → ℝ², ∑ i, μ i * s i * ⟪p i-q i,w (p i)-w (q i)⟫_ℝ = 0) ∧
      ∀ v : ℝ² → ℝ², (∀ i, 0 ≤ s i * ⟪p i-q i,v (p i)-v (q i)⟫_ℝ) →
        ∃ (t : ℝ) (u : ℝ²), ∀ i, 0 < μ i →
          (v (p i) = u + t • (WithLp.toLp 2 ![-p i 1,p i 0] : ℝ²)) ∧
          (v (q i) = u + t • (WithLp.toLp 2 ![-q i 1,q i 0] : ℝ²)) := by
  classical
  let a (w : ℝ² → ℝ²) (i) := s i * ⟪p i-q i,w (p i)-w (q i)⟫_ℝ
  obtain ⟨u,hq,hw⟩ := hu
  have hh (w) : ∑ i,u i*a w i=0 := by simpa only [a,mul_assoc] using hw w
  obtain ⟨μ,hn,he,hj,hm⟩ := minimal_through a u hq hh j
  have hp : 0 < ∑ i, μ i := lt_of_lt_of_le hj
    (Finset.single_le_sum (f:=μ) (fun i _ => hn i) (Finset.mem_univ _))
  have heq (w : ℝ² → ℝ²) : ∑ i, μ i*s i * ⟪p i-q i,w (p i)-w (q i)⟫_ℝ = 0 := by
    simpa only [a,mul_assoc] using he w
  refine ⟨μ,hn,hj,heq,?_⟩
  intro v hv
  refine rigid_stress p q s μ hd hs hn hp heq ?_ v hv ?_
  · exact fun ν hν he => hm ν hν (fun w => by simpa only [a,mul_assoc] using he w)
  · let d (z : ℝ² → ℝ²) (i : I) := z (p i)-z (q i)
    let B (z v : ℝ² → ℝ²) (i : I) := s i * ⟪d z i,d v i⟫_ℝ
    have hplus (z) : 0 ≤ ∑ i, μ i * B z z i := by
      simpa only [B,d,real_inner_self_eq_norm_sq,mul_assoc] using hpos μ hn heq z
    have hz : ∑ i, μ i*B v v i=0 := by
      simpa only [B,d,real_inner_self_eq_norm_sq,mul_assoc] using hflat v hv μ heq
    have hexp (z t : ℝ² → ℝ²) (a : ℝ) (i) : B (z+a • t) (z+a • t) i =
        B z z i + (2*a)*B z t i + a^2*B t t i := by
      have hd : d (z+a • t) i=d z i+a • d t i := by
        simp only [d,Pi.add_apply,Pi.smul_apply,smul_sub]
        abel
      dsimp only [B]
      rw [hd,inner_add_left,inner_add_right,inner_add_right,
        inner_smul_right,real_inner_smul_left,real_inner_smul_left,inner_smul_right,
        real_inner_comm (d t i) (d z i)]
      ring
    intro w
    simpa only [B,d,mul_assoc] using polar_zero B hexp μ hplus hz w

set_option maxHeartbeats 1700000 in
theorem rigid_covers {A : Finset ℝ²} (D : ℝ) (hD : 1 < D) (hΔ : diam (A : Set ℝ²)=D)
    (hs : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → 1 ≤ dist i j)
    (hflat : ∀ᶠ h : A → ℝ² in 𝓝 0,
        (∀ i j : A, dist i.val j.val=1 → 1 ≤ dist (i.val+h i) (j.val+h j)) →
        (∀ i j : A, dist i.val j.val=D → dist (i.val+h i) (j.val+h j) ≤ D) →
        ∀ i j : A, dist i.val j.val=1 ∨ dist i.val j.val=D →
          dist (i.val+h i) (j.val+h j)=dist i.val j.val)
    (z : ℝ² × ℝ²) (hz : z ∈ A ×ˢ A) (haz : dist z.1 z.2=1 ∨ dist z.1 z.2=D) :
    ∃ (E : Finset (ℝ² × ℝ²)) (g : ℝ² × ℝ² → ℝ) (S : Finset ℝ²),
      (z ∈ E ∨ z.swap ∈ E) ∧ z.1 ∈ S ∧ z.2 ∈ S ∧ S ⊆ A ∧ (∀ p, p ∈ S ↔ ∃ e ∈ E, e.1=p ∨ e.2=p) ∧
      E ⊆ A ×ˢ A ∧ (∀ e ∈ E, (e.2,e.1) ∉ E) ∧
      (∀ e ∈ E, (0 < g e ∧ dist e.1 e.2=1) ∨ (g e < 0 ∧ dist e.1 e.2=D)) ∧
      (∀ w : ℝ² → ℝ², ∑ e ∈ E, g e * ⟪e.1-e.2,w e.1-w e.2⟫_ℝ = 0) ∧
      (∀ w : ℝ² → ℝ², 0 ≤ ∑ e ∈ E, g e * ‖w e.1-w e.2‖^2) ∧
      (∀ v : ℝ² → ℝ²,
        (∀ p ∈ A, ∀ q ∈ A, dist p q=1 → 0 ≤ ⟪p-q,v p-v q⟫_ℝ) →
        (∀ p ∈ A, ∀ q ∈ A, dist p q=D → ⟪p-q,v p-v q⟫_ℝ ≤ 0) →
        ∃ (t : ℝ) (u : ℝ²), ∀ p ∈ S, v p = u + t • (WithLp.toLp 2 ![-p 1,p 0] : ℝ²)) := by
  classical
  obtain ⟨X,Y,r,u,v,hr,hd,hx,hu,hv⟩ := general_coordinates A
  let T := (A ×ˢ A).filter fun z =>
    X z.2 < X z.1 ∧ (dist z.1 z.2=1 ∨ dist z.1 z.2=D)
  let p := fun i : T => i.val.1
  let q := fun i : T => i.val.2
  let s := fun i : T => if dist (p i) (q i)=1 then (1:ℝ) else -1
  have hm (i : T) : p i ∈ A ∧ q i ∈ A ∧ X (q i)<X (p i) ∧
      (s i=1 ∧ dist (p i) (q i)=1 ∨ s i= -1 ∧ dist (p i) (q i)=D) := by
    obtain ⟨h,h₁,h₂⟩ := Finset.mem_filter.mp i.property
    obtain ⟨hp,hq⟩ := Finset.mem_product.mp h
    refine ⟨hp,hq,h₁,?_⟩
    rcases h₂ with he|he
    · exact Or.inl ⟨if_pos he,he⟩
    · exact Or.inr ⟨if_neg (fun ht => hD.ne' (he.symm.trans ht)),he⟩
  have huniq (i j : T) (h : p i=p j) (h' : q i=q j) : i=j :=
    Subtype.ext (Prod.ext h h')
  have hor (x) (ha : x ∈ A) (y) (hb : y ∈ A) (hg : dist x y=1 ∨ dist x y=D) :
      ∃ i : T, (p i=x ∧ q i=y ∨ p i=y ∧ q i=x) := by
    rcases lt_trichotomy (X x) (X y) with h|h|h
    · exact ⟨⟨(y,x),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb,ha⟩,h,
        by change dist y x=1 ∨ dist y x=D; rwa [dist_comm]⟩⟩,.inr ⟨rfl,rfl⟩⟩
    · have he := hx x ha y hb h
      rw [he,dist_self] at hg
      rcases hg with h|h <;> linarith
    · exact ⟨⟨(x,y),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha,hb⟩,h,hg⟩⟩,
        .inl ⟨rfl,rfl⟩⟩
  have hpq (i) : p i ≠ q i := fun h => (hm i).2.2.1.ne (congrArg X h.symm)
  have hsn (i) : s i ≠ 0 := by unfold s; split <;> norm_num
  have hm' := hm
  rw [← hΔ] at hm'
  have hpos := packing_stress_energy A hs X Y r hr hd ⟨u,hu⟩ ⟨v,hv⟩ p q s hm' huniq
  let P (i) : A := ⟨p i,(hm i).1⟩
  let Q (i) : A := ⟨q i,(hm i).2.1⟩
  let extV (w : A → ℝ²) (x : ℝ²) := if hx : x ∈ A then w ⟨x,hx⟩ else 0
  have hext (w) (i : T) : extV w (p i)=w (P i) ∧ extV w (q i)=w (Q i) :=
    ⟨dif_pos (hm i).1,dif_pos (hm i).2.1⟩
  have hcover (i j : A) (hh : dist i.val j.val=1 ∨ dist i.val j.val=D) :
      ∃ e, P e=i ∧ Q e=j ∨ P e=j ∧ Q e=i := by
    obtain ⟨e,he⟩ := hor i i.property j j.property hh
    exact ⟨e,he.imp (fun h => ⟨Subtype.ext h.1,Subtype.ext h.2⟩)
       (fun h => ⟨Subtype.ext h.1,Subtype.ext h.2⟩)⟩
  obtain ⟨⟨m,hmp,hmq⟩,hlin⟩ := active_regular (fun i : A => i.val) D hD P Q s
    (fun i => (hm i).2.2.2) hcover hflat (by
      intro μ hμ he w
      have hh := hpos μ hμ (fun z => he (fun i => z i.val)) (extV w)
      simp only [(hext w _).1,(hext w _).2] at hh
      exact hh)
  obtain ⟨hz₁,hz₂⟩ := Finset.mem_product.mp hz
  obtain ⟨j,hj⟩ := hor _ hz₁ _ hz₂ haz
  obtain ⟨μ,hμ,hplus,heq,hall⟩ := locked_through p q s hpq hsn hpos
    ⟨m,hmp,fun z => hmq (fun i => z i.val)⟩ (by
      intro z hv t ht
      apply (hlin (fun i => z i.val) hv).2 t
      intro w
      have hh := ht (extV w)
      simp only [(hext w _).1,(hext w _).2] at hh
      exact hh) j
  let g (z : ℝ² × ℝ²) := if h : z ∈ T then μ ⟨z,h⟩*s ⟨z,h⟩ else 0
  let E := T.filter (fun z => g z ≠ 0)
  have he (i : T) : g i.val = μ i*s i := dif_pos i.property
  have hsum (F : ℝ² → ℝ² → ℝ) :
      ∑ z ∈ E, g z * F z.1 z.2 = ∑ i, μ i * s i * F (p i) (q i) := by
    dsimp only [E]
    rw [Finset.sum_filter]
    have hg (z : ℝ² × ℝ²) :
        (if g z ≠ 0 then g z*F z.1 z.2 else 0) = g z*F z.1 z.2 := by
      by_cases hz : g z=0 <;> simp [hz]
    simp only [hg]
    rw [← Finset.sum_attach T (fun z => g z*F z.1 z.2)]
    exact Finset.sum_congr rfl fun i _ => by rw [he]
  let S := E.image Prod.fst ∪ E.image Prod.snd
  have hS (p) : p ∈ S ↔ ∃ e ∈ E, e.1=p ∨ e.2=p := by
    simp only [S,Finset.mem_union,Finset.mem_image]
    constructor
    · rintro (⟨z,hz,h⟩|⟨z,hz,h⟩)
      · exact ⟨z,hz,.inl h⟩
      · exact ⟨z,hz,.inr h⟩
    · rintro ⟨z,hz,h|h⟩
      · exact .inl ⟨z,hz,h⟩
      · exact .inr ⟨z,hz,h⟩
  have hsub : E ⊆ A ×ˢ A := fun _ hz => (Finset.mem_filter.mp
    (Finset.mem_filter.mp hz).1).1
  have hA : S ⊆ A := by
    intro p hp
    obtain ⟨e,hm,h|h⟩ := (hS _).mp hp
    · exact h ▸ (Finset.mem_product.mp (hsub hm)).1
    · exact h ▸ (Finset.mem_product.mp (hsub hm)).2
  have hjE : j.val ∈ E := Finset.mem_filter.mpr ⟨j.property,by rw [he]; exact mul_ne_zero hplus.ne' (hsn j)⟩
  have hpair : z.1 ∈ S ∧ z.2 ∈ S := by
    have h₁ : p j ∈ S := (hS _).mpr ⟨_,hjE,.inl rfl⟩
    have h₂ : q j ∈ S := (hS _).mpr ⟨_,hjE,.inr rfl⟩
    rcases hj with ⟨h,h'⟩ | ⟨h,h'⟩ <;> rw [h] at h₁ <;> rw [h'] at h₂
    · exact ⟨h₁,h₂⟩
    · exact ⟨h₂,h₁⟩
  have hwit : z ∈ E ∨ z.swap ∈ E := by
    rcases hj with ⟨hl,hr⟩|⟨hl,hr⟩
    · have h : j.val=z := Prod.ext hl hr
      exact Or.inl (h ▸ hjE)
    · have h : j.val=z.swap := Prod.ext hl hr
      exact Or.inr (h ▸ hjE)
  refine ⟨E,g,S,hwit,hpair.1,hpair.2,hA,hS,hsub,?_,?_,?_,?_,?_⟩
  · intro z hz h
    have h₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2.1
    have h₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2.1
    exact h₁.not_ge h₂.le
  · intro z hz
    obtain ⟨ht,hg⟩ := Finset.mem_filter.mp hz
    let i : T := ⟨z,ht⟩
    have hh : g z = μ i*s i := he i
    have h₀ := hμ i
    rcases (hm i).2.2.2 with ⟨h,e⟩ | ⟨h,e⟩
    · exact Or.inl ⟨by rw [h] at hh; rcases lt_or_gt_of_ne hg with h'|h' <;> linarith,e⟩
    · exact Or.inr ⟨by rw [h] at hh; rcases lt_or_gt_of_ne hg with h'|h' <;> linarith,e⟩
  · intro w
    rw [hsum (fun a b => ⟪a-b,w a-w b⟫_ℝ)]
    exact heq w
  · intro w
    rw [hsum (fun a b => ‖w a-w b‖^2)]
    exact hpos μ hμ heq w
  · intro v hv₁ hv₂
    have hsign (i) : 0 ≤ s i * ⟪p i-q i,v (p i)-v (q i)⟫_ℝ := by
      obtain ⟨hp,hq,_,h⟩ := hm i
      rcases h with ⟨h,h'⟩|⟨h,h'⟩
      · rw [h,one_mul]; exact hv₁ _ hp _ hq h'
      · rw [h,neg_one_mul]; exact neg_nonneg.mpr (hv₂ _ hp _ hq h')
    obtain ⟨t,W,hW⟩ := hall v hsign
    refine ⟨t,W,?_⟩
    intro p' hp
    obtain ⟨e,he',hh⟩ := (hS p').mp hp
    obtain ⟨het,hg⟩ := Finset.mem_filter.mp he'
    let i : T := ⟨e,het⟩
    have hh' : g e=μ i*s i := he i
    have hμi : 0 < μ i := lt_of_le_of_ne (hμ i) (fun h => hg (by rw [hh',← h,zero_mul]))
    rcases hh with rfl|rfl
    · exact (hW i hμi).1
    · exact (hW i hμi).2

theorem two_sides {V Z : Type} (R : V → V → Prop) (P : Z → V) (k : Z → ℝ)
    (htie : ∀ i j, k i=k j → P i=P j)
    (hnc : ∀ i j u v, k i<k j → k j<k u → k u<k v →
      Relation.EqvGen R (P i) (P u) → Relation.EqvGen R (P j) (P v) →
       Relation.EqvGen R (P i) (P j))
    (i j : Z) (hij : Relation.EqvGen R (P i) (P j)) (_hk : k i < k j) :
    ∃ b : V → Prop, (∀ a c, R a c → (b a ↔ b c)) ∧
      (∀ a, ¬Relation.EqvGen R (P a) (P i) → (b (P a) ↔ k i < k a ∧ k a < k j)) := by
  let b (x) := ∃ z, k i < k z ∧ k z < k j ∧ Relation.EqvGen R (P z) x
  refine ⟨b,?_,?_⟩
  · intro a c h
    constructor
    · rintro ⟨z,hl,hr,hz⟩
      exact ⟨z,hl,hr,.trans _ _ _ hz (.rel _ _ h)⟩
    · rintro ⟨z,hl,hr,hz⟩
      exact ⟨z,hl,hr,.trans _ _ _ hz (.symm _ _ (.rel _ _ h))⟩
  intro a ha
  have hn : k a ≠ k i := by
    intro he
    apply ha
    rw [htie a i he]
    exact .refl _
  have hn' : k a ≠ k j := by
    intro he
    apply ha
    rw [htie a j he]
    exact .symm _ _ hij
  refine ⟨?_,fun h => ⟨a,h.1,h.2,.refl _⟩⟩
  rintro ⟨z,h₁,h₂,hz⟩
  rcases lt_or_gt_of_ne hn with h|h
  · exact (ha (hnc a i z j h h₁ h₂ (.symm _ _ hz) hij)).elim
  rcases lt_or_gt_of_ne hn' with h'|h'
  · exact ⟨h,h'⟩
  have hzi := hnc i z j a h₁ h₂ h' hij hz
  exact (ha (.symm _ _ (.trans _ _ _ hzi hz))).elim

theorem opposite_signs {V I : Type} (R : V → V → Prop)
    (P : I × Bool → V) (k : I × Bool → ℝ) (m : I → ℝ)
    (htie : ∀ i j, k i=k j → P i=P j)
    (hnc : ∀ i j u v, k i<k j → k j<k u → k u<k v →
      Relation.EqvGen R (P i) (P u) → Relation.EqvGen R (P j) (P v) →
       Relation.EqvGen R (P i) (P j))
    (hord : ∀ i j s, k (i,s)<k (j,s) ↔ m i < m j)
    (hsep : ∀ i j, k (i,true) < k (j,false))
    (i : I) (hij : Relation.EqvGen R (P (i,true)) (P (i,false))) :
    ∃ b : V → Prop, (∀ a c, R a c → (b a ↔ b c)) ∧
      ∀ j, (∀ t, ¬Relation.EqvGen R (P (j,t)) (P (i,true))) →
        (b (P (j,true)) ↔ ¬b (P (j,false))) := by
  obtain ⟨b,hb,hside⟩ := two_sides R P k htie hnc _ _ hij (hsep i i)
  refine ⟨b,hb,?_⟩
  intro j hj
  rw [hside _ (hj true),hside _ (hj false),hord,hord]
  rcases lt_trichotomy (m i) (m j) with hl|he|hg
  · simp [hl,hsep,not_lt.mpr hl.le]
  · have hh : k (i,true)=k (j,true) := le_antisymm
      (le_of_not_gt fun h => he.not_gt ((hord _ _ _).mp h))
      (le_of_not_gt fun h => he.not_lt ((hord _ _ _).mp h))
    exact (hj true (by rw [htie _ _ hh]; exact .refl _)).elim
  · simp [hg,hsep,not_lt.mpr hg.le]

set_option maxHeartbeats 1400000 in
theorem diameter_cut (A : Finset ℝ²) (D : ℝ) (hD : 1 < D) (hΔ : diam (A : Set ℝ²)=D)
    (hs : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → 1 ≤ dist i j)
    (R : ℝ² → ℝ² → Prop) (hr : ∀ i j, R i j → i ∈ A ∧ j ∈ A ∧ dist i j=1)
    (a b : ℝ²) (ha : a ∈ A) (hb : b ∈ A) (hab : dist a b=D) (hc : Relation.EqvGen R a b) :
    ∃ B : ℝ² → Prop, (∀ x y, R x y → (B x ↔ B y)) ∧
      ∀ p ∈ A, ∀ q ∈ A, dist p q=D →
      ¬Relation.EqvGen R p a → ¬Relation.EqvGen R q a → (B p ↔ ¬B q) := by
  classical
  obtain ⟨X,Y,r,_,_,hp,hd,hx,_,_⟩ := general_coordinates A
  let T := (A ×ˢ A).filter fun z => X z.2<X z.1 ∧ dist z.1 z.2=D
  let u := fun i : T => i.val.1
  let v := fun i : T => i.val.2
  have hm (i : T) : u i ∈ A ∧ v i ∈ A ∧ X (v i)<X (u i) ∧ dist (u i) (v i)=D := by
    obtain ⟨hr,h₁,h₂⟩ := Finset.mem_filter.mp i.property
    obtain ⟨hu,hv⟩ := Finset.mem_product.mp hr
    exact ⟨hu,hv,h₁,h₂⟩
  have hor (x) (ha : x ∈ A) (y) (hb : y ∈ A) (hg : dist x y=D) :
      ∃ i : T, (u i=x ∧ v i=y ∨ u i=y ∧ v i=x) := by
    rcases lt_trichotomy (X x) (X y) with h|h|h
    · exact ⟨⟨(y,x),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb,ha⟩,h,
        (dist_comm _ _).trans hg⟩⟩,.inr ⟨rfl,rfl⟩⟩
    · have he := hx x ha y hb h
      rw [he,dist_self] at hg
      linarith
    · exact ⟨⟨(x,y),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha,hb⟩,h,hg⟩⟩,
        .inl ⟨rfl,rfl⟩⟩
  let m (i) := (Y (u i)-Y (v i))/(X (u i)-X (v i))
  have hpos (i) : 0 < X (u i)-X (v i) := sub_pos.mpr (hm i).2.2.1
  have hsup (i) := direction_support A X Y r hp hd (u i) (v i) (hm i).1 (hm i).2.1
      ((hm i).2.2.2.trans hΔ.symm) (hpos i) (m i) (div_mul_cancel₀ _ (hpos i).ne').symm
  have hmi : Function.Injective m := by
    intro i j he
    apply Subtype.ext
    apply Prod.ext
    · change u i=u j
      by_contra hn
      have h₁ := (hsup i _ (hm j).1).1 hn
      have h₂ := (hsup j _ (hm i).1).1 (Ne.symm hn)
      rw [he] at h₁
      linarith
    · change v i=v j
      by_contra hn
      have h₁ := (hsup i _ (hm j).2.1).2 hn
      have h₂ := (hsup j _ (hm i).2.1).2 (Ne.symm hn)
      rw [he] at h₁
      linarith
  let P (z : T × Bool) := if z.2 then u z.1 else v z.1
  let sign (z : T × Bool) : ℝ := if z.2 then 1 else -1
  let k (z : T × Bool) := Real.arctan (m z.1) + if 0 < sign z then 0 else Real.pi
  have hP (z) : P z ∈ A := by
    rcases z with ⟨i,s⟩
    cases s
    · exact (hm i).2.1
    · exact (hm i).1
  have hsg (z) : sign z=1 ∨ sign z= -1 := by unfold sign; split <;> simp
  have hsp (z) (t) (ht : t ∈ A) (hn : P z ≠ t) :
      0 < sign z*((X (P z)-X t)+m z.1*(Y (P z)-Y t)) := by
    rcases z with ⟨i,s⟩
    cases s
    · simp [sign,P]; linarith only [(hsup i _ ht).2 hn]
    · simpa [sign,P] using (hsup i _ ht).1 hn
  obtain ⟨_,hord,hsep⟩ := angular_order m hmi k (by intro i; norm_num [k,sign])
  have hcc (i j t l) (hij : R i j) (htl : R t l) (h : ¬Relation.EqvGen R i t) :
      ∃ s d : ℝ, ∀ u, u=i ∨ u=j → ∀ v, v=t ∨ v=l →
        0 < s*(X u-X v)+d*(Y u-Y v) := by
    obtain ⟨hi,hj,he⟩ := hr _ _ hij
    obtain ⟨ht,hl,hf⟩ := hr _ _ htl
    apply separate_contacts A hs X Y r hp hd i j t l hi hj ht hl he hf
    · rintro rfl; exact h (.refl _)
    · rintro rfl; exact h (.symm _ _ (.rel _ _ htl))
    · rintro rfl; exact h (.rel _ _ hij)
    · rintro rfl; exact h (.trans _ _ _ (.rel _ _ hij) (.symm _ _ (.rel _ _ htl)))
  obtain ⟨htie,hnc⟩ := boundary_separation A R X Y P sign (fun z => m z.1) k
    (fun i j h => ⟨(hr i j h).1,(hr i j h).2.1⟩) hcc hP hsg (fun _ => rfl) hsp
  obtain ⟨i,hij⟩ := hor a ha b hb hab
  have hu : Relation.EqvGen R (P (i,true)) (P (i,false)) := by
    change Relation.EqvGen R (u i) (v i)
    rcases hij with ⟨h,h'⟩|⟨h,h'⟩ <;> rw [h,h']
    · exact hc
    · exact .symm _ _ hc
  have hha : Relation.EqvGen R (P (i,true)) a := by
    change Relation.EqvGen R (u i) a
    rcases hij with ⟨h,_⟩|⟨h,_⟩ <;> rw [h]
    · exact .refl _
    · exact .symm _ _ hc
  obtain ⟨B,hB,hside⟩ := opposite_signs R P k m htie hnc hord hsep i hu
  refine ⟨B,hB,?_⟩
  intro p hp' q hq h hpq hqp
  obtain ⟨j,hj⟩ := hor _ hp' _ hq h
  have hs' : B (u j) ↔ ¬B (v j) := by
    apply hside j
    intro t hbad
    have hh := Relation.EqvGen.trans _ _ _ hbad hha
    rcases hj with ⟨h,h'⟩|⟨h,h'⟩ <;> cases t <;> simp only [P, Bool.false_eq_true,
      if_false,if_true,h,h'] at hh <;> contradiction
  rcases hj with ⟨h,h'⟩|⟨h,h'⟩ <;> rw [h,h'] at hs'
  · exact hs'
  · tauto

theorem scalar_sign (E : Finset (ℝ² × ℝ²)) (g : ℝ² × ℝ² → ℝ)
    (hp : ∀ w : ℝ² → ℝ², 0 ≤ ∑ e ∈ E, g e * ‖w e.1-w e.2‖^2)
    (v : ℝ² → ℝ) : 0 ≤ ∑ e ∈ E, g e*(v e.1-v e.2)^2 := by
  let w (p) : ℝ² := WithLp.toLp 2 ![v p,0]
  have hw (p q) : ‖w p-w q‖^2=(v p-v q)^2 := by
    rw [← dist_eq_norm,plane_sq]
    change (v p-v q)^2+((0:ℝ)-0)^2=_
    ring
  simpa only [hw] using hp w

theorem linked_tension (E : Finset (ℝ² × ℝ²)) (g : ℝ² × ℝ² → ℝ)
    (hp : ∀ w : ℝ² → ℝ², 0 ≤ ∑ e ∈ E, g e * ‖w e.1-w e.2‖^2)
    (R : ℝ² → ℝ² → Prop) (hr : ∀ e ∈ E, 0 < g e → R e.1 e.2)
    (z) (hz : z ∈ E) (hg : g z < 0) : Relation.EqvGen R z.1 z.2 := by
  classical
  by_contra hn
  let f (p) : ℝ := if Relation.EqvGen R z.1 p then 1 else 0
  have hh (e) (he : e ∈ E) : g e*(f e.1-f e.2)^2 ≤ 0 := by
    rcases le_or_gt (g e) 0 with h|h
    · exact mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg _)
    · have h₀ : Relation.EqvGen R e.1 e.2 := .rel _ _ (hr e he h)
      have hi : Relation.EqvGen R z.1 e.1 ↔ Relation.EqvGen R z.1 e.2 :=
        ⟨fun h => .trans _ _ _ h h₀,fun h => .trans _ _ _ h (.symm _ _ h₀)⟩
      simp only [f,hi,sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
        zero_pow,mul_zero,le_refl]
  have hzero := le_antisymm (Finset.sum_nonpos hh) (scalar_sign E g hp f)
  have he := (Finset.sum_eq_zero_iff_of_nonpos hh).mp hzero z hz
  have h₁ : f z.1=1 := if_pos (.refl _)
  have h₂ : f z.2=0 := if_neg hn
  rw [h₁,h₂,sub_zero,one_pow,mul_one] at he
  exact hg.ne he

theorem radial_equality (E : Finset (ℝ² × ℝ²)) (g : ℝ² × ℝ² → ℝ)
    (o : ℝ²) (B : ℝ² → Prop)
    (hg : ∀ e ∈ E, 0 < g e ∨ g e < 0)
    (he : ∀ w : ℝ² → ℝ², ∑ e ∈ E, g e * ⟪e.1-e.2,w e.1-w e.2⟫_ℝ = 0)
    (hp : ∀ w : ℝ² → ℝ², 0 ≤ ∑ e ∈ E, g e * ‖w e.1-w e.2‖^2)
    (hc : ∀ e ∈ E, 0 < g e → e.1 ≠ o → e.2 ≠ o → (B e.1 ↔ B e.2))
    (hd : ∀ e ∈ E, g e < 0 → e.1 ≠ o → e.2 ≠ o → (B e.1 ↔ ¬B e.2)) :
    ∀ e ∈ E, dist e.1 e.2^2 =
      if g e < 0 then (dist e.1 o+dist e.2 o)^2 else (dist e.1 o-dist e.2 o)^2 := by
  classical
  let v (p) := if B p then dist p o else -dist p o
  have hu (e) (h : e ∈ E) :
      (v e.1-v e.2)^2 =
      if g e < 0 then (dist e.1 o+dist e.2 o)^2 else (dist e.1 o-dist e.2 o)^2 := by
    by_cases h₁ : e.1=o
    · rw [h₁]
      simp only [v,dist_self]
      split_ifs <;> ring
    by_cases h₂ : e.2=o
    · rw [h₂]
      simp only [v,dist_self]
      split_ifs <;> ring
    rcases hg _ h with hi|hi
    · rw [if_neg (not_lt.mpr hi.le)]
      simp only [v,hc e h hi h₁ h₂]
      split <;> ring
    · rw [if_pos hi]
      simp only [v,hd e h hi h₁ h₂]
      by_cases hh : B e.2 <;> simp [hh]; ring
  let d (e : ℝ² × ℝ²) := g e*dist e.1 e.2^2-g e*(v e.1-v e.2)^2
  have hnon (e) (h : e ∈ E) : 0 ≤ d e := by
    dsimp only [d]
    rw [hu _ h,← mul_sub]
    rcases hg _ h with hi|hi
    · rw [if_neg (not_lt.mpr hi.le)]
      apply mul_nonneg hi.le
      have hh := abs_dist_sub_le e.1 e.2 o
      nlinarith [sq_abs (dist e.1 o-dist e.2 o),abs_nonneg (dist e.1 o-dist e.2 o)]
    · rw [if_pos hi]
      apply mul_nonneg_of_nonpos_of_nonpos hi.le
      have hh := dist_triangle_right e.1 e.2 o
      exact sub_nonpos.mpr (pow_le_pow_left₀ dist_nonneg hh 2)
  have hz : (∑ e ∈ E, g e*dist e.1 e.2^2)=0 := by
    simpa only [id_eq,real_inner_self_eq_norm_sq,dist_eq_norm] using he id
  have hall : (∑ e ∈ E, d e)=0 := by
    apply le_antisymm _ (Finset.sum_nonneg hnon)
    dsimp only [d]
    rw [Finset.sum_sub_distrib,hz]
    linarith only [scalar_sign E g hp v]
  intro e h
  have heq : g e ≠ 0 := (hg _ h).elim (fun ha => ha.ne') (fun ha => ha.ne)
  rw [← hu e h]
  exact mul_left_cancel₀ heq (sub_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg hnon).mp hall e h))

theorem radial_centre {a b o : ℝ²} {D : ℝ} (hD : 0 < D)
    (X Y : ℝ² → ℝ) (xa : X a=0) (xb : X b=D) (ya : Y a=0) (yb : Y b=0)
    (hd : ∀ p q, dist p q^2=(X p-X q)^2+(Y p-Y q)^2)
    (h : D^2=(dist a o+dist b o)^2) : Y o = 0 := by
  have hh : D=dist a o+dist b o := (sq_eq_sq₀ hD.le
    (add_nonneg dist_nonneg dist_nonneg)).mp h
  have ha := hd a o
  have hb := hd b o
  rw [xa,ya] at ha
  rw [xb,yb] at hb
  have hz : X o=dist a o := by
    apply mul_left_cancel₀ hD.ne'
    rw [show dist b o=D-dist a o by linarith] at hb
    linarith only [ha,hb]
  rw [hz] at ha
  nlinarith

theorem radial_neighbour {o p q : ℝ²} (X Y : ℝ² → ℝ) (ho : Y o=0)
    (hd : ∀ p q, dist p q^2=(X p-X q)^2+(Y p-Y q)^2)
    (hr : dist p q^2=(dist p o-dist q o)^2 ∨ dist p q^2=(dist p o+dist q o)^2)
    (hp : Y p=0) (hn : p ≠ o) : Y q=0 := by
  have h₁ := hd p o
  have h₂ := hd q o
  have h₃ := hd p q
  rw [hp,ho] at h₁
  rw [ho] at h₂
  rw [hp] at h₃
  have hs : ((X p-X o)*(X q-X o))^2 = (dist p o*dist q o)^2 := by
    rcases hr with h|h
    · rw [show (X p-X o)*(X q-X o) = dist p o*dist q o by linarith only [h,h₁,h₂,h₃]]
    · rw [show (X p-X o)*(X q-X o) = -(dist p o*dist q o) by linarith only [h,h₁,h₂,h₃],neg_sq]
  rw [mul_pow,mul_pow,show (X p-X o)^2=dist p o^2 by linarith] at hs
  have hq := mul_left_cancel₀ (sq_pos_of_pos (dist_pos.mpr hn)).ne' hs
  nlinarith only [h₂,hq]

theorem restricted_balance (E : Finset (ℝ² × ℝ²)) (g : ℝ² × ℝ² → ℝ)
    (o : ℝ²) (X Y : ℝ² → ℝ) (ho : Y o=0)
    (hd : ∀ p q, dist p q^2=(X p-X q)^2+(Y p-Y q)^2)
    (he : ∀ w : ℝ² → ℝ², ∑ e ∈ E, g e * ⟪e.1-e.2,w e.1-w e.2⟫_ℝ = 0)
    (hr : ∀ e ∈ E, dist e.1 e.2^2 =
      if g e < 0 then (dist e.1 o+dist e.2 o)^2 else (dist e.1 o-dist e.2 o)^2)
    (w : ℝ² → ℝ²) :
    ∑ e ∈ E.filter (fun e => Y e.1=0 ∧ Y e.2=0),
      g e * ⟪e.1-e.2,w e.1-w e.2⟫_ℝ = 0 := by
  let v (p) := if Y p=0 then w p-w o else 0
  rw [Finset.sum_filter]
  refine Eq.trans ?_ (he v)
  apply Finset.sum_congr rfl
  intro e hm
  split
  next h => simp [v,h.1,h.2,sub_sub_sub_cancel_right]
  next h =>
    have hh := hr _ hm
    have hu : v e.1=0 := by
      by_cases hp : Y e.1=0
      · have heo : e.1=o := by
          by_contra ht
          apply h
          refine ⟨hp,radial_neighbour X Y ho hd ?_ hp ht⟩
          split at hh <;> tauto
        simp [v,heo]
      · simp [v,hp]
    have hv : v e.2=0 := by
      by_cases hp : Y e.2=0
      · have heo : e.2=o := by
          by_contra ht
          apply h
          refine ⟨radial_neighbour X Y ho hd ?_ hp ht,hp⟩
          rw [dist_comm]
          split at hh
          · right; rw [hh]; ring
          · left; rw [hh]; ring
        simp [v,heo]
      · simp [v,hp]
    rw [hu,hv,sub_zero,inner_zero_right,mul_zero]

set_option maxHeartbeats 1300000 in
theorem no_radial_centre (A S : Finset ℝ²)
    (hs : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → 1 ≤ dist i j)
    (htri : ¬ ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A,
      dist p q=1 ∧ dist q r=1 ∧ dist p r=1)
    (hD : 1 < diam (A : Set ℝ²)) (hsub : S ⊆ A)
    (E : Finset (ℝ² × ℝ²)) (g : ℝ² × ℝ² → ℝ) (hne : E.Nonempty)
    (hv : ∀ p, p ∈ S ↔ ∃ e ∈ E, e.1=p ∨ e.2=p)
    (hnor : ∀ e ∈ E, (e.2,e.1) ∉ E)
    (h : ∀ e ∈ E, (0 < g e ∧ dist e.1 e.2=1) ∨ (g e < 0 ∧ dist e.1 e.2=diam (A : Set ℝ²)))
    (he : ∀ w : ℝ² → ℝ², ∑ e ∈ E, g e * ⟪e.1-e.2,w e.1-w e.2⟫_ℝ = 0)
    (hlock : ∀ v : ℝ² → ℝ²,
      (∀ p ∈ A, ∀ q ∈ A, dist p q=1 → 0 ≤ ⟪p-q,v p-v q⟫_ℝ) →
      (∀ p ∈ A, ∀ q ∈ A, dist p q=diam (A : Set ℝ²) → ⟪p-q,v p-v q⟫_ℝ ≤ 0) →
      ∀ p ∈ S, ∀ q ∈ S, p ≠ q → v p=v q → ∀ r ∈ S, v r=v p)
    (o : ℝ²) (hr : ∀ e ∈ E, dist e.1 e.2^2 =
      if g e < 0 then (dist e.1 o+dist e.2 o)^2 else (dist e.1 o-dist e.2 o)^2) :
    False := by
  classical
  let D := diam (A : Set ℝ²)
  obtain ⟨z,hz,hz'⟩ :=
    equilibrium_diameter E g hne (fun e hm => (h e hm).imp_right And.left) he
  let a := z.1
  let b := z.2
  have hneg (e) (hm : e ∈ E) (hg : g e < 0) : dist e.1 e.2=D :=
    ((h e hm).resolve_left (fun ht => ht.1.not_ge hg.le)).2
  have heA (e) (hm : e ∈ E) : e.1 ∈ A ∧ e.2 ∈ A :=
    ⟨hsub ((hv _).mpr ⟨e,hm,.inl rfl⟩),hsub ((hv _).mpr ⟨e,hm,.inr rfl⟩)⟩
  have hp : 0 < D := lt_trans zero_lt_one hD
  have hab : dist a b=D := hneg _ hz hz'
  obtain ⟨X,Y,_,_,hxa,hxb,hya,hyb,_,_,_,hd⟩ := axis_coordinates a b D hab hp
  have hh : D^2=(dist z.1 o+dist z.2 o)^2 := by
    have := hr z hz
    rwa [hneg _ hz hz',if_pos hz'] at this
  have ho : Y o=0 := radial_centre hp X Y hxa hxb hya hyb hd hh
  let F := E.filter (fun e => Y e.1=0 ∧ Y e.2=0)
  let T := S.filter fun p => ∃ e ∈ F, e.1=p ∨ e.2=p
  have hfE : F ⊆ E := Finset.filter_subset _ _
  have htS : T ⊆ S := Finset.filter_subset _ _
  have ht (p) : p ∈ T ↔ ∃ e ∈ F, e.1=p ∨ e.2=p := by
    refine ⟨fun h => (Finset.mem_filter.mp h).2,?_⟩
    rintro ⟨e,hm,hq⟩
    exact Finset.mem_filter.mpr ⟨(hv _).mpr ⟨e,hfE hm,hq⟩,e,hm,hq⟩
  have hne' : F.Nonempty := ⟨z,Finset.mem_filter.mpr ⟨hz,hya,hyb⟩⟩
  have hfe := restricted_balance E g o X Y ho hd he hr
  have hft (v) (hu : ∀ p ∈ A, ∀ q ∈ A, dist p q=1 → 0 ≤ ⟪p-q,v p-v q⟫_ℝ)
      (hd : ∀ p ∈ A, ∀ q ∈ A, dist p q=diam (A : Set ℝ²) → ⟪p-q,v p-v q⟫_ℝ ≤ 0)
      (p) (hp : p ∈ T) (q) (hq : q ∈ T) (hne : p ≠ q) (hv : v p=v q) (r) (hr : r ∈ T) :=
    hlock v hu hd p (htS hp) q (htS hq) hne hv r (htS hr)
  obtain ⟨e,he',f,hf',hef,hge,hgf⟩ := two_diameters A T hs htri hD (htS.trans hsub)
    F g hne' ht (fun i hi => h i (hfE hi)) hfe hft
  have hbd := (axis_lens A a b D (heA z hz).1 (heA z hz).2 hp
    (fun p hp q hq => dist_le_diam_of_mem A.finite_toSet.isBounded hp hq)
    X Y hxa hxb hya hyb hd).1
  have hpair (e) (hm : e ∈ F) (hg : g e < 0) : e=(a,b) ∨ e=(b,a) := by
    obtain ⟨hm',h₁,h₂⟩ := Finset.mem_filter.mp hm
    have he := hneg e hm' hg
    have hh := hd e.1 e.2
    rw [he,h₁,h₂] at hh
    obtain ⟨h₃,h₄,h₅,h₆⟩ := hbd e.1 (heA e hm').1
    obtain ⟨h₇,h₈,h₉,h₁₀⟩ := hbd e.2 (heA e hm').2
    have hu : (D+X e.1-X e.2)*(D+X e.2-X e.1)=0 := by linarith
    rcases mul_eq_zero.mp hu with h|h
    · exact .inl (Prod.ext (by by_contra he; linarith [h₅ he]) (by by_contra he; linarith [h₁₀ he]))
    · exact .inr (Prod.ext (by by_contra he; linarith [h₆ he]) (by by_contra he; linarith [h₉ he]))
  rcases hpair e he' hge with rfl|rfl <;> rcases hpair f hf' hgf with rfl|rfl
  · exact hef rfl
  · exact hnor _ (hfE he') (hfE hf')
  · exact hnor _ (hfE he') (hfE hf')
  · exact hef rfl

set_option maxHeartbeats 1300000 in
theorem support_overlap (A : Finset ℝ²)
    (hs : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → 1 ≤ dist i j)
    (htri : ¬∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, dist p q=1 ∧ dist q r=1 ∧ dist p r=1)
    (hD : 1 < diam (A : Set ℝ²))
    (S T : Finset ℝ²) (hS : S ⊆ A) (hT : T ⊆ A)
    (E F : Finset (ℝ² × ℝ²)) (g h : ℝ² × ℝ² → ℝ)
    (hE : E.Nonempty) (hF : F.Nonempty)
    (hv : ∀ p, p ∈ S ↔ ∃ e ∈ E, e.1=p ∨ e.2=p)
    (hu : ∀ p, p ∈ T ↔ ∃ e ∈ F, e.1=p ∨ e.2=p)
    (he : ∀ e ∈ E, (e.2,e.1) ∉ E) (hf : ∀ e ∈ F, (e.2,e.1) ∉ F)
    (hg : ∀ e ∈ E, (0 < g e ∧ dist e.1 e.2=1) ∨ (g e < 0 ∧ dist e.1 e.2=diam (A : Set ℝ²)))
    (hh : ∀ e ∈ F, (0 < h e ∧ dist e.1 e.2=1) ∨ (h e < 0 ∧ dist e.1 e.2=diam (A : Set ℝ²)))
    (heg : ∀ w : ℝ² → ℝ², ∑ e ∈ E, g e * ⟪e.1-e.2,w e.1-w e.2⟫_ℝ = 0)
    (heh : ∀ w : ℝ² → ℝ², ∑ e ∈ F, h e * ⟪e.1-e.2,w e.1-w e.2⟫_ℝ = 0)
    (hpg : ∀ w : ℝ² → ℝ², 0 ≤ ∑ e ∈ E, g e * ‖w e.1-w e.2‖^2)
    (hph : ∀ w : ℝ² → ℝ², 0 ≤ ∑ e ∈ F, h e * ‖w e.1-w e.2‖^2)
    (hlockS : ∀ v : ℝ² → ℝ²,
      (∀ p ∈ A, ∀ q ∈ A, dist p q=1 → 0 ≤ ⟪p-q,v p-v q⟫_ℝ) →
      (∀ p ∈ A, ∀ q ∈ A, dist p q=diam (A : Set ℝ²) → ⟪p-q,v p-v q⟫_ℝ ≤ 0) →
      ∀ p ∈ S, ∀ q ∈ S, p ≠ q → v p=v q → ∀ r ∈ S, v r=v p)
    (hlockT : ∀ v : ℝ² → ℝ²,
      (∀ p ∈ A, ∀ q ∈ A, dist p q=1 → 0 ≤ ⟪p-q,v p-v q⟫_ℝ) →
      (∀ p ∈ A, ∀ q ∈ A, dist p q=diam (A : Set ℝ²) → ⟪p-q,v p-v q⟫_ℝ ≤ 0) →
      ∀ p ∈ T, ∀ q ∈ T, p ≠ q → v p=v q → ∀ r ∈ T, v r=v p) :
    ∀ o : ℝ², ∃ p ∈ S, p ∈ T ∧ p ≠ o := by
  intro o
  by_contra hn
  have hdis (p) (hp : p ∈ S) (ho : p ≠ o) : p ∉ T := fun ht => hn ⟨p,hp,ht,ho⟩
  have hsm (e) (hm : e ∈ E) : e.1 ∈ S ∧ e.2 ∈ S :=
    ⟨(hv _).mpr ⟨e,hm,.inl rfl⟩,(hv _).mpr ⟨e,hm,.inr rfl⟩⟩
  have htm (e) (hm : e ∈ F) : e.1 ∈ T ∧ e.2 ∈ T :=
    ⟨(hu _).mpr ⟨e,hm,.inl rfl⟩,(hu _).mpr ⟨e,hm,.inr rfl⟩⟩
  obtain ⟨z,hz,hzneg,_,_⟩ := not_a_star A T hs htri hD hT F h hF hu hf hh heh hph hlockT o
  have hzd := ((hh z hz).resolve_left (fun h => h.1.not_ge hzneg.le)).2
  let R (p q : ℝ²) := ((p,q) ∈ F ∧ 0 < h (p,q)) ∨
    ((p,q) ∈ E ∧ 0 < g (p,q) ∧ p ≠ o ∧ q ≠ o)
  have hc : Relation.EqvGen R z.1 z.2 :=
    linked_tension F h hph R (fun i hi h => Or.inl ⟨hi,h⟩) z hz hzneg
  have hr (p q) (hpq : R p q) : p ∈ A ∧ q ∈ A ∧ dist p q=1 := by
    rcases hpq with ⟨hm,hp⟩|⟨hm,hp,_,_⟩
    · exact ⟨hT (htm _ hm).1,hT (htm _ hm).2,
        ((hh _ hm).resolve_right (fun h => h.1.not_ge hp.le)).2⟩
    · exact ⟨hS (hsm _ hm).1,hS (hsm _ hm).2,
        ((hg _ hm).resolve_right (fun h => h.1.not_ge hp.le)).2⟩
  have hiso (p q) (hpq : R p q) : (p ∈ T)=(q ∈ T) := by
    apply propext
    rcases hpq with ⟨hm,_⟩|⟨hm,_,h₁,h₂⟩
    · exact iff_of_true (htm _ hm).1 (htm _ hm).2
    · exact iff_of_false (hdis p (hsm _ hm).1 h₁) (hdis q (hsm _ hm).2 h₂)
  have hgap (p) (hp : p ∈ S) (ho : p ≠ o) : ¬Relation.EqvGen R p z.1 := by
    intro he
    have := equal_on_component (fun p => p ∈ T) hiso he
    exact hdis _ hp ho (this.symm ▸ (htm _ hz).1)
  obtain ⟨B,hB,hcross⟩ := diameter_cut A _ hD rfl hs R hr z.1 z.2
    (hT (htm _ hz).1) (hT (htm _ hz).2) hzd hc
  apply no_radial_centre A S hs htri hD hS E g hE hv he hg heg hlockS o
  apply radial_equality E g o B (fun e hm => (hg e hm).imp And.left And.left) heg hpg
  · intro e hm hge h₁ h₂
    exact hB _ _ (.inr ⟨hm,hge,h₁,h₂⟩)
  · intro e hm hge h₁ h₂
    have hd := ((hg e hm).resolve_left (fun h => h.1.not_ge hge.le)).2
    obtain ⟨ha,hb⟩ := hsm _ hm
    exact hcross _ (hS ha) _ (hS hb) hd (hgap _ ha h₁) (hgap _ hb h₂)

theorem same_spin {a b : ℝ²} (hne : a ≠ b) {t r : ℝ} {u w : ℝ²}
    {J : ℝ² → ℝ²} (hi : Function.Injective J)
    (ha : u + t • J a = w+r • J a) (hb : u+t • J b=w+r • J b) :
    t=r ∧ u=w := by
  have he : (t-r) • (J a-J b)=0 := by
    rw [sub_smul,smul_sub,smul_sub]
    rw [show t • J a - t • J b - (r • J a - r • J b) =
      (u+t • J a)-(w+r • J a)-((u+t • J b)-(w+r • J b)) by abel,
      ha,hb,sub_self,sub_self,sub_self]
  have ht := sub_eq_zero.mp ((smul_eq_zero.mp he).resolve_right
    (sub_ne_zero.mpr (mt (@hi a b) hne)))
  rw [ht] at ha
  exact ⟨ht,add_right_cancel ha⟩

set_option maxHeartbeats 1800000 in
theorem solid_active_set (A : Finset ℝ²) (D : ℝ) (hD : 1 < D) (hΔ : diam (A : Set ℝ²)=D)
    (hs : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → 1 ≤ dist i j)
    (htri : ¬∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, dist p q=1 ∧ dist q r=1 ∧ dist p r=1)
    (hflat : ∀ᶠ h : A → ℝ² in 𝓝 0,
        (∀ i j : A, dist i.val j.val=1 → 1 ≤ dist (i.val+h i) (j.val+h j)) →
        (∀ i j : A, dist i.val j.val=D → dist (i.val+h i) (j.val+h j) ≤ D) →
        ∀ i j : A, dist i.val j.val=1 ∨ dist i.val j.val=D →
          dist (i.val+h i) (j.val+h j)=dist i.val j.val)
    (e) (he : e ∈ A ×ˢ A) (heD : dist e.1 e.2=D)
    (v : ℝ² → ℝ²)
    (hunit : ∀ p ∈ A, ∀ q ∈ A, dist p q=1 → 0 ≤ ⟪p-q,v p-v q⟫_ℝ)
    (hdiam : ∀ p ∈ A, ∀ q ∈ A, dist p q=D → ⟪p-q,v p-v q⟫_ℝ ≤ 0) :
    ∃ (t : ℝ) (u : ℝ²), ∀ p ∈ A,
      (∃ q ∈ A, dist p q=1 ∨ dist p q=D) →
      v p=u+t • (WithLp.toLp 2 ![-p 1,p 0] : ℝ²) := by
  obtain ⟨E,g,S,_,hs₁,_,hS,hv,_,he',hg,heg,hpg,hgs⟩ :=
    rigid_covers D hD hΔ hs hflat e he (.inr heD)
  obtain ⟨t,u,ht⟩ := hgs v hunit hdiam
  have htE : E.Nonempty := by
    obtain ⟨i,hi,_⟩ := (hv _).mp hs₁
    exact ⟨i,hi⟩
  let J := fun p : ℝ² => (WithLp.toLp 2 ![-p 1,p 0] : ℝ²)
  have hi : Function.Injective J := by
    intro p q hh
    have h₀ : -p 1= -q 1 := congrArg (fun z : ℝ² => z 0) hh
    have h₁ : p 0=q 0 := congrArg (fun z : ℝ² => z 1) hh
    ext i
    fin_cases i
    · exact h₁
    · exact neg_injective h₀
  refine ⟨t,u,?_⟩
  rintro p hp ⟨q,hq,hpq⟩
  obtain ⟨F,h,T,_,hpT,_,hT,hu,_,hf',hh,heh,hph,hhs⟩ :=
    rigid_covers D hD hΔ hs hflat (p,q) (Finset.mem_product.mpr ⟨hp,hq⟩) hpq
  have htF : F.Nonempty := by
    obtain ⟨i,hi,_⟩ := (hu p).mp hpT
    exact ⟨i,hi⟩
  have hoverlap : ∀ o : ℝ², ∃ a ∈ S, a ∈ T ∧ a ≠ o := by
    subst D
    apply support_overlap A hs htri hD S T hS hT E F g h htE htF hv hu he' hf' hg hh heg heh hpg hph
    · intro w hw hd
      obtain ⟨t,u,hh⟩ := hgs w hw hd
      apply rotation_locks E S hv w t u
      intro i hi
      exact ⟨hh i.1 ((hv _).mpr ⟨i,hi,.inl rfl⟩),hh i.2 ((hv _).mpr ⟨i,hi,.inr rfl⟩)⟩
    · intro w hw hd
      obtain ⟨t,u,hh⟩ := hhs w hw hd
      apply rotation_locks F T hu w t u
      intro i hi
      exact ⟨hh i.1 ((hu _).mpr ⟨i,hi,.inl rfl⟩),hh i.2 ((hu _).mpr ⟨i,hi,.inr rfl⟩)⟩
  obtain ⟨a,ha,ha',_⟩ := hoverlap 0
  obtain ⟨b,hb,hb',hne⟩ := hoverlap a
  obtain ⟨r,w,hr⟩ := hhs v hunit hdiam
  obtain ⟨ht',hu'⟩ := same_spin (a:=b) (b:=a) (t:=t) (r:=r) (u:=u) (w:=w) hne hi
    ((ht b hb).symm.trans (hr b hb')) ((ht a ha).symm.trans (hr a ha'))
  rw [ht',hu']
  exact hr p hpT

open MeasureTheory
open scoped ENNReal

theorem fixed_bar_pair (S : Finset ℝ²) (v : ℝ² → ℝ²)
    (h : ∃ (t : ℝ) (u : ℝ²), ∀ p ∈ S, v p=u+t • (WithLp.toLp 2 ![-p 1,p 0] : ℝ²)) :
    ∀ p ∈ S, ∀ q ∈ S, p ≠ q → v p=v q → ∀ r ∈ S, v r=v p := by
  obtain ⟨t,u,ht⟩ := h
  obtain ⟨J,hJ,hsub,ho,_,_⟩ := quarter_turn
  have hh (p) (hp : p ∈ S) : v p=u+t • J p := by rw [hJ,ht p hp]
  intro p hp q hq hne he r hr
  rw [hh _ hp,hh _ hq,add_right_inj] at he
  have hz : t • J (p-q)=0 := by rw [← hsub,smul_sub,he,sub_self]
  have hn : J (p-q) ≠ 0 := by
    intro ht
    have hu := ho (p-q) (p-q)
    rw [ht,inner_zero_left,real_inner_self_eq_norm_sq] at hu
    exact (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))).ne hu
  have ht := (smul_eq_zero.mp hz).resolve_right hn
  rw [hh _ hr,hh _ hp,ht,zero_smul,zero_smul]

set_option maxHeartbeats 1300000 in
theorem pinned_count (A S : Finset ℝ²) (D : ℝ) (hd : 1 < D)
    (E : Finset (ℝ² × ℝ²)) (g : ℝ² × ℝ² → ℝ)
    (he : E ⊆ A ×ˢ A) (hnor : ∀ e ∈ E, (e.2,e.1) ∉ E)
    (h : ∀ e ∈ E, (0 < g e ∧ dist e.1 e.2=1) ∨ (g e < 0 ∧ dist e.1 e.2=D))
    (heq : ∀ w : ℝ² → ℝ², ∑ e ∈ E, g e * ⟪e.1-e.2,w e.1-w e.2⟫_ℝ = 0)
    (hlock : ∀ v : ℝ² → ℝ²,
      (∀ p ∈ A, ∀ q ∈ A, dist p q=1 → ⟪p-q,v p-v q⟫_ℝ = 0) →
      (∀ p ∈ A, ∀ q ∈ A, dist p q=D → ⟪p-q,v p-v q⟫_ℝ = 0) →
      ∀ p ∈ S, ∀ q ∈ S, p ≠ q → v p=v q → ∀ r ∈ S, v r=v p)
    (W : Finset ℝ²) (hw : W ⊆ S) (hhit : ∃ p ∈ W, ∃ e ∈ E, e.1=p ∨ e.2=p)
    (hpin : ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ a ∉ W ∧ b ∉ W) :
    4*W.card+2 ≤ ((A ×ˢ A).filter fun z =>
      (dist z.1 z.2=1 ∨ dist z.1 z.2=D) ∧ (z.1 ∈ W ∨ z.2 ∈ W)).card := by
  classical
  let B := (A ×ˢ A).filter fun z =>
    (dist z.1 z.2=1 ∨ dist z.1 z.2=D) ∧ (z.1 ∈ W ∨ z.2 ∈ W)
  obtain ⟨p,hp,e,hm,hit⟩ := hhit
  have heB : e ∈ B := by
    refine Finset.mem_filter.mpr ⟨he hm,(h _ hm).imp And.right And.right,?_⟩
    rcases hit with h1|h2
    · exact .inl (h1.symm ▸ hp)
    · exact .inr (h2.symm ▸ hp)
  have hr (z) (hz : z ∈ B) : z.swap ∈ B := by
    obtain ⟨h₁,h₂,h₃⟩ := Finset.mem_filter.mp hz
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp h₁
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb,ha⟩,
      by change dist z.2 z.1=1 ∨ dist z.2 z.1=D; rwa [dist_comm],h₃.symm⟩
  have hn (z) (hz : z ∈ B) : z.1 ≠ z.2 := by
    have := (Finset.mem_filter.mp hz).2.1
    intro ht
    rw [ht,dist_self] at this
    rcases this with hh|hh <;> linarith
  apply symmetric_capacity W B hr hn e heB
  intro v hz ht
  let d (z : ℝ² × ℝ²) := ⟪z.1-z.2,v z.1-v z.2⟫_ℝ
  have hbar (z) (hzA : z ∈ A ×ˢ A) (hactive : dist z.1 z.2=1 ∨ dist z.1 z.2=D)
      (hne : z ≠ e) (hne' : z ≠ e.swap) : d z=0 := by
    by_cases hwz : z.1 ∈ W ∨ z.2 ∈ W
    · exact ht z (Finset.mem_filter.mpr ⟨hzA,hactive,hwz⟩) hne hne'
    · push Not at hwz
      simp [d,hz _ hwz.1,hz _ hwz.2]
  have hmain : d e=0 := by
    have he' : (∑ z ∈ E, g z*d z)=0 := heq v
    rw [Finset.sum_eq_single_of_mem e hm] at he'
    · have hgne : g e ≠ 0 := (h _ hm).elim (fun h => h.1.ne') (fun h => h.1.ne)
      exact (mul_eq_zero.mp he').resolve_left hgne
    · intro z hz hne
      have hh : z ≠ e.swap := by
        intro he'
        rw [he'] at hz
        exact hnor _ hm hz
      rw [hbar _ (he hz) ((h z hz).imp And.right And.right) hne hh,mul_zero]
  have hall (p) (hp : p ∈ A) (q) (hq : q ∈ A) (hc : dist p q=1 ∨ dist p q=D) :
      ⟪p-q,v p-v q⟫_ℝ=0 := by
    change d (p,q)=0
    by_cases hh : (p,q)=e
    · rwa [hh]
    by_cases hg : (p,q)=e.swap
    · rw [hg]
      change ⟪e.2-e.1,v e.2-v e.1⟫_ℝ=0
      rw [← neg_sub e.1 e.2,← neg_sub (v e.1) (v e.2),inner_neg_left,inner_neg_right,neg_neg]
      exact hmain
    exact hbar (p,q) (Finset.mem_product.mpr ⟨hp,hq⟩) hc hh hg
  obtain ⟨a,ha,b,hb,hab,ha',hb'⟩ := hpin
  have hf := hlock v (fun p hp q hq h => hall p hp q hq (.inl h))
    (fun p hp q hq h => hall p hp q hq (.inr h)) a ha b hb hab
    (by rw [hz a ha',hz b hb'])
  exact fun p hp => (hf _ (hw hp)).trans (hz _ ha')

theorem support_count (A S : Finset ℝ²) (D : ℝ) (hd : 1 < D)
    (E : Finset (ℝ² × ℝ²)) (g : ℝ² × ℝ² → ℝ)
    (hS : ∀ e ∈ E, e.1 ∈ S ∧ e.2 ∈ S)
    (he : E ⊆ A ×ˢ A) (hnor : ∀ e ∈ E, (e.2,e.1) ∉ E)
    (h : ∀ e ∈ E, (0 < g e ∧ dist e.1 e.2=1) ∨ (g e < 0 ∧ dist e.1 e.2=D))
    (heq : ∀ w : ℝ² → ℝ², ∑ e ∈ E, g e * ⟪e.1-e.2,w e.1-w e.2⟫_ℝ = 0)
    (hlock : ∀ v : ℝ² → ℝ²,
      (∀ p ∈ A, ∀ q ∈ A, dist p q=1 → ⟪p-q,v p-v q⟫_ℝ = 0) →
      (∀ p ∈ A, ∀ q ∈ A, dist p q=D → ⟪p-q,v p-v q⟫_ℝ = 0) →
      ∀ p ∈ S, ∀ q ∈ S, p ≠ q → v p=v q → ∀ r ∈ S, v r=v p)
    (hpair : ∃ e ∈ E, ∃ f ∈ E, g e<0 ∧ g f<0 ∧
        e.1 ≠ f.1 ∧ e.2 ≠ f.1) :
    4*S.card ≤ ((A ×ˢ A).filter fun z =>
      (dist z.1 z.2=1 ∨ dist z.1 z.2=D) ∧ (z.1 ∈ S ∨ z.2 ∈ S)).card+4 := by
  classical
  obtain ⟨e,he',f,hf,hg,_,h₁,h₃⟩ := hpair
  have heD := ((h e he').resolve_left (fun h => h.1.not_ge hg.le)).2
  have hne : e.1 ≠ e.2 := by intro hh; rw [hh,dist_self] at heD; linarith
  let W := S \ {e.1,e.2}
  have hw : W ⊆ S := Finset.sdiff_subset
  have hfw : f.1 ∈ W := by
    exact Finset.mem_sdiff.mpr ⟨(hS _ hf).1,by simp [h₁.symm,h₃.symm]⟩
  have hh : ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ a ∉ W ∧ b ∉ W :=
    ⟨e.1,(hS _ he').1,e.2,(hS _ he').2,hne,by simp [W],by simp [W]⟩
  let B (T : Finset ℝ²) := (A ×ˢ A).filter fun z =>
    (dist z.1 z.2=1 ∨ dist z.1 z.2=D) ∧ (z.1 ∈ T ∨ z.2 ∈ T)
  have hc : 4*W.card+2 ≤ (B W).card :=
    pinned_count A S D hd E g he hnor h heq hlock W hw ⟨f.1,hfw,f,hf,.inl rfl⟩ hh
  have hcard : W.card+2=S.card := by
    have hu : ({e.1,e.2}:Finset ℝ²) ⊆ S := by
      intro p hp
      simp only [Finset.mem_insert,Finset.mem_singleton] at hp
      rcases hp with rfl|rfl
      · exact (hS _ he').1
      · exact (hS _ he').2
    simpa [hne,W] using Finset.card_sdiff_add_card_eq_card hu
  have hu : B W ∪ {e,e.swap} ⊆ B S := by
    intro z hz
    rcases Finset.mem_union.mp hz with h'|h'
    · obtain ⟨hm,ha,hb⟩ := Finset.mem_filter.mp h'
      exact Finset.mem_filter.mpr ⟨hm,ha,hb.imp (fun h => hw h) (fun h => hw h)⟩
    · simp only [Finset.mem_insert,Finset.mem_singleton] at h'
      rcases h' with heqz|heqz <;> subst z
      · exact Finset.mem_filter.mpr ⟨he he',.inr heD,.inl (hS e he').1⟩
      · have ht := Finset.mem_product.mp (he he')
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ht.2,ht.1⟩,
          .inr ((dist_comm _ _).trans heD),.inl (hS _ he').2⟩
  have hd' : Disjoint (B W) {e,e.swap} := by
    rw [Finset.disjoint_left]
    intro z hz ht
    have h' := (Finset.mem_filter.mp hz).2.2
    simp only [Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with hlz|hlz <;> subst z <;> simp [W] at h'
  have ht := Finset.card_le_card hu
  have hdiff : e ≠ e.swap := fun h => hne (congrArg Prod.fst h)
  rw [Finset.card_union_of_disjoint hd',Finset.card_pair hdiff] at ht
  change 4*S.card ≤ (B S).card+4
  omega

theorem locked_connections (S : Finset ℝ²) (D : ℝ) (hd : 1 < D)
    (hlock : ∀ v : ℝ² → ℝ²,
      (∀ p ∈ S, ∀ q ∈ S, dist p q=1 → 0 ≤ ⟪p-q,v p-v q⟫_ℝ) →
      (∀ p ∈ S, ∀ q ∈ S, dist p q=D → ⟪p-q,v p-v q⟫_ℝ ≤ 0) →
      ∃ (t : ℝ) (u : ℝ²), ∀ p ∈ S, v p=u+t • (WithLp.toLp 2 ![-p 1,p 0] : ℝ²))
    (hinc : ∀ p ∈ S, ∃ q ∈ S, dist p q=1 ∨ dist p q=D)
    (hc : ∀ p ∈ S, ∀ q ∈ S, dist p q=D →
      Relation.EqvGen (fun x y => x ∈ S ∧ y ∈ S ∧ dist x y=1) p q) :
    ∀ p ∈ S, ∀ q ∈ S,
      Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ dist x y=1) p q := by
  classical
  let R (x y) := x ∈ S ∧ y ∈ S ∧ dist x y=1
  have hh (p q) (hr : Relation.EqvGen R p q) : Relation.ReflTransGen R p q := by
    suffices h : Relation.ReflTransGen R p q ∧ Relation.ReflTransGen R q p from h.1
    induction hr with
    | rel i j h => exact ⟨.single h,.single ⟨h.2.1,h.1,(dist_comm _ _).trans h.2.2⟩⟩
    | refl i => exact ⟨.refl,.refl⟩
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ h₁ h₂ => exact ⟨h₁.1.trans h₂.1,h₂.2.trans h₁.2⟩
  intro p hp q hq
  obtain ⟨z,hz,hz'⟩ := hinc p hp
  have hn : p ≠ z := by
    intro he
    rw [he,dist_self] at hz'
    rcases hz' with h|h <;> linarith
  let v (i) := if Relation.EqvGen R p i then (0:ℝ²) else p-z
  have he (i j) (h : Relation.EqvGen R i j) : v i=v j := by
    have hh : Relation.EqvGen R p i ↔ Relation.EqvGen R p j :=
      ⟨fun h' => .trans _ _ _ h' h,fun h' => .trans _ _ _ h' (.symm _ _ h)⟩
    simp [v,hh]
  have hbar := hlock v (fun i hi j hj h => by
    rw [he i j (.rel _ _ ⟨hi,hj,h⟩),sub_self,inner_zero_right])
    (fun i hi j hj h => by rw [he i j (hc i hi j hj h),sub_self,inner_zero_right])
  have hv := fixed_bar_pair S v hbar p hp z hz hn
    (he p z (hz'.elim (fun h => .rel _ _ ⟨hp,hz,h⟩) (hc p hp z hz))) q hq
  apply hh
  by_contra hb
  have h₁ : v p=0 := if_pos (.refl _)
  have h₂ : v q=p-z := if_neg hb
  exact hn (sub_eq_zero.mp (h₂.symm.trans (hv.trans h₁)))

theorem incident_set (A S : Finset ℝ²) (D : ℝ)
    (hS : ∀ p, p ∈ S ↔ p ∈ A ∧ ∃ q ∈ A, dist p q=1 ∨ dist p q=D) :
    (S ⊆ A) ∧ (∀ p ∈ S, ∃ q ∈ S, dist p q=1 ∨ dist p q=D) ∧
    (∀ p ∈ A, ∀ q ∈ A, dist p q=1 ∨ dist p q=D → p ∈ S ∧ q ∈ S) ∧
    (∀ p ∈ A, p ∉ S → ∀ q ∈ A, p ≠ q → dist p q ≠ 1 ∧ dist p q ≠ D) := by
  have hh (p) (hp : p ∈ A) (q) (hq : q ∈ A) (h : dist p q=1 ∨ dist p q=D) :
      p ∈ S ∧ q ∈ S :=
    ⟨(hS _).mpr ⟨hp,q,hq,h⟩,(hS _).mpr ⟨hq,p,hp,by rwa [dist_comm]⟩⟩
  refine ⟨fun p hp => ((hS _).mp hp).1,?_,hh,?_⟩
  · intro p hp
    obtain ⟨hp',q,hq,h⟩ := (hS _).mp hp
    exact ⟨q,(hh _ hp' _ hq h).2,h⟩
  · intro p hp hn q hq _
    exact ⟨fun h => hn (hh _ hp _ hq (.inl h)).1,fun h => hn (hh _ hp _ hq (.inr h)).1⟩

set_option maxHeartbeats 1900000 in
theorem active_certificate (A S : Finset ℝ²) (hne : A.Nonempty)
    (D : ℝ) (hD : 1 < D) (hΔ : diam (A : Set ℝ²)=D)
    (hs : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → 1 ≤ dist i j)
    (htri : ¬∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, dist p q=1 ∧ dist q r=1 ∧ dist p r=1)
    (hflat : ∀ᶠ h : A → ℝ² in 𝓝 0,
        (∀ i j : A, dist i.val j.val=1 → 1 ≤ dist (i.val+h i) (j.val+h j)) →
        (∀ i j : A, dist i.val j.val=D → dist (i.val+h i) (j.val+h j) ≤ D) →
        ∀ i j : A, dist i.val j.val=1 ∨ dist i.val j.val=D →
          dist (i.val+h i) (j.val+h j)=dist i.val j.val)
    (hS : ∀ p, p ∈ S ↔ p ∈ A ∧ ∃ q ∈ A, dist p q=1 ∨ dist p q=D) :
    S ⊆ A ∧ diam (S : Set ℝ²)=D ∧
    (∀ p ∈ S, ∃ q ∈ S, dist p q=1 ∨ dist p q=D) ∧
    (∀ p ∈ S, ∀ q ∈ S,
      Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ dist x y=1) p q) ∧
    (∀ v : ℝ² → ℝ²,
      (∀ p ∈ S, ∀ q ∈ S, dist p q=1 → 0 ≤ ⟪p-q,v p-v q⟫_ℝ) →
      (∀ p ∈ S, ∀ q ∈ S, dist p q=D → ⟪p-q,v p-v q⟫_ℝ ≤ 0) →
      ∃ (t : ℝ) (u : ℝ²), ∀ p ∈ S, v p=u+t • (WithLp.toLp 2 ![-p 1,p 0] : ℝ²)) ∧
    (∀ p : ℝ², ∃ x ∈ S, ∃ y ∈ S, dist x y=D ∧ x ≠ p ∧ y ≠ p) ∧
    (4*S.card ≤ ((S ×ˢ S).filter (fun z => dist z.1 z.2=1)).card+
      ((S ×ˢ S).filter (fun z => dist z.1 z.2=D)).card + 4) ∧
    (∀ p ∈ A, p ∉ S → ∀ q ∈ A, p ≠ q → 1 < dist p q ∧ dist p q < D) := by
  classical
  obtain ⟨hSA,hinc,hactive,hother⟩ := incident_set A S D hS
  have hdiam (p) (hp : p ∈ A) (q) (hq : q ∈ A) : dist p q ≤ D :=
    (dist_le_diam_of_mem A.finite_toSet.isBounded hp hq).trans_eq hΔ
  obtain ⟨x,hx,y,hy,hxy⟩ := finite_diameter_hit A hne
  have hxy' := hxy.trans hΔ
  obtain ⟨hxs,hys⟩ := hactive x hx y hy (.inr hxy')
  have hdS : diam (S : Set ℝ²)=D := by
    refine le_antisymm (diam_le_of_forall_dist_le (by linarith : 0 ≤ D)
      (fun p hp q hq => hdiam p (hSA hp) q (hSA hq))) ?_
    exact hxy'.symm.trans_le (dist_le_diam_of_mem S.finite_toSet.isBounded hxs hys)
  have hlock (v : ℝ² → ℝ²)
      (h₁ : ∀ p ∈ S, ∀ q ∈ S, dist p q=1 → 0 ≤ ⟪p-q,v p-v q⟫_ℝ)
      (h₂ : ∀ p ∈ S, ∀ q ∈ S, dist p q=D → ⟪p-q,v p-v q⟫_ℝ ≤ 0) :
      ∃ (t : ℝ) (u : ℝ²), ∀ p ∈ S, v p=u+t • (WithLp.toLp 2 ![-p 1,p 0] : ℝ²) := by
    obtain ⟨t,u,ht⟩ := solid_active_set A D hD hΔ hs htri hflat (x,y)
      (Finset.mem_product.mpr ⟨hx,hy⟩) hxy' v
      (fun p hp q hq h => h₁ _ (hactive _ hp _ hq (.inl h)).1 _ (hactive _ hp _ hq (.inl h)).2 h)
      (fun p hp q hq h => h₂ _ (hactive _ hp _ hq (.inr h)).1 _ (hactive _ hp _ hq (.inr h)).2 h)
    exact ⟨t,u,fun p hp => ht p (hSA hp) ((hS _).mp hp).2⟩
  let R (p q : ℝ²) := p ∈ S ∧ q ∈ S ∧ dist p q=1
  have hc (p) (hp : p ∈ S) (q) (hq : q ∈ S) (hd : dist p q=D) : Relation.EqvGen R p q := by
    obtain ⟨E,g,_,hz,_,_,_,_,he,_,hg,_,hpos,_⟩ :=
      rigid_covers D hD hΔ hs hflat (p,q) (Finset.mem_product.mpr ⟨hSA hp,hSA hq⟩) (.inr hd)
    have hc' (e) (hm : e ∈ E) (hh : 0 < g e) : R e.1 e.2 := by
      have hd' := ((hg e hm).resolve_right (fun h => h.1.not_ge hh.le)).2
      obtain ⟨ha,hb⟩ := Finset.mem_product.mp (he hm)
      obtain ⟨ha',hb'⟩ := hactive e.1 ha e.2 hb (.inl hd')
      exact ⟨ha',hb',hd'⟩
    have hu (e) (hm : e ∈ E) (hh : dist e.1 e.2=D) : Relation.EqvGen R e.1 e.2 := by
      have hneg : g e < 0 := ((hg e hm).resolve_left (by rintro ⟨_,h⟩; linarith)).1
      exact linked_tension E g hpos R hc' _ hm hneg
    rcases hz with h|h
    · exact hu _ h hd
    · exact .symm _ _ (hu _ h ((dist_comm _ _).trans hd))
  obtain ⟨E,g,T,_,hxt,_,ht,hv,he,hrev,hg,heq,hpos,hrot⟩ :=
    rigid_covers D hD hΔ hs hflat (x,y) (Finset.mem_product.mpr ⟨hx,hy⟩) (.inr hxy')
  have htE : E.Nonempty := by
    obtain ⟨e,hm,_⟩ := (hv _).mp hxt
    exact ⟨e,hm⟩
  have heS (e) (hm : e ∈ E) : e.1 ∈ S ∧ e.2 ∈ S := by
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp (he hm)
    exact hactive _ ha _ hb ((hg e hm).imp And.right And.right)
  have hes : E ⊆ S ×ˢ S := fun _ h => Finset.mem_product.mpr (heS _ h)
  have hn : ∀ p, ∃ e ∈ E, g e < 0 ∧ e.1 ≠ p ∧ e.2 ≠ p := by
    subst D
    apply not_a_star A T hs htri hD ht E g htE hv hrev hg heq hpos
    exact fun v h₁ h₂ => fixed_bar_pair T v (hrot v h₁ h₂)
  have hdg (e) (hm : e ∈ E) (hh : g e < 0) : dist e.1 e.2=D :=
    ((hg e hm).resolve_left (fun h => h.1.not_ge hh.le)).2
  refine ⟨hSA,hdS,hinc,locked_connections S D hD hlock hinc hc,hlock,?_,?_,?_⟩
  · intro p
    obtain ⟨e,hm,h₁,h₂⟩ := hn p
    exact ⟨e.1,(heS e hm).1,e.2,(heS e hm).2,hdg _ hm h₁,h₂⟩
  · obtain ⟨f,hf,hgf,_⟩ := hn x
    obtain ⟨e,hm,hge,h₁,h₂⟩ := hn f.1
    have hh := support_count S S D hD E g heS hes hrev hg heq
      (fun v hu hd => fixed_bar_pair S v (hlock v (fun p hp q hq h => (hu p hp q hq h).ge)
        (fun p hp q hq h => (hd p hp q hq h).le)))
      ⟨e,hm,f,hf,hge,hgf,h₁,h₂⟩
    apply hh.trans
    apply Nat.add_le_add_right
    refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
    intro z hz
    obtain ⟨hm,hz',_⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_union.mpr (hz'.imp (fun h => Finset.mem_filter.mpr ⟨hm,h⟩)
       (fun h => Finset.mem_filter.mpr ⟨hm,h⟩))
  · intro p hp h q hq hpq
    have hh := hother p hp h q hq hpq
    exact ⟨lt_of_le_of_ne (hs _ hp _ hq hpq) hh.1.symm,lt_of_le_of_ne (hdiam _ hp _ hq) hh.2⟩

theorem independent_loose (A S : Finset ℝ²) (D : ℝ)
    (hs : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → 1 ≤ dist i j)
    (hd : ∀ i ∈ A, ∀ j ∈ A, dist i j ≤ D)
    (hfix : ∀ i ∈ A, ∀ j ∈ A, dist i j=1 ∨ dist i j=D → i ∈ S ∧ j ∈ S) :
    ∃ r : ℝ, 0 < r ∧ ∀ f : ℝ² → ℝ², (∀ p ∈ S, f p=p) →
      (∀ p ∈ A, dist (f p) p < r) → ∀ i ∈ A, ∀ j ∈ A, i ≠ j →
        1 ≤ dist (f i) (f j) ∧ dist (f i) (f j) ≤ D ∧
        (dist (f i) (f j)=1 ↔ dist i j=1) ∧ (dist (f i) (f j)=D ↔ dist i j=D) := by
  have hh (i) (hi : i ∈ A) (j) (hj : j ∈ A) :
      ∀ᶠ r in 𝓝[>] (0:ℝ), i ≠ j → dist i j ≠ 1 → dist i j ≠ D →
        1+2*r < dist i j ∧ dist i j+2*r < D := by
    by_cases h : i ≠ j ∧ dist i j ≠ 1 ∧ dist i j ≠ D
    · have h₁ := lt_of_le_of_ne (hs i hi j hj h.1) h.2.1.symm
      have h₂ := lt_of_le_of_ne (hd i hi j hj) h.2.2
      have hpos : 0 < min ((dist i j-1)/2) ((D-dist i j)/2) := lt_min (by linarith) (by linarith)
      filter_upwards [Ioo_mem_nhdsGT hpos] with r hr _ _ _
      obtain ⟨hl,hu⟩ := lt_min_iff.mp hr.2
      constructor <;> linarith
    · exact Eventually.of_forall fun _ h₁ h₂ h₃ => (h ⟨h₁,h₂,h₃⟩).elim
  have hall : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ i ∈ A, ∀ j ∈ A, i ≠ j →
      dist i j ≠ 1 → dist i j ≠ D → 1+2*r < dist i j ∧ dist i j+2*r < D :=
    (Finset.eventually_all A).mpr fun i hi => (Finset.eventually_all A).mpr (hh i hi)
  obtain ⟨r,hr,hpos⟩ := (hall.and (self_mem_nhdsWithin : Set.Ioi (0:ℝ) ∈ 𝓝[>] 0)).exists
  refine ⟨r,hpos,?_⟩
  intro f hS hf i hi j hj hne
  by_cases h : dist i j=1 ∨ dist i j=D
  · obtain ⟨ha,hb⟩ := hfix _ hi _ hj h
    rw [hS _ ha,hS _ hb]
    exact ⟨hs _ hi _ hj hne,hd _ hi _ hj,Iff.rfl,Iff.rfl⟩
  push Not at h
  obtain ⟨hl,hu⟩ := hr _ hi _ hj hne h.1 h.2
  have h₁ := hf _ hi
  have h₂ := hf _ hj
  have ha : 1 < dist (f i) (f j) := by
    have := dist_triangle i (f i) j
    rw [dist_comm i (f i)] at this
    linarith [dist_triangle (f i) (f j) j]
  have hb : dist (f i) (f j) < D := by
    have := dist_triangle i j (f j)
    rw [dist_comm j (f j)] at this
    linarith [dist_triangle (f i) i (f j)]
  exact ⟨ha.le,hb.le,iff_of_false ha.ne' h.1,iff_of_false hb.ne h.2⟩

set_option maxHeartbeats 1300000 in
theorem regular_core (A : Finset ℝ²) (D δ : ℝ)
    (hne : A.Nonempty) (hD : 1 < D) (hδ : 0 < δ)
    (hd : diam (A : Set ℝ²)=D)
    (hs : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → 1 ≤ dist i j)
    (hm : ∀ B : Finset ℝ², B.card=A.card →
      (∀ i ∈ B, ∀ j ∈ B, i ≠ j → 1 ≤ dist i j) → D ≤ diam (B : Set ℝ²))
    (ht : ¬∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, dist p q=1 ∧ dist q r=1 ∧ dist p r=1) :
    ∃ B S : Finset ℝ², B.card=A.card ∧ diam (B : Set ℝ²)=D ∧
      (∀ p ∈ A, ∃ q ∈ B, dist p q < δ) ∧
      (∀ i ∈ B, ∀ j ∈ B, i ≠ j → 1 ≤ dist i j) ∧
      (¬∃ p ∈ B, ∃ q ∈ B, ∃ r ∈ B, dist p q=1 ∧ dist q r=1 ∧ dist p r=1) ∧
      ((B ×ˢ B).filter (fun z => dist z.1 z.2=1)).card ≤
        ((A ×ˢ A).filter (fun z => dist z.1 z.2=1)).card ∧
      ((¬∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, q ≠ r ∧ dist p q=D ∧ dist p r=D) →
       (¬∃ p ∈ B, ∃ q ∈ B, ∃ r ∈ B, q ≠ r ∧ dist p q=D ∧ dist p r=D)) ∧
      S ⊆ B ∧ diam (S : Set ℝ²)=D ∧
      (∀ p ∈ S, ∃ q ∈ S, dist p q=1 ∨ dist p q=D) ∧
      (∀ p ∈ S, ∀ q ∈ S,
        Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ dist x y=1) p q) ∧
      (∀ v : ℝ² → ℝ²,
        (∀ p ∈ S, ∀ q ∈ S, dist p q=1 → 0 ≤ ⟪p-q,v p-v q⟫_ℝ) →
        (∀ p ∈ S, ∀ q ∈ S, dist p q=D → ⟪p-q,v p-v q⟫_ℝ ≤ 0) →
        ∃ (t : ℝ) (u : ℝ²), ∀ p ∈ S, v p=u+t • (WithLp.toLp 2 ![-p 1,p 0] : ℝ²)) ∧
      (∀ p : ℝ², ∃ x ∈ S, ∃ y ∈ S, dist x y=D ∧ x ≠ p ∧ y ≠ p) ∧
      (4*S.card ≤ ((S ×ˢ S).filter (fun z => dist z.1 z.2=1)).card+
        ((S ×ˢ S).filter (fun z => dist z.1 z.2=D)).card + 4) ∧
      (∀ p ∈ B, p ∉ S → ∀ q ∈ B, p ≠ q → 1 < dist p q ∧ dist p q < D) ∧
      (∃ r : ℝ, 0 < r ∧ ∀ f : ℝ² → ℝ², (∀ p ∈ S, f p=p) →
        (∀ p ∈ B, dist (f p) p < r) → ∀ i ∈ B, ∀ j ∈ B, i ≠ j →
          1 ≤ dist (f i) (f j) ∧ dist (f i) (f j) ≤ D ∧
          (dist (f i) (f j)=1 ↔ dist i j=1) ∧ (dist (f i) (f j)=D ↔ dist i j=D)) := by
  classical
  obtain ⟨B,hcard,hD',hnear,hsep,htri,hunit,hmatch,hflat⟩ :=
    regular_configuration A D δ hne hD hδ hd hs hm ht
  let S := B.filter fun p => ∃ q ∈ B, dist p q=1 ∨ dist p q=D
  have hS (p) : p ∈ S ↔ p ∈ B ∧ ∃ q ∈ B, dist p q=1 ∨ dist p q=D := Finset.mem_filter
  have hb : B.Nonempty := Finset.card_pos.mp (hcard.symm ▸ Finset.card_pos.mpr hne)
  obtain ⟨hSB,hDS,hinc,hcon,hbar,hstar,hcount,hother⟩ :=
    active_certificate B S hb D hD hD' hsep htri hflat hS
  have hupper (i) (hi : i ∈ B) (j) (hj : j ∈ B) : dist i j ≤ D :=
    (dist_le_diam_of_mem B.finite_toSet.isBounded hi hj).trans_eq hD'
  exact ⟨B,S,hcard,hD',hnear,hsep,htri,hunit,hmatch,hSB,hDS,hinc,hcon,hbar,hstar,
    hcount,hother,independent_loose B S D hsep hupper (incident_set B S D hS).2.2.1⟩


end RegularPacking

-- Credit: @ddanila. The merged theorem is reproduced with its original proof and definitions.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ad8b4e82fd8a9c8b0bee5552f01b35ebb3592173/proofs/Erdos99.erdos_99.R3.H2.R2.H2.R1.H1.R1.H2.lean

namespace Erdos99Local

open Set Equiv

/-- Sorting distinct real angles and rotating their indices gives
one cyclic orbit. Consecutive indices bound a gap, and the wrap
goes directly from the largest to the smallest angle. -/
theorem angle_order_rotation {D : Type*} [Fintype D]
    (angle : D → ℝ) (distinct : Function.Injective angle) :
    ∃ rotation : Perm D,
      (∀ x y, ∃ n : ℕ, rotation^[n] x = y) ∧
      ∀ x, (angle x < angle (rotation x) ∧
        ∀ y, angle y ∉ Ioo (angle x) (angle (rotation x))) ∨
        (∀ y, angle (rotation x) ≤ angle y ∧ angle y ≤ angle x) := by
  classical
  cases hcard : Fintype.card D with
  | zero =>
    have he := Fintype.card_eq_zero_iff.mp hcard
    exact ⟨1, fun x => isEmptyElim x, fun x => isEmptyElim x⟩
  | succ n =>
    let angles := Finset.univ.image angle
    have hc : angles.card = n + 1 := by
      rw [show angles.card = Fintype.card D from
        (Finset.card_image_of_injective _ distinct).trans Finset.card_univ, hcard]
    let sorted := angles.orderIsoOfFin hc
    let atAngle : D ≃ angles := Equiv.ofBijective
      (fun x => ⟨angle x, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩⟩)
      ⟨fun _ _ h => distinct (congrArg Subtype.val h), by
        intro z
        obtain ⟨x, _, hx⟩ := Finset.mem_image.mp z.property
        exact ⟨x, Subtype.ext hx⟩⟩
    let index := atAngle.trans sorted.symm.toEquiv
    let rot := (index.trans (finRotate (n + 1))).trans index.symm
    have next (x : D) : index (rot x) = finRotate (n + 1) (index x) :=
      index.apply_symm_apply _
    have angleAt (i : Fin (n + 1)) : angle (index.symm i) = (sorted i).val :=
      congrArg Subtype.val (atAngle.apply_symm_apply (sorted i))
    have monotone : StrictMono (fun i => angle (index.symm i)) := by
      intro i j h
      change angle (index.symm i) < angle (index.symm j)
      rw [angleAt, angleAt]
      exact sorted.strictMono h
    refine ⟨rot, ?_, ?_⟩
    · intro x y
      let k := index y - index x
      refine ⟨k.val, index.injective ?_⟩
      have iterate (m : ℕ) : index (rot^[m] x) = (finRotate (n + 1))^[m] (index x) := by
        induction m with
        | zero => rfl
        | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', next, ih]
      rw [iterate, ← finCycle_eq_finRotate_iterate (k := k), finCycle_apply]
      change index x + (index y - index x) = index y
      exact (add_comm (index x) (index y - index x)).trans (sub_add_cancel _ _)
    · intro x
      by_cases last : index x = Fin.last n
      · right
        have hzero : index (rot x) = 0 := by
          apply Fin.ext
          rw [next, coe_finRotate, if_pos last]
          rfl
        intro y
        have hlo := monotone.monotone (show index (rot x) ≤ index y by rw [hzero]; exact Fin.zero_le _)
        have hhi := monotone.monotone (show index y ≤ index x by rw [last]; exact Fin.le_last _)
        simpa only [Equiv.symm_apply_apply] using And.intro hlo hhi
      · left
        have hidx : (index (rot x)).val = (index x).val + 1 := by
          rw [next, coe_finRotate_of_ne_last last]
        have hlt : index x < index (rot x) := by
          rw [Fin.lt_def, hidx]
          omega
        refine ⟨by simpa only [Equiv.symm_apply_apply] using monotone hlt, ?_⟩
        intro y hy
        have h₁ : index x < index y := by
          apply monotone.lt_iff_lt.mp
          simpa only [Equiv.symm_apply_apply] using hy.1
        have h₂ : index y < index (rot x) := by
          apply monotone.lt_iff_lt.mp
          simpa only [Equiv.symm_apply_apply] using hy.2
        rw [Fin.lt_def] at h₁ h₂
        omega

/-- The principal arguments of distinct unit directions are distinct.
They may therefore be used as the input to the cyclic angle ordering. -/
theorem unit_directions_arg_injective {D : Type*} (direction : D → ℂ)
    (distinct : Function.Injective direction) (unit : ∀ x, ‖direction x‖ = 1) :
    Function.Injective (fun x => (direction x).arg) := by
  intro x y h
  have hx := Complex.norm_mul_exp_arg_mul_I (direction x)
  have hy := Complex.norm_mul_exp_arg_mul_I (direction y)
  rw [unit x, Complex.ofReal_one, one_mul] at hx
  rw [unit y, Complex.ofReal_one, one_mul] at hy
  exact distinct (hx.symm.trans ((congrArg (fun θ : ℝ => Complex.exp (θ * Complex.I)) h).trans hy))

/-- The sorted rotation produces a lifted angular gap between each
unit direction and its successor. At the wrap, the upper endpoint is
lifted by a full turn. This also handles a vertex with one direction. -/
theorem unit_direction_rotation_gaps {D : Type*} [Fintype D]
    (direction : D → ℂ) (distinct : Function.Injective direction)
    (unit : ∀ x, ‖direction x‖ = 1) :
    ∃ rotation : Perm D,
      (∀ x y, ∃ n : ℕ, rotation^[n] x = y) ∧
      ∀ x, ∃ lo hi : ℝ, lo < hi ∧
        Complex.exp (lo * Complex.I) = direction x ∧
        Complex.exp (hi * Complex.I) = direction (rotation x) ∧
        ∀ θ ∈ Ioo lo hi, ∀ y, Complex.exp (θ * Complex.I) ≠ direction y := by
  let angle := fun x => (direction x).arg
  have represents (x : D) : Complex.exp (angle x * Complex.I) = direction x := by
    simpa [angle, unit x] using Complex.norm_mul_exp_arg_mul_I (direction x)
  obtain ⟨rot, orbit, ordered⟩ :=
    angle_order_rotation angle (unit_directions_arg_injective direction distinct unit)
  have periodic (t : ℝ) :
      Complex.exp ((↑(t + 2 * Real.pi) : ℂ) * Complex.I) = Complex.exp (t * Complex.I) := by
    push_cast
    exact Complex.exp_mul_I_periodic (t : ℂ)
  have lifts {θ : ℝ} {y : D} (h : Complex.exp (θ * Complex.I) = direction y) :
      ∃ k : ℤ, θ = angle y + k * (2 * Real.pi) := by
    rw [← represents y] at h
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
    refine ⟨k, ?_⟩
    have him := congrArg Complex.im hk
    simpa [Complex.mul_im, Complex.intCast_re, Complex.intCast_im] using him
  have hperiod : 0 ≤ 2 * Real.pi := by positivity
  have outsideLow {θ : ℝ} {y : D} {k : ℤ} (hk : k ≤ -1)
      (he : θ = angle y + k * (2 * Real.pi)) : θ ≤ -Real.pi := by
    have hs := mul_le_mul_of_nonneg_right (show (k : ℝ) ≤ -1 by exact_mod_cast hk) hperiod
    have hb := Complex.arg_le_pi (direction y)
    change angle y ≤ Real.pi at hb
    linarith
  have outsideHigh {θ : ℝ} {y : D} {k : ℤ} (hk : 1 ≤ k)
      (he : θ = angle y + k * (2 * Real.pi)) : Real.pi < θ := by
    have hs := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ k by exact_mod_cast hk) hperiod
    have hb := Complex.neg_pi_lt_arg (direction y)
    change -Real.pi < angle y at hb
    linarith
  refine ⟨rot, orbit, fun x => ?_⟩
  have hlo : -Real.pi < angle x := Complex.neg_pi_lt_arg (direction x)
  have hhi : angle (rot x) ≤ Real.pi := Complex.arg_le_pi (direction (rot x))
  rcases ordered x with ⟨h, empty⟩ | wrap
  · refine ⟨angle x, angle (rot x), h, represents x, represents (rot x), ?_⟩
    intro θ hθ y hhit
    obtain ⟨k, hk⟩ := lifts hhit
    have kz : k = 0 := by
      by_contra hn
      have cases : k ≤ -1 ∨ 1 ≤ k := by omega
      exact cases.elim (fun h => (hlo.trans hθ.1).not_ge (outsideLow h hk))
        (fun h => ((hθ.2).trans_le hhi).not_ge (outsideHigh h hk).le)
    subst k
    simp at hk
    exact empty y (hk ▸ hθ)
  · refine ⟨angle x, angle (rot x) + 2 * Real.pi, ?_, represents x,
      (periodic _).trans (represents (rot x)), ?_⟩
    · have hlast : angle x ≤ Real.pi := Complex.arg_le_pi (direction x)
      have hfirst : -Real.pi < angle (rot x) := Complex.neg_pi_lt_arg (direction (rot x))
      linarith
    · intro θ hθ y hhit
      obtain ⟨k, hk⟩ := lifts hhit
      have hupper := hθ.2
      have hlower := hθ.1
      have bounds := wrap y
      have cases : k ≤ -1 ∨ k = 0 ∨ k = 1 ∨ 2 ≤ k := by omega
      rcases cases with h | rfl | rfl | h
      · exact (hlo.trans hlower).not_ge (outsideLow h hk)
      · push_cast at hk
        linarith [bounds.2]
      · push_cast at hk
        linarith [bounds.1]
      · have hb : -Real.pi < angle y := Complex.neg_pi_lt_arg (direction y)
        have hs := mul_le_mul_of_nonneg_right
          (show (2 : ℝ) ≤ k by exact_mod_cast h) hperiod
        linarith

/-- The angular rotations and their gap certificates for all
vertices of a finite unit-contact drawing. -/
theorem contact_graph_angular_rotations {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (point : V → ℂ) (injective : Function.Injective point)
    (unit : ∀ ⦃v w⦄, G.Adj v w → dist (point v) (point w) = 1) :
    ∃ rotation : ∀ v, Perm (G.neighborSet v),
      (∀ v (x y : G.neighborSet v), ∃ n : ℕ, (rotation v)^[n] x = y) ∧
      ∀ v (x : G.neighborSet v), ∃ lo hi : ℝ, lo < hi ∧
        Complex.exp (lo * Complex.I) = point x.val - point v ∧
        Complex.exp (hi * Complex.I) = point (rotation v x).val - point v ∧
        ∀ θ ∈ Ioo lo hi, ∀ y : G.neighborSet v,
          Complex.exp (θ * Complex.I) ≠ point y.val - point v := by
  classical
  have localOrder (v : V) :=
    unit_direction_rotation_gaps (fun x : G.neighborSet v => point x.val - point v)
      (fun x y h => Subtype.ext (injective (sub_left_inj.mp h)))
      (fun x => by rw [← dist_eq_norm, dist_comm]; exact unit x.property)
  choose rotation orbit gaps using localOrder
  exact ⟨rotation, orbit, gaps⟩


end Erdos99Local


namespace Erdos99Local

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

private def dartNeighbors : G.Dart ≃ Σ v, G.neighborSet v where
  toFun d := ⟨d.fst, d.snd, d.adj⟩
  invFun s := G.dartOfNeighborSet s.1 s.2
  left_inv d := by cases d; rfl
  right_inv s := by cases s; rfl

/-- Traverse a dart, then take the successor of its reverse in the local
cyclic order at the arrival vertex. -/
def faceSuccessor (rotation : ∀ v, Equiv.Perm (G.neighborSet v)) : Equiv.Perm G.Dart :=
  ((Dart.symm_involutive.toPerm.trans dartNeighbors).trans
    (Equiv.sigmaCongrRight rotation)).trans dartNeighbors.symm

@[simp]
theorem faceSuccessor_fst (rotation : ∀ v, Equiv.Perm (G.neighborSet v)) (d : G.Dart) :
    (faceSuccessor rotation d).fst = d.snd := rfl

@[simp]
theorem faceSuccessor_snd (rotation : ∀ v, Equiv.Perm (G.neighborSet v)) (d : G.Dart) :
    (faceSuccessor rotation d).snd = (rotation d.snd ⟨d.fst, d.adj.symm⟩).val := rfl

theorem faceSuccessor_ne (rotation : ∀ v, Equiv.Perm (G.neighborSet v)) (d : G.Dart) :
    faceSuccessor rotation d ≠ d := by
  intro h
  exact d.snd_ne_fst ((faceSuccessor_fst rotation d).symm.trans (congrArg (fun e : G.Dart => e.fst) h))

/-- A three-dart face walk exhibits a triangle in the contact graph. -/
theorem triangle_of_faceSuccessor_three (rotation : ∀ v, Equiv.Perm (G.neighborSet v))
    (d : G.Dart) (h : faceSuccessor rotation (faceSuccessor rotation (faceSuccessor rotation d)) = d) :
    ∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a := by
  let e := faceSuccessor rotation d
  let f := faceSuccessor rotation e
  have he : e.fst = d.snd := faceSuccessor_fst rotation d
  have hf : f.fst = e.snd := faceSuccessor_fst rotation e
  have hend : f.snd = d.fst := by
    rw [← faceSuccessor_fst rotation f, h]
  exact ⟨d.fst, d.snd, e.snd, d.adj, he ▸ e.adj, hf ▸ hend ▸ f.adj⟩

/-- A two-dart face walk runs along a single edge twice. When each local
rotation has no fixed point at vertices of degree greater than one,
neither endpoint has any other neighbor. -/
theorem isolated_edge_of_faceSuccessor_two (rotation : ∀ v, Equiv.Perm (G.neighborSet v))
    (hrotation : ∀ v (x : G.neighborSet v), rotation v x = x → ∀ y, y = x)
    (d : G.Dart) (h : faceSuccessor rotation (faceSuccessor rotation d) = d) :
    (∀ x, G.Adj d.fst x → x = d.snd) ∧ (∀ x, G.Adj d.snd x → x = d.fst) := by
  let e := faceSuccessor rotation d
  have he : e = d.symm := by
    apply Dart.ext
    apply Prod.ext
    · exact faceSuccessor_fst rotation d
    · exact (faceSuccessor_fst rotation e).symm.trans (congrArg (fun e : G.Dart => e.fst) h)
  have he' : faceSuccessor rotation d.symm = d := by
    change faceSuccessor rotation e = d at h
    simpa only [he] using h
  constructor
  · intro x hx
    have fixed : rotation d.fst ⟨d.snd, d.adj⟩ = ⟨d.snd, d.adj⟩ :=
      Subtype.ext (congrArg (fun e : G.Dart => e.snd) he')
    exact congrArg Subtype.val (hrotation d.fst _ fixed ⟨x, hx⟩)
  · intro x hx
    have fixed : rotation d.snd ⟨d.fst, d.adj.symm⟩ = ⟨d.fst, d.adj.symm⟩ :=
      Subtype.ext (congrArg (fun e : G.Dart => e.snd) he)
    exact congrArg Subtype.val (hrotation d.snd _ fixed ⟨x, hx⟩)

/-- If a four-dart face walk returns to its first vertex after two
steps, its three vertices form a set closed under adjacency. The local
rotations are assumed to act transitively on each neighbor set. -/
theorem closed_three_of_faceSuccessor_four
    (rotation : ∀ v, Equiv.Perm (G.neighborSet v))
    (orbit : ∀ v (x y : G.neighborSet v), ∃ n : ℕ, (rotation v)^[n] x = y)
    (d₀ d₁ d₂ d₃ : G.Dart)
    (h₀ : faceSuccessor rotation d₀ = d₁) (h₁ : faceSuccessor rotation d₁ = d₂)
    (h₂ : faceSuccessor rotation d₂ = d₃) (h₃ : faceSuccessor rotation d₃ = d₀)
    (hrepeated : d₀.fst = d₂.fst) :
    ∃ S : Finset V, S.card ≤ 3 ∧ d₀.fst ∈ S ∧
      ∀ x ∈ S, ∀ y, G.Adj x y → y ∈ S := by
  classical
  have e₀ : d₁.fst = d₀.snd := h₀ ▸ faceSuccessor_fst rotation d₀
  have e₁ : d₂.fst = d₁.snd := h₁ ▸ faceSuccessor_fst rotation d₁
  have e₂ : d₃.fst = d₂.snd := h₂ ▸ faceSuccessor_fst rotation d₂
  have e₃ : d₀.fst = d₃.snd := h₃ ▸ faceSuccessor_fst rotation d₃
  have flip₀ : d₁ = d₀.symm := Dart.ext _ _
    (Prod.ext e₀ (e₁.symm.trans hrepeated.symm))
  have flip₂ : d₃ = d₂.symm := Dart.ext _ _
    (Prod.ext e₂ (e₃.symm.trans hrepeated))
  have leaf (d : G.Dart) (h : faceSuccessor rotation d = d.symm) :
      ∀ y, G.Adj d.snd y → y = d.fst := by
    let x : G.neighborSet d.snd := ⟨d.fst, d.adj.symm⟩
    have fixed : rotation d.snd x = x :=
      Subtype.ext (congrArg (fun e : G.Dart => e.snd) h)
    intro y hy
    obtain ⟨n, hn⟩ := orbit d.snd x ⟨y, hy⟩
    have hnx : (rotation d.snd)^[n] x = x := Function.IsFixedPt.iterate fixed n
    exact (congrArg Subtype.val (hnx.symm.trans hn)).symm
  have leaf₀ := leaf d₀ (h₀.trans flip₀)
  have leaf₂ := leaf d₂ (h₂.trans flip₂)
  let a := d₀.fst
  let b : G.neighborSet a := ⟨d₀.snd, d₀.adj⟩
  let c : G.neighborSet a := ⟨d₂.snd, by
    change G.Adj d₀.fst d₂.snd
    rw [hrepeated]
    exact d₂.adj⟩
  have bc : rotation a b = c := by
    apply Subtype.ext
    have h := flip₀ ▸ h₁
    exact congrArg (fun e : G.Dart => e.snd) h
  have cb : rotation a c = b := by
    have h := flip₂ ▸ h₃
    have hd : faceSuccessor rotation (G.dartOfNeighborSet d₂.snd
        ⟨a, c.property.symm⟩) = d₀ := by
      convert h using 2
      exact Dart.ext _ _ (Prod.ext rfl hrepeated)
    exact Subtype.ext (congrArg (fun e : G.Dart => e.snd) hd)
  have center (y : V) (hy : G.Adj a y) : y = b.val ∨ y = c.val := by
    obtain ⟨n, hn⟩ := orbit a b ⟨y, hy⟩
    have both : ∀ k : ℕ, (rotation a)^[k] b = b ∨ (rotation a)^[k] b = c := by
      intro k
      induction k with
      | zero => exact Or.inl rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        rcases ih with h | h
        · exact Or.inr ((congrArg (rotation a) h).trans bc)
        · exact Or.inl ((congrArg (rotation a) h).trans cb)
    rcases both n with h | h
    · exact Or.inl (congrArg Subtype.val (hn.symm.trans h))
    · exact Or.inr (congrArg Subtype.val (hn.symm.trans h))
  refine ⟨{a, b.val, c.val}, ?_, by simp [a], ?_⟩
  · exact Finset.card_le_three
  · intro x hx y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl
    · exact Or.inr (center y hy)
    · exact Or.inl (leaf₀ y hy)
    · exact Or.inl ((leaf₂ y hy).trans hrepeated.symm)

/-- Four-edge face walks are simple in a connected graph with at
least four vertices and cyclic local rotations. -/
theorem faceSuccessor_four_distinct_vertices [Fintype V]
    (connected : G.Connected) (hcard : 4 ≤ Fintype.card V)
    (rotation : ∀ v, Equiv.Perm (G.neighborSet v))
    (orbit : ∀ v (x y : G.neighborSet v), ∃ n : ℕ, (rotation v)^[n] x = y)
    (d₀ d₁ d₂ d₃ : G.Dart)
    (h₀ : faceSuccessor rotation d₀ = d₁) (h₁ : faceSuccessor rotation d₁ = d₂)
    (h₂ : faceSuccessor rotation d₂ = d₃) (h₃ : faceSuccessor rotation d₃ = d₀) :
    Function.Injective ![d₀.fst, d₁.fst, d₂.fst, d₃.fst] := by
  classical
  have large {S : Finset V} {x : V} (hx : x ∈ S)
      (closed : ∀ v ∈ S, ∀ w, G.Adj v w → w ∈ S) : 4 ≤ S.card := by
    have stays {u v : V} (walk : G.Walk u v) : u ∈ S → v ∈ S := by
      induction walk with
      | nil => exact id
      | cons h _ ih => exact fun hm => ih (closed _ hm _ h)
    have full : S = Finset.univ := by
      ext v
      obtain ⟨walk⟩ := connected x v
      simp [stays walk hx]
    simpa [full] using hcard
  have e₀₂ : d₀.fst ≠ d₂.fst := by
    intro he
    obtain ⟨S, hS, hm, hc⟩ :=
      closed_three_of_faceSuccessor_four rotation orbit d₀ d₁ d₂ d₃ h₀ h₁ h₂ h₃ he
    exact (by have := large hm hc; omega : False)
  have e₁₃ : d₁.fst ≠ d₃.fst := by
    intro he
    obtain ⟨S, hS, hm, hc⟩ :=
      closed_three_of_faceSuccessor_four rotation orbit d₁ d₂ d₃ d₀ h₁ h₂ h₃ h₀ he
    exact (by have := large hm hc; omega : False)
  have adjacent {d e : G.Dart} (h : faceSuccessor rotation d = e) : d.fst ≠ e.fst := by
    rw [← h, faceSuccessor_fst]
    exact d.fst_ne_snd
  have e₀₁ := adjacent h₀
  have e₁₂ := adjacent h₁
  have e₂₃ := adjacent h₂
  have e₃₀ := adjacent h₃
  intro i j he
  fin_cases i <;> fin_cases j <;> try rfl
  all_goals
    exfalso
    first | exact e₀₁ he | exact e₀₁ he.symm
          | exact e₀₂ he | exact e₀₂ he.symm
          | exact e₃₀ he | exact e₃₀ he.symm
          | exact e₁₂ he | exact e₁₂ he.symm
          | exact e₁₃ he | exact e₁₃ he.symm
          | exact e₂₃ he | exact e₂₃ he.symm

/-- The length recorded by a cycle factor really is a return time
for the face walk at each dart in that cycle. -/
theorem faceSuccessor_cycle_returns [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (rotation : ∀ v, Equiv.Perm (G.neighborSet v))
    {c : Equiv.Perm G.Dart} (hc : c ∈ (faceSuccessor rotation).cycleFactorsFinset)
    {d : G.Dart} (hd : d ∈ c.support) :
    (faceSuccessor rotation)^[c.support.card] d = d := by
  classical
  let σ := faceSuccessor rotation
  have hcycle := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
  have he := (σ.eq_cycleOf_of_mem_cycleFactorsFinset_iff c hc d).mpr hd
  calc
    _ = (σ ^ c.support.card) d := by rw [Equiv.Perm.coe_pow]
    _ = (c ^ c.support.card) d := by rw [he, Equiv.Perm.cycleOf_pow_apply_self]
    _ = d := by rw [← hcycle.orderOf, pow_orderOf_eq_one, Equiv.Perm.one_apply]


/-- Once an exterior cycle is identified, the sum of all face lengths
counts the two darts of each edge. Euler's relation and the individual
face-length lower bounds then force equality face by face. -/
theorem faceSuccessor_count [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (rotation : ∀ v, Equiv.Perm (G.neighborSet v))
    (outer : Equiv.Perm G.Dart) (m : ℕ)
    (houter : outer ∈ (faceSuccessor rotation).cycleFactorsFinset)
    (heuler : G.edgeFinset.card + 1 = Fintype.card V +
      ((faceSuccessor rotation).cycleFactorsFinset.erase outer).card)
    (hends : 2 * m ≤ outer.support.card)
    (hbounded : ∀ c ∈ (faceSuccessor rotation).cycleFactorsFinset.erase outer,
      4 ≤ c.support.card) :
    G.edgeFinset.card + m + 2 ≤ 2 * Fintype.card V ∧
      (G.edgeFinset.card + m + 2 = 2 * Fintype.card V →
        outer.support.card = 2 * m ∧
        ∀ c ∈ (faceSuccessor rotation).cycleFactorsFinset.erase outer, c.support.card = 4) := by
  let σ := faceSuccessor rotation
  let bounded := σ.cycleFactorsFinset.erase outer
  let length (c : Equiv.Perm G.Dart) := c.support.card
  have full : σ.support = Finset.univ := by
    ext d
    simp [σ, faceSuccessor_ne]
  have total : ∑ c ∈ σ.cycleFactorsFinset, length c = 2 * G.edgeFinset.card := by
    calc
      _ = σ.cycleType.sum := rfl
      _ = σ.support.card := σ.sum_cycleType
      _ = _ := by rw [full, Finset.card_univ, G.dart_card_eq_twice_card_edges]
  have split : (∑ c ∈ bounded, length c) + length outer = 2 * G.edgeFinset.card :=
    (Finset.sum_erase_add _ _ houter).trans total
  have floor : (∑ _c ∈ bounded, (4 : ℕ)) = 4 * bounded.card := by
    simp [Nat.mul_comm]
  have hmin : (∑ _c ∈ bounded, (4 : ℕ)) ≤ ∑ c ∈ bounded, length c :=
    Finset.sum_le_sum hbounded
  change G.edgeFinset.card + 1 = Fintype.card V + bounded.card at heuler
  change 2 * m ≤ length outer at hends
  constructor
  · omega
  · intro equality
    have hexact : (∑ _c ∈ bounded, (4 : ℕ)) = ∑ c ∈ bounded, length c := by omega
    refine ⟨?_, ?_⟩
    · change length outer = 2 * m
      omega
    · intro c hc
      exact ((Finset.sum_eq_sum_iff_of_le hbounded).mp hexact c hc).symm

/-- Once the exterior walk visits all endpoints of the diameter
matching, it has at least twice as many slots as diameter pairs.
At equality every slot is a distinct diameter endpoint. -/
theorem exterior_slots_of_matching [Fintype V] [DecidableEq V]
    (diameter : SimpleGraph V) [DecidableRel diameter.Adj]
    (matching : ∀ ⦃x y z⦄, diameter.Adj x y → diameter.Adj x z → y = z)
    (outer : Finset G.Dart)
    (covers : ∀ d : diameter.Dart, ∃ e ∈ outer, e.fst = d.fst) :
    2 * diameter.edgeFinset.card ≤ outer.card ∧
      (outer.card = 2 * diameter.edgeFinset.card →
        outer.image (fun e => e.fst) =
          Finset.univ.image (fun d : diameter.Dart => d.fst) ∧
        Set.InjOn (fun e : G.Dart => e.fst) outer) := by
  let ends := Finset.univ.image (fun d : diameter.Dart => d.fst)
  let visited := outer.image (fun e => e.fst)
  have injective : Function.Injective (fun d : diameter.Dart => d.fst) := by
    intro d e h
    change d.fst = e.fst at h
    apply Dart.ext
    exact Prod.ext h (matching d.adj (h.symm ▸ e.adj))
  have endsCard : ends.card = 2 * diameter.edgeFinset.card := by
    rw [show ends.card = Fintype.card diameter.Dart by
      exact (Finset.card_image_of_injective _ injective).trans Finset.card_univ]
    exact diameter.dart_card_eq_twice_card_edges
  have subset : ends ⊆ visited := by
    intro x hx
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨e, he, heq⟩ := covers d
    exact Finset.mem_image.mpr ⟨e, he, heq⟩
  have h₁ := Finset.card_le_card subset
  have h₂ : visited.card ≤ outer.card := Finset.card_image_le
  constructor
  · omega
  · intro equality
    have eq : visited.card = ends.card := by omega
    exact ⟨(Finset.eq_of_subset_of_card_le subset eq.le).symm,
      Finset.injOn_of_card_image_eq (by
        change visited.card = outer.card
        omega)⟩

/-- The non-strict mixed bound and its equality structure follow
from the Euler relation and the two face-incidence bounds. -/
theorem mixed_count_of_face_cycles [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (diameter : SimpleGraph V) [DecidableRel diameter.Adj]
    (matching : ∀ ⦃x y z⦄, diameter.Adj x y → diameter.Adj x z → y = z)
    (rotation : ∀ v, Equiv.Perm (G.neighborSet v)) (outer : Equiv.Perm G.Dart)
    (houter : outer ∈ (faceSuccessor rotation).cycleFactorsFinset)
    (heuler : G.edgeFinset.card + 1 = Fintype.card V +
      ((faceSuccessor rotation).cycleFactorsFinset.erase outer).card)
    (covers : ∀ d : diameter.Dart, ∃ e ∈ outer.support, e.fst = d.fst)
    (hbounded : ∀ c ∈ (faceSuccessor rotation).cycleFactorsFinset.erase outer,
      4 ≤ c.support.card) :
    G.edgeFinset.card + diameter.edgeFinset.card + 2 ≤ 2 * Fintype.card V ∧
      (G.edgeFinset.card + diameter.edgeFinset.card + 2 = 2 * Fintype.card V →
        outer.support.image (fun e => e.fst) =
          Finset.univ.image (fun d : diameter.Dart => d.fst) ∧
        Set.InjOn (fun e : G.Dart => e.fst) outer.support ∧
        ∀ c ∈ (faceSuccessor rotation).cycleFactorsFinset.erase outer, c.support.card = 4) := by
  obtain ⟨hb, hslots⟩ := exterior_slots_of_matching diameter matching outer.support covers
  obtain ⟨hle, hfaces⟩ := faceSuccessor_count rotation outer diameter.edgeFinset.card
    houter heuler hb hbounded
  refine ⟨hle, fun he => ?_⟩
  obtain ⟨houterEq, hinnerEq⟩ := hfaces he
  obtain ⟨hverts, hinj⟩ := hslots houterEq
  exact ⟨hverts, hinj, hinnerEq⟩


end Erdos99Local


namespace Erdos99Local

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- At one endpoint of a diameter pair, the diameter vector strictly
separates that endpoint from every other point. -/
theorem diameter_exposes {p q r : E} (hr : r ≠ p) (h : dist r q ≤ dist p q) :
    ⟪r - p, p - q⟫_ℝ < 0 := by
  have hd : ‖r - q‖ ^ 2 ≤ ‖p - q‖ ^ 2 := by
    rw [← dist_eq_norm, ← dist_eq_norm]
    gcongr
  rw [show r - q = (r - p) + (p - q) by abel, norm_add_sq_real] at hd
  have hrp : 0 < ‖r - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hr)
  nlinarith only [hd, sq_pos_of_pos hrp]

/-- Two points in the closed half-unit ball can be unit separated
only when they lie on opposite sides of its center. -/
theorem half_unit_collinear {a b o : E}
    (ha : dist a o ≤ 1 / 2) (hb : dist o b ≤ 1 / 2) (hab : 1 ≤ dist a b) :
    ‖o - b‖ • (a - o) = ‖a - o‖ • (o - b) := by
  rw [dist_eq_norm] at ha hb hab
  have hadd : (a - o) + (o - b) = a - b := by abel
  apply norm_add_eq_iff_real.mp
  rw [hadd]
  have htriangle := norm_add_le (a - o) (o - b)
  rw [hadd] at htriangle
  linarith

/-- Distinct contact edges of a unit-separated set have distinct
midpoints. Edges here are represented by their endpoint pairs. -/
theorem contact_midpoint_unique {a b c d : E}
    (hab : dist a b = 1) (hcd : dist c d = 1)
    (hac : a ≠ c → 1 ≤ dist a c)
    (hm : (1 / 2 : ℝ) • (a + b) = (1 / 2 : ℝ) • (c + d)) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have hs : a + b = c + d := (smul_right_injective E (by norm_num : (1 / 2 : ℝ) ≠ 0)) hm
  by_cases he : a = c
  · exact Or.inl ⟨he, by rw [he, add_right_inj] at hs; exact hs⟩
  let o := (1 / 2 : ℝ) • (a + b)
  have hc : o = (1 / 2 : ℝ) • (c + d) := hm
  have hnorm (x y : E) (h : dist x y = 1) :
      ‖x - (1 / 2 : ℝ) • (x + y)‖ = 1 / 2 := by
    rw [show x - (1 / 2 : ℝ) • (x + y) = (1 / 2 : ℝ) • (x - y) by module,
      norm_smul, ← dist_eq_norm, h]
    norm_num
  have ha : ‖a - o‖ = 1 / 2 := hnorm a b hab
  have hc' : ‖o - c‖ = 1 / 2 := by
    rw [norm_sub_rev, hc]
    exact hnorm c d hcd
  have h := half_unit_collinear (dist_eq_norm a o ▸ ha.le)
    (dist_eq_norm o c ▸ hc'.le) (hac he)
  rw [ha, hc'] at h
  have heq : a - o = o - c :=
    (smul_right_injective E (by norm_num : (1 / 2 : ℝ) ≠ 0)) h
  have hsum : a + c = c + d := by
    calc
      a + c = o + o := by
        calc
          a + c = (a - o) + (o + c) := by abel
          _ = o + o := by rw [heq]; abel
      _ = c + d := by rw [hc]; module
  have had : a = d := by
    rw [add_comm c d, add_left_inj] at hsum
    exact hsum
  exact Or.inr ⟨had, by rw [had, add_comm c d, add_right_inj] at hs; exact hs⟩

/-- The drawing of a contact edge contains no other vertex of the
unit-separated set. -/
theorem contact_segment_vertex {a b c : E} (hab : dist a b = 1)
    (hac : c ≠ a → 1 ≤ dist c a) (hc : c ∈ segment ℝ a b) :
    c = a ∨ c = b := by
  obtain ⟨t, ht, rfl⟩ := (segment_eq_image_lineMap ℝ _ _).subset hc
  rcases ht.2.eq_or_lt with he | hlt
  · subst t
    exact Or.inr (AffineMap.lineMap_apply_one _ _)
  by_cases he : AffineMap.lineMap a b t = a
  · exact Or.inl he
  have hd := hac he
  rw [dist_eq_norm, AffineMap.lineMap_apply_module', add_sub_cancel_right,
    norm_smul, ← dist_eq_norm, dist_comm b a, hab, Real.norm_eq_abs, abs_of_nonneg ht.1, mul_one] at hd
  exact (not_lt_of_ge hd hlt).elim


/-- A common interior point of two unit contact edges forces the two
unordered endpoint pairs to coincide. -/
theorem contact_segments_no_crossing {a b c d q : E}
    (hab : dist a b = 1) (hcd : dist c d = 1)
    (hsep : ∀ x ∈ ({a, b} : Set E), ∀ y ∈ ({c, d} : Set E),
      x ≠ y → 1 ≤ dist x y)
    (hq₁ : q ∈ openSegment ℝ a b) (hq₂ : q ∈ openSegment ℝ c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  let firstHalf (x y : E) := ∃ t : ℝ, 0 < t ∧ t ≤ 1 / 2 ∧ AffineMap.lineMap x y t = q
  have chooseHalf {x y : E} (h : q ∈ openSegment ℝ x y) :
      firstHalf x y ∨ firstHalf y x := by
    obtain ⟨t, ht, he⟩ := (openSegment_eq_image_lineMap ℝ _ _).subset h
    rcases le_or_gt t (1 / 2) with hle | hgt
    · exact Or.inl ⟨t, ht.1, hle, he⟩
    · exact Or.inr ⟨1 - t, by linarith [ht.2], by linarith,
        (AffineMap.lineMap_apply_one_sub y x t).trans he⟩
  have fromStart {x y : E} {t : ℝ} (hxy : dist x y = 1) (ht : 0 ≤ t) :
      dist (AffineMap.lineMap x y t) x = t := by
    rw [dist_eq_norm, AffineMap.lineMap_apply_module', add_sub_cancel_right,
      norm_smul, ← dist_eq_norm, dist_comm y x, hxy, Real.norm_eq_abs,
      abs_of_nonneg ht, mul_one]
  have firstHalves {x y z w : E} (hxy : dist x y = 1) (hzw : dist z w = 1)
      (hs : x ≠ z → 1 ≤ dist x z) (hx : firstHalf x y) (hz : firstHalf z w) :
      (x = z ∧ y = w) ∨ (x = w ∧ y = z) := by
    obtain ⟨t, ht, htmax, het⟩ := hx
    obtain ⟨s, hspos, hsmax, hes⟩ := hz
    have dt : dist q x = t := het ▸ fromStart hxy ht.le
    have ds : dist q z = s := hes ▸ fromStart hzw hspos.le
    by_cases he : x = z
    · subst z
      have hts : t = s := dt.symm.trans ds
      rw [← hts] at hes
      have h := het.trans hes.symm
      simp only [AffineMap.lineMap_apply_module', add_left_inj] at h
      have h := (smul_right_injective E ht.ne') h
      exact Or.inl ⟨rfl, sub_left_inj.mp h⟩
    · have triangle := dist_triangle x q z
      rw [dist_comm x q, dt, ds] at triangle
      have ht' : t = 1 / 2 := by linarith [hs he]
      have hs' : s = 1 / 2 := by linarith [hs he]
      apply contact_midpoint_unique hxy hzw hs
      calc
        (1 / 2 : ℝ) • (x + y) = AffineMap.lineMap x y t := by
          rw [ht', AffineMap.lineMap_apply_module']
          module
        _ = AffineMap.lineMap z w s := het.trans hes.symm
        _ = (1 / 2 : ℝ) • (z + w) := by
          rw [hs', AffineMap.lineMap_apply_module']
          module
  rcases chooseHalf hq₁ with ha | hb <;> rcases chooseHalf hq₂ with hc | hd
  · exact firstHalves hab hcd (hsep a (by simp) c (by simp)) ha hc
  · have h := firstHalves hab (dist_comm d c ▸ hcd) (hsep a (by simp) d (by simp)) ha hd
    exact h.symm
  · have h := firstHalves (dist_comm b a ▸ hab) hcd (hsep b (by simp) c (by simp)) hb hc
    exact h.elim (fun h => Or.inr ⟨h.2, h.1⟩) (fun h => Or.inl ⟨h.2, h.1⟩)
  · have h := firstHalves (dist_comm b a ▸ hab) (dist_comm d c ▸ hcd)
      (hsep b (by simp) d (by simp)) hb hd
    exact h.elim (fun h => Or.inl ⟨h.2, h.1⟩) (fun h => Or.inr ⟨h.2, h.1⟩)

/-- Closed contact segments of distinct edges meet only at a shared
endpoint, giving the incidence condition of a straight-line drawing. -/
theorem contact_segments_meet_at_vertex {a b c d q : E}
    (hab : dist a b = 1) (hcd : dist c d = 1)
    (hsep : ∀ x ∈ ({a, b} : Set E), ∀ y ∈ ({c, d} : Set E),
      x ≠ y → 1 ≤ dist x y)
    (hne : ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c)))
    (hq₁ : q ∈ segment ℝ a b) (hq₂ : q ∈ segment ℝ c d) :
    (q = a ∨ q = b) ∧ (q = c ∨ q = d) := by
  have fromFirst (h : q = a ∨ q = b) : q = c ∨ q = d :=
    contact_segment_vertex hcd (hsep q (by simpa using h) c (by simp)) hq₂
  have fromSecond (h : q = c ∨ q = d) : q = a ∨ q = b :=
    contact_segment_vertex hab
      (fun he => dist_comm a q ▸ hsep a (by simp) q (by simpa using h) he.symm) hq₁
  rw [← insert_endpoints_openSegment] at hq₁ hq₂
  simp only [Set.mem_insert_iff] at hq₁ hq₂
  rcases hq₁ with ha | hb | h₁
  · exact ⟨Or.inl ha, fromFirst (Or.inl ha)⟩
  · exact ⟨Or.inr hb, fromFirst (Or.inr hb)⟩
  rcases hq₂ with hc | hd | h₂
  · exact ⟨fromSecond (Or.inl hc), Or.inl hc⟩
  · exact ⟨fromSecond (Or.inr hd), Or.inr hd⟩
  exact (hne (contact_segments_no_crossing hab hcd hsep h₁ h₂)).elim


/-- If both diagonals of a unit rhombus exceed one, its side directions
have inner product strictly between minus one half and one half. -/
theorem rhombus_direction_bound {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hminus : 1 < ‖u - v‖) (hplus : 1 < ‖u + v‖) :
    |⟪u, v⟫_ℝ| < 1 / 2 := by
  rw [abs_lt]
  have hm : 1 < ‖u - v‖ ^ 2 := by nlinarith [sq_nonneg (‖u - v‖ - 1)]
  have hp : 1 < ‖u + v‖ ^ 2 := by nlinarith [sq_nonneg (‖u + v‖ - 1)]
  rw [norm_sub_sq_real, hu, hv] at hm
  rw [norm_add_sq_real, hu, hv] at hp
  constructor <;> linarith

/-- Three unit directions in the plane cannot all meet at angles
strictly between 60 and 120 degrees. -/
theorem three_directions (u v w : EuclideanSpace ℝ (Fin 2))
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    1 / 2 ≤ |⟪u, v⟫_ℝ| ∨ 1 / 2 ≤ |⟪u, w⟫_ℝ| ∨ 1 / 2 ≤ |⟪v, w⟫_ℝ| := by
  have hGram :
      ⟪u, u⟫_ℝ * ⟪v, v⟫_ℝ * ⟪w, w⟫_ℝ +
        2 * ⟪u, v⟫_ℝ * ⟪u, w⟫_ℝ * ⟪v, w⟫_ℝ -
        ⟪u, u⟫_ℝ * ⟪v, w⟫_ℝ ^ 2 - ⟪v, v⟫_ℝ * ⟪u, w⟫_ℝ ^ 2 -
        ⟪w, w⟫_ℝ * ⟪u, v⟫_ℝ ^ 2 = 0 := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, star_trivial]
    ring
  simp only [real_inner_self_eq_norm_sq, hu, hv, hw, one_pow, one_mul] at hGram
  by_contra! h
  obtain ⟨huv, huw, hvw⟩ := h
  have hSquare {a : ℝ} (ha : |a| < 1 / 2) : a ^ 2 < 1 / 4 := by
    rw [← sq_abs]
    nlinarith only [ha, abs_nonneg a, sq_nonneg (|a| - 1 / 2)]
  have hProduct : |⟪u, v⟫_ℝ * ⟪u, w⟫_ℝ * ⟪v, w⟫_ℝ| ≤ (1 / 2) * (1 / 2) * (1 / 2) := by
    rw [abs_mul, abs_mul]
    gcongr
  have hLower := neg_abs_le (⟪u, v⟫_ℝ * ⟪u, w⟫_ℝ * ⟪v, w⟫_ℝ)
  nlinarith only [hGram, hSquare huv, hSquare huw, hSquare hvw, hProduct, hLower]

/-- Four unit sides and two nonzero diagonals force the diagonals to
bisect one another in the plane. -/
theorem unit_quadrilateral_parallelogram
    {a b c d : EuclideanSpace ℝ (Fin 2)} (hac : a ≠ c) (hbd : b ≠ d)
    (hab : dist a b = 1) (hbc : dist b c = 1)
    (hcd : dist c d = 1) (hda : dist d a = 1) : a + c = b + d := by
  let u := a - c
  let v := b - d
  let w := a + c - (b + d)
  have coordinates (x y : EuclideanSpace ℝ (Fin 2)) (h : dist x y = 1) :
      (x 0 - y 0)^2 + (x 1 - y 1)^2 = 1 := by
    have hh := real_inner_self_eq_norm_sq (x - y)
    rw [← dist_eq_norm, h, one_pow] at hh
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
      star_trivial, PiLp.sub_apply, pow_two]
      using hh
  have e₁ := coordinates a b hab
  have e₂ := coordinates b c hbc
  have e₃ := coordinates c d hcd
  have e₄ := coordinates d a hda
  have uv : ⟪u, v⟫_ℝ = 0 := by
    simp [u, v, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    linear_combination (-e₁ + e₂ - e₃ + e₄) / 2
  have uw : ⟪u, w⟫_ℝ = 0 := by
    simp [u, w, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    linear_combination (e₁ - e₂ - e₃ + e₄) / 2
  have vw : ⟪v, w⟫_ℝ = 0 := by
    simp [v, w, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    linear_combination (-e₁ - e₂ + e₃ + e₄) / 2
  apply sub_eq_zero.mp
  change w = 0
  by_contra hw
  have independent : LinearIndependent ℝ ![u, v, w] := by
    apply linearIndependent_of_ne_zero_of_inner_eq_zero
    · intro i
      fin_cases i
      · exact sub_ne_zero.mpr hac
      · exact sub_ne_zero.mpr hbd
      · exact hw
    · intro i j hij
      fin_cases i <;> fin_cases j <;>
        simp_all [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          real_inner_comm v u, real_inner_comm w u, real_inner_comm w v]
  have hcard := independent.fintype_card_le_finrank
  simp at hcard

/-- The nonzero diagonals of a planar unit quadrilateral are each
strictly shorter than two. -/
theorem unit_quadrilateral_diagonals_lt_two
    {a b c d : EuclideanSpace ℝ (Fin 2)} (hac : a ≠ c) (hbd : b ≠ d)
    (hab : dist a b = 1) (hbc : dist b c = 1)
    (hcd : dist c d = 1) (hda : dist d a = 1) :
    dist a c < 2 ∧ dist b d < 2 := by
  have hp := unit_quadrilateral_parallelogram hac hbd hab hbc hcd hda
  let u := b - a
  let v := d - a
  have hu : ‖u‖ = 1 := by rw [show u = b - a from rfl, ← dist_eq_norm, dist_comm, hab]
  have hv : ‖v‖ = 1 := by rw [show v = d - a from rfl, ← dist_eq_norm, hda]
  have hplus : u + v = c - a := by
    calc
      u + v = (b + d) - a - a := by dsimp [u, v]; abel
      _ = c - a := by rw [← hp]; abel
  have hminus : u - v = b - d := by dsimp [u, v]; abel
  have hs₁ := norm_add_sq_real u v
  have hs₂ := norm_sub_sq_real u v
  rw [hplus, ← dist_eq_norm, dist_comm c a, hu, hv] at hs₁
  rw [hminus, ← dist_eq_norm, hu, hv] at hs₂
  have h₁ := dist_pos.mpr hac
  have h₂ := dist_pos.mpr hbd
  constructor <;> nlinarith [sq_pos_of_pos h₁, sq_pos_of_pos h₂]


/-- The arithmetic consequence of Euler's formula and the face-length
count. Equality forces all slots on the exterior walk to account for
diameter endpoints, with zero excess length on the bounded faces. -/
theorem mixed_count {v e m b f innerLength : ℕ}
    (he : e + 1 = v + f) (hwalk : b + innerLength = 2 * e)
    (houter : 2 * m ≤ b) (hinner : 4 * f ≤ innerLength) :
    e + m + 2 ≤ 2 * v ∧
      (e + m + 2 = 2 * v → b = 2 * m ∧ innerLength = 4 * f) := by
  omega


open Set Metric
open scoped InnerProductSpace

/-- A supporting point of a drawing inside a ball is in the closure
of the complement component containing the enclosing sphere. -/
theorem supporting_point_in_exterior_closure
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hdim : 1 < Module.rank ℝ E) {drawing : Set E} {r : ℝ} {anchor p v : E}
    (hdrawing : drawing ⊆ ball 0 r) (hanchor : anchor ∈ sphere 0 r)
    (hp : p ∈ ball 0 r) (hv : v ≠ 0)
    (hsupport : ∀ z ∈ drawing, ⟪z - p, v⟫_ℝ ≤ 0) :
    p ∈ closure (connectedComponentIn drawingᶜ anchor) := by
  let ray : ℝ → E := fun t => p + t • v
  have hray : Continuous ray := by dsimp [ray]; fun_prop
  have avoids : MapsTo ray (Ioi 0) drawingᶜ := by
    intro t ht hz
    have le := hsupport _ hz
    change ⟪p + t • v - p, v⟫_ℝ ≤ 0 at le
    rw [add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at le
    exact (not_lt_of_ge le) (mul_pos ht (sq_pos_of_pos (norm_pos_iff.mpr hv)))
  have hp' : ‖p‖ < r := by simpa [mem_ball, dist_zero_right] using hp
  have hr : 0 < r := (norm_nonneg p).trans_lt hp'
  let tmax := (r + ‖p‖ + 1) / ‖v‖
  have htmax : 0 < tmax := div_pos (by linarith [norm_nonneg p]) (norm_pos_iff.mpr hv)
  have size : ‖tmax • v‖ = r + ‖p‖ + 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos htmax]
    exact div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv)
  have big : r ≤ ‖ray tmax‖ := by
    have ht := norm_add_le (ray tmax) (-p)
    rw [show ray tmax + -p = tmax • v by dsimp [ray]; abel, norm_neg, size] at ht
    linarith
  obtain ⟨t, ht, htSphere⟩ :=
    intermediate_value_Icc htmax.le hray.norm.continuousOn
      (show r ∈ Icc ‖ray 0‖ ‖ray tmax‖ from ⟨by simpa [ray] using hp'.le, big⟩)
  have hpos : 0 < t := by
    rcases ht.1.eq_or_lt with he | he
    · subst t
      simp [ray] at htSphere
      exact (hp'.ne htSphere).elim
    · exact he
  have hmeet : ray t ∈ sphere 0 r := by simpa [mem_sphere, dist_zero_right] using htSphere
  have sphereOutside : sphere (0 : E) r ⊆ drawingᶜ := by
    intro x hx hd
    exact ((mem_ball.mp (hdrawing hd)).ne (mem_sphere.mp hx))
  let C := connectedComponentIn drawingᶜ anchor
  have hchain : IsPreconnected (ray '' Ioi 0) :=
    isPreconnected_Ioi.image ray hray.continuousOn
  have hunion : IsPreconnected ((ray '' Ioi 0) ∪ sphere 0 r) :=
    IsPreconnected.union' ⟨ray t, mem_image_of_mem ray hpos, hmeet⟩ hchain
      (isConnected_sphere hdim 0 hr.le).isPreconnected
  have rayIn : MapsTo ray (Ioi 0) C := by
    intro x hx
    apply hunion.subset_connectedComponentIn (mem_union_right _ hanchor)
      (union_subset avoids.image_subset sphereOutside)
    exact mem_union_left _ (mem_image_of_mem ray hx)
  have zero : (0 : ℝ) ∈ closure (Ioi 0) := by simp
  simpa [ray] using map_mem_closure hray zero rayIn


/-- A diameter endpoint lies in the closure of the exterior component
whenever the drawing stays inside the convex hull of its vertices. -/
theorem diameter_endpoint_in_exterior_closure
    (hdim : 1 < Module.rank ℝ E) {vertices drawing : Set E} {r : ℝ} {anchor p q : E}
    (hull : drawing ⊆ convexHull ℝ vertices) (hball : drawing ⊆ ball 0 r)
    (hanchor : anchor ∈ sphere 0 r) (hp : p ∈ drawing) (hpq : p ≠ q)
    (hdiam : ∀ x ∈ vertices, dist x q ≤ dist p q) :
    p ∈ closure (connectedComponentIn drawingᶜ anchor) := by
  apply supporting_point_in_exterior_closure hdim hball hanchor (hball hp)
    (sub_ne_zero.mpr hpq)
  let f : E →ₗ[ℝ] ℝ := (innerSL ℝ (p - q)).toLinearMap
  have convex : Convex ℝ (f ⁻¹' Iic (f p)) := (convex_Iic _).linear_preimage f
  have covers : vertices ⊆ f ⁻¹' Iic (f p) := by
    intro x hx
    by_cases h : x = p
    · simp [h]
    have exposes := diameter_exposes h (hdiam x hx)
    change ⟪p - q, x⟫_ℝ ≤ ⟪p - q, p⟫_ℝ
    rw [real_inner_comm x (p - q), real_inner_comm p (p - q)]
    rw [inner_sub_left] at exposes
    linarith
  intro z hz
  have le : f z ≤ f p := (convexHull_min covers convex) (hull hz)
  change ⟪p - q, z⟫_ℝ ≤ ⟪p - q, p⟫_ℝ at le
  rw [real_inner_comm z (p - q), real_inner_comm p (p - q)] at le
  rw [inner_sub_left]
  linarith


/-- In a sufficiently small disk around a vertex, the contact
drawing consists of the rays of its incident edges. Nonincident
segments stay away by closedness and finiteness. -/
theorem contact_drawing_local_rays {p : E} (edges : Finset (E × E))
    (unitLength : ∀ e ∈ edges, dist e.1 e.2 = 1)
    (separated : ∀ e ∈ edges, p ≠ e.1 → 1 ≤ dist p e.1) :
    ∃ r > 0, ∀ q ∈ ball p r,
      (∃ e ∈ edges, q ∈ segment ℝ e.1 e.2) ↔
      ∃ e ∈ edges, ∃ t : ℝ, 0 ≤ t ∧
        ((e.1 = p ∧ q = p + t • (e.2 - p)) ∨
          (e.2 = p ∧ q = p + t • (e.1 - p))) := by
  classical
  let far := edges.filter (fun e => e.1 ≠ p ∧ e.2 ≠ p)
  let away := ⋃ e ∈ far, segment ℝ e.1 e.2
  have closed : IsClosed away := by
    apply isClosed_biUnion_finset
    intro e _
    rw [segment_eq_image_lineMap]
    exact (isCompact_Icc.image (by rw [AffineMap.coe_lineMap]; fun_prop)).isClosed
  have hp : p ∈ awayᶜ := by
    intro h
    obtain ⟨e, he, hp'⟩ := Set.mem_iUnion₂.mp h
    have ⟨he, h₁, h₂⟩ := Finset.mem_filter.mp he
    exact (contact_segment_vertex (unitLength e he) (separated e he) hp').elim
      (fun h => h₁ h.symm) (fun h => h₂ h.symm)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp closed.isOpen_compl p hp
  refine ⟨min ε 1, lt_min hε zero_lt_one, ?_⟩
  intro q hq
  have hd := mem_ball.mp hq
  have hnot : q ∉ away := hball (mem_ball.mpr (hd.trans_le (min_le_left _ _)))
  have param (x : E) (h : q ∈ segment ℝ p x) :
      ∃ t : ℝ, 0 ≤ t ∧ q = p + t • (x - p) := by
    obtain ⟨t, ht, rfl⟩ := (segment_eq_image_lineMap ℝ _ _).subset h
    exact ⟨t, ht.1, by rw [AffineMap.lineMap_apply_module', add_comm]⟩
  have inside {x : E} {t : ℝ} (ht : 0 ≤ t) (hx : dist p x = 1)
      (hq' : q = p + t • (x - p)) : q ∈ segment ℝ p x := by
    have hdist : dist q p = t := by
      rw [hq', dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg ht, ← dist_eq_norm, dist_comm x p, hx, mul_one]
    rw [segment_eq_image_lineMap]
    refine ⟨t, ⟨ht, ?_⟩, ?_⟩
    · rw [← hdist]
      exact hd.le.trans (min_le_right _ _)
    · rw [AffineMap.lineMap_apply_module', add_comm, hq']
  constructor
  · rintro ⟨e, he, hs⟩
    by_cases h₁ : e.1 = p
    · obtain ⟨t, ht, eq⟩ := param e.2 (h₁ ▸ hs)
      exact ⟨e, he, t, ht, Or.inl ⟨h₁, eq⟩⟩
    by_cases h₂ : e.2 = p
    · obtain ⟨t, ht, eq⟩ := param e.1 (h₂ ▸ (segment_symm ℝ e.1 e.2 ▸ hs))
      exact ⟨e, he, t, ht, Or.inr ⟨h₂, eq⟩⟩
    exact (hnot (Set.mem_iUnion₂.mpr ⟨e, Finset.mem_filter.mpr ⟨he, h₁, h₂⟩, hs⟩)).elim
  · rintro ⟨e, he, t, ht, (⟨h₁, eq⟩ | ⟨h₂, eq⟩)⟩
    · exact ⟨e, he, h₁.symm ▸ inside ht (h₁ ▸ unitLength e he) eq⟩
    · refine ⟨e, he, ?_⟩
      rw [segment_symm]
      exact h₂.symm ▸ inside ht (h₂ ▸ (dist_comm e.1 e.2 ▸ unitLength e he)) eq


/-- A compact subsegment of the interior of a contact edge has a
connected strip of free space on either chosen side. The strip
belongs to one complement component along its full length. -/
theorem contact_edge_side_strip {a b n : E} (edges : Finset (E × E))
    (hab : dist a b = 1) (hn : n ≠ 0) (north : ⟪b - a, n⟫_ℝ = 0)
    (unitLength : ∀ e ∈ edges, dist e.1 e.2 = 1)
    (different : ∀ e ∈ edges,
      ¬ ((a = e.1 ∧ b = e.2) ∨ (a = e.2 ∧ b = e.1)))
    (separated : ∀ e ∈ edges, ∀ x ∈ ({a, b} : Set E),
      ∀ y ∈ ({e.1, e.2} : Set E), x ≠ y → 1 ≤ dist x y)
    {l r : ℝ} (hl : 0 < l) (hlr : l ≤ r) (hr : r < 1) :
    ∃ ε > 0, let strip := (fun z : ℝ × ℝ => AffineMap.lineMap a b z.1 + z.2 • n) ''
        (Icc l r ×ˢ Ioo 0 ε)
      IsConnected strip ∧ strip ⊆ (segment ℝ a b ∪ ⋃ e ∈ edges, segment ℝ e.1 e.2)ᶜ := by
  let other := ⋃ e ∈ edges, segment ℝ e.1 e.2
  let mid := (AffineMap.lineMap a b) '' Icc l r
  have closed : IsClosed other := by
    apply isClosed_biUnion_finset
    intro e _
    rw [segment_eq_image_lineMap]
    exact (isCompact_Icc.image (by rw [AffineMap.coe_lineMap]; fun_prop)).isClosed
  have hc : Continuous (AffineMap.lineMap a b : ℝ → E) := by
    rw [AffineMap.coe_lineMap]
    fun_prop
  have compact : IsCompact mid := isCompact_Icc.image hc
  have hmid : mid ⊆ otherᶜ := by
    rintro q ⟨s, hs, rfl⟩ hother
    obtain ⟨e, he, hseg⟩ := Set.mem_iUnion₂.mp hother
    have hq : AffineMap.lineMap a b s ∈ segment ℝ a b :=
      segment_eq_image_lineMap ℝ a b ▸
        mem_image_of_mem _ ⟨(hl.trans_le hs.1).le, (hs.2.trans_lt hr).le⟩
    have hits := (contact_segments_meet_at_vertex hab (unitLength e he)
      (separated e he) (different e he) hq hseg).1
    have ne : a ≠ b := by intro he; simp [he] at hab
    simp [ne, (hl.trans_le hs.1).ne', (hs.2.trans_lt hr).ne] at hits
  obtain ⟨δ, hδ, hthick⟩ := compact.exists_thickening_subset_open closed.isOpen_compl hmid
  have hnorm := norm_pos_iff.mpr hn
  let ε := δ / ‖n‖
  refine ⟨ε, div_pos hδ hnorm, ?_, ?_⟩
  · apply ((isConnected_Icc hlr).prod (isConnected_Ioo (div_pos hδ hnorm))).image
    exact (hc.comp continuous_fst |>.add (continuous_snd.smul continuous_const)).continuousOn
  · rintro q ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩ hq
    rcases hq with hq | hq
    · have along (x : ℝ) : ⟪AffineMap.lineMap a b x - a, n⟫_ℝ = 0 := by
        rw [AffineMap.lineMap_apply_module', add_sub_cancel_right,
          real_inner_smul_left, north, mul_zero]
      obtain ⟨x, _, he⟩ := (segment_eq_image_lineMap ℝ a b).subset hq
      have h := along x
      rw [he, show AffineMap.lineMap a b s + t • n - a =
        (AffineMap.lineMap a b s - a) + t • n by abel,
        inner_add_left, along, real_inner_smul_left, real_inner_self_eq_norm_sq,
        zero_add] at h
      exact (mul_pos ht.1 (sq_pos_of_pos hnorm)).ne' h
    · have translated : AffineMap.lineMap a b s + t • n ∈ thickening δ mid := by
        apply Metric.mem_thickening_iff.mpr
        refine ⟨AffineMap.lineMap a b s, mem_image_of_mem _ hs, ?_⟩
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
        exact (lt_div_iff₀ hnorm).mp ht.2
      exact hthick translated hq


/-- An angular interval containing no incident ray gives a connected
sector in the complement. Both bounding radial segments are in its
closure, including when the angular interval crosses a branch cut. -/
theorem contact_gap_sector {drawing : Set ℂ} {p : ℂ} {ρ lo hi : ℝ}
    (hρ : 0 < ρ) (hangle : lo < hi) (dirs : Set ℂ)
    (unitDir : ∀ v ∈ dirs, ‖v‖ = 1)
    (rays : ∀ z ∈ drawing ∩ ball p ρ, ∃ v ∈ dirs, ∃ t : ℝ, 0 ≤ t ∧ z = p + t • v)
    (gap : ∀ θ ∈ Ioo lo hi, Complex.exp (θ * Complex.I) ∉ dirs) :
    let polar := fun z : ℝ × ℝ => p + z.1 • Complex.exp (z.2 * Complex.I)
    let sector := polar '' (Ioo 0 ρ ×ˢ Ioo lo hi)
    IsConnected sector ∧ sector ⊆ drawingᶜ ∧
      ∀ r ∈ Ioo 0 ρ, ∀ θ ∈ Icc lo hi, polar (r, θ) ∈ closure sector := by
  let polar := fun z : ℝ × ℝ => p + z.1 • Complex.exp (z.2 * Complex.I)
  let sector := polar '' (Ioo 0 ρ ×ˢ Ioo lo hi)
  have hc : Continuous polar := by dsimp [polar]; fun_prop
  refine ⟨((isConnected_Ioo hρ).prod (isConnected_Ioo hangle)).image polar hc.continuousOn, ?_, ?_⟩
  · rintro z ⟨⟨r, θ⟩, ⟨hr, hθ⟩, rfl⟩ hz
    let u := Complex.exp (θ * Complex.I)
    have hu : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
    have hray : dist (p + r • u) p = r := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr.1,
        hu, mul_one]
    obtain ⟨v, hv, t, ht, he⟩ := rays _ ⟨hz, mem_ball.mpr (hray.trans_lt hr.2)⟩
    change p + r • u = p + t • v at he
    have equality : r • u = t • v := add_left_cancel he
    have lengths := congrArg norm equality
    rw [norm_smul, norm_smul, hu, unitDir v hv, mul_one, mul_one, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hr.1, abs_of_nonneg ht] at lengths
    rw [← lengths] at equality
    have huv := (smul_right_injective ℂ hr.1.ne') equality
    apply gap θ hθ
    change u ∈ dirs
    rwa [huv]
  · intro r hr θ hθ
    have hcont : Continuous fun x => polar (r, x) := hc.comp (continuous_const.prodMk continuous_id)
    have hcl : θ ∈ closure (Ioo lo hi) := by rwa [closure_Ioo hangle.ne]
    apply map_mem_closure hcont hcl
    intro x hx
    exact mem_image_of_mem polar ⟨hr, hx⟩

/-- The polar sector construction applies directly to a finite
unit-contact drawing at any gap in its incident directions. -/
theorem contact_vertex_sector {p : ℂ} (edges : Finset (ℂ × ℂ))
    (unitLength : ∀ e ∈ edges, dist e.1 e.2 = 1)
    (separated : ∀ e ∈ edges, p ≠ e.1 → 1 ≤ dist p e.1)
    {lo hi : ℝ} (hangle : lo < hi)
    (gap : ∀ θ ∈ Ioo lo hi, ∀ e ∈ edges,
      (e.1 = p → Complex.exp (θ * Complex.I) ≠ e.2 - p) ∧
      (e.2 = p → Complex.exp (θ * Complex.I) ≠ e.1 - p)) :
    ∃ ρ > 0, let polar := fun z : ℝ × ℝ => p + z.1 • Complex.exp (z.2 * Complex.I)
      let sector := polar '' (Ioo 0 ρ ×ˢ Ioo lo hi)
      IsConnected sector ∧
        sector ⊆ (⋃ e ∈ edges, segment ℝ e.1 e.2)ᶜ ∧
        ∀ r ∈ Ioo 0 ρ, ∀ θ ∈ Icc lo hi, polar (r, θ) ∈ closure sector := by
  obtain ⟨ρ, hρ, localRays⟩ := contact_drawing_local_rays edges unitLength separated
  let dirs : Set ℂ := {v | ∃ e ∈ edges,
    (e.1 = p ∧ v = e.2 - p) ∨ (e.2 = p ∧ v = e.1 - p)}
  refine ⟨ρ, hρ, contact_gap_sector hρ hangle dirs ?_ ?_ ?_⟩
  · rintro v ⟨e, he, (⟨h, rfl⟩ | ⟨h, rfl⟩)⟩
    · rw [← dist_eq_norm, ← h, dist_comm]
      exact unitLength e he
    · rw [← dist_eq_norm, ← h]
      exact unitLength e he
  · intro z hz
    obtain ⟨f, hf, hzF⟩ := Set.mem_iUnion₂.mp hz.1
    obtain ⟨e, he, t, ht, (⟨h, eq⟩ | ⟨h, eq⟩)⟩ :=
      (localRays z hz.2).mp ⟨f, hf, hzF⟩
    · exact ⟨e.2 - p, ⟨e, he, Or.inl ⟨h, rfl⟩⟩, t, ht, eq⟩
    · exact ⟨e.1 - p, ⟨e, he, Or.inr ⟨h, rfl⟩⟩, t, ht, eq⟩
  · rintro θ hθ ⟨e, he, (⟨h, eq⟩ | ⟨h, eq⟩)⟩
    · exact (gap θ hθ e he).1 h eq
    · exact (gap θ hθ e he).2 h eq


/-- The component on a fixed side of a contact edge is independent of
the point chosen along its interior and of the sufficiently small offset.
Its closure contains the whole closed edge. -/
theorem contact_edge_side_component {a b n : E} (edges : Finset (E × E))
    (hab : dist a b = 1) (hn : n ≠ 0) (north : ⟪b - a, n⟫_ℝ = 0)
    (unitLength : ∀ e ∈ edges, dist e.1 e.2 = 1)
    (different : ∀ e ∈ edges,
      ¬ ((a = e.1 ∧ b = e.2) ∨ (a = e.2 ∧ b = e.1)))
    (separated : ∀ e ∈ edges, ∀ x ∈ ({a, b} : Set E),
      ∀ y ∈ ({e.1, e.2} : Set E), x ≠ y → 1 ≤ dist x y) :
    let drawing := segment ℝ a b ∪ ⋃ e ∈ edges, segment ℝ e.1 e.2
    ∃ anchor ∈ drawingᶜ, let C := connectedComponentIn drawingᶜ anchor
      segment ℝ a b ⊆ closure C ∧
        ∀ s ∈ Ioo (0 : ℝ) 1, ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Ioo 0 ε,
          AffineMap.lineMap a b s + t • n ∈ C := by
  let drawing := segment ℝ a b ∪ ⋃ e ∈ edges, segment ℝ e.1 e.2
  let offset := fun z : ℝ × ℝ => AffineMap.lineMap a b z.1 + z.2 • n
  let mid : ℝ := 1 / 2
  have hm₀ : 0 < mid := by norm_num [mid]
  have hm₁ : mid < 1 := by norm_num [mid]
  have strip (l r : ℝ) := contact_edge_side_strip edges hab hn north unitLength different separated (l := l) (r := r)
  obtain ⟨δ, hδ, connMid, freeMid⟩ := strip mid mid hm₀ (le_refl mid) hm₁
  let anchor := offset (mid, δ / 2)
  have anchorIn : anchor ∈ offset '' (Icc mid mid ×ˢ Ioo 0 δ) :=
    ⟨(mid, δ / 2), ⟨⟨le_rfl, le_rfl⟩, ⟨by linarith, by linarith⟩⟩, rfl⟩
  let C := connectedComponentIn drawingᶜ anchor
  have midIn : offset '' (Icc mid mid ×ˢ Ioo 0 δ) ⊆ C :=
    connMid.isPreconnected.subset_connectedComponentIn anchorIn freeMid
  have offsets (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
      ∃ ε > 0, ∀ t ∈ Ioo 0 ε, offset (s, t) ∈ C := by
    obtain ⟨ε, hε, conn, free⟩ :=
      strip (min s mid) (max s mid) (lt_min hs.1 hm₀) (min_le_max) (max_lt hs.2 hm₁)
    let τ := min δ ε / 2
    have hτ : 0 < τ := half_pos (lt_min hδ hε)
    have hτδ : τ < δ := by dsimp [τ]; linarith [min_le_left δ ε]
    have hτε : τ < ε := by dsimp [τ]; linarith [min_le_right δ ε]
    have bridge : offset (mid, τ) ∈ C :=
      midIn ⟨(mid, τ), ⟨⟨le_rfl, le_rfl⟩, ⟨hτ, hτδ⟩⟩, rfl⟩
    have bridgeIn : offset (mid, τ) ∈ offset '' (Icc (min s mid) (max s mid) ×ˢ Ioo 0 ε) :=
      ⟨(mid, τ), ⟨⟨min_le_right _ _, le_max_right _ _⟩, ⟨hτ, hτε⟩⟩, rfl⟩
    have target := conn.isPreconnected.subset_connectedComponentIn bridgeIn free
    rw [← connectedComponentIn_eq bridge] at target
    exact ⟨ε, hε, fun t ht =>
      target ⟨(s, t), ⟨⟨min_le_left _ _, le_max_left _ _⟩, ht⟩, rfl⟩⟩
  refine ⟨anchor, freeMid anchorIn, ?_, offsets⟩
  change segment ℝ a b ⊆ closure C
  refine segment_subset_closure_openSegment.trans (closure_minimal ?_ isClosed_closure)
  rintro q hq
  obtain ⟨s, hs, rfl⟩ := (openSegment_eq_image_lineMap ℝ _ _).subset hq
  obtain ⟨ε, hε, hs'⟩ := offsets s hs
  have cont : Continuous (fun t : ℝ => offset (s, t)) := by dsimp [offset]; fun_prop
  have zero : (0 : ℝ) ∈ closure (Ioo 0 ε) := by
    rw [closure_Ioo hε.ne]
    exact ⟨le_rfl, hε.le⟩
  simpa [offset] using map_mem_closure cont zero hs'

/-- The component certified by small positive offsets is unique:
two such components share an offset point at any fixed parameter. -/
theorem contact_edge_side_component_unique {drawing : Set E} {a b n x y : E}
    {s : ℝ} (hx : ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Ioo 0 ε,
      AffineMap.lineMap a b s + t • n ∈ connectedComponentIn drawingᶜ x)
    (hy : ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Ioo 0 ε,
      AffineMap.lineMap a b s + t • n ∈ connectedComponentIn drawingᶜ y) :
    connectedComponentIn drawingᶜ x = connectedComponentIn drawingᶜ y := by
  obtain ⟨ε, hε, h₁⟩ := hx
  obtain ⟨δ, hδ, h₂⟩ := hy
  let t := min ε δ / 2
  have ht : 0 < t := half_pos (lt_min hε hδ)
  have htε : t < ε := by dsimp [t]; linarith [min_le_left ε δ]
  have htδ : t < δ := by dsimp [t]; linarith [min_le_right ε δ]
  exact (connectedComponentIn_eq (h₁ t ⟨ht, htε⟩)).trans
    (connectedComponentIn_eq (h₂ t ⟨ht, htδ⟩)).symm


end Erdos99Local


namespace Erdos99Local

open Set Filter
open scoped Topology

private theorem exp_signed_turn (α δ σ : ℝ) (sign : σ = 1 ∨ σ = -1) :
    Complex.exp ((↑(α + σ * δ) : ℂ) * Complex.I) =
      Complex.exp (α * Complex.I) *
        (↑(Real.cos δ) + ↑(σ * Real.sin δ) * Complex.I) := by
  have cosEq : Real.cos (σ * δ) = Real.cos δ := by
    rcases sign with rfl | rfl <;> simp
  have sinEq : Real.sin (σ * δ) = σ * Real.sin δ := by
    rcases sign with rfl | rfl <;> simp
  have turn : Complex.exp ((↑(σ * δ) : ℂ) * Complex.I) =
      (↑(Real.cos δ) : ℂ) + ↑(σ * Real.sin δ) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, cosEq, sinEq]
  rw [show ((α + σ * δ : ℝ) : ℂ) * Complex.I =
    (α : ℂ) * Complex.I + ((σ * δ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_add, turn]

/-- A polar sector overlaps an arbitrarily thin inward-facing strip
along either bounding ray, provided the radial intervals overlap
in their interiors. -/
theorem sector_meets_edge_strip (p : ℂ) {ρ ε l r lo hi α s σ : ℝ}
    (hε : 0 < ε) (hangle : lo < hi) (side : (α = lo ∧ σ = 1) ∨ (α = hi ∧ σ = -1))
    (hs : s ∈ Ioo 0 ρ) (hs' : s ∈ Ioo l r) :
    let sector := (fun z : ℝ × ℝ => p + z.1 • Complex.exp (z.2 * Complex.I)) ''
      (Ioo 0 ρ ×ˢ Ioo lo hi)
    let strip := (fun z : ℝ × ℝ => p + z.1 • Complex.exp (α * Complex.I) +
      z.2 • ((σ : ℂ) * Complex.I * Complex.exp (α * Complex.I))) '' (Icc l r ×ˢ Ioo 0 ε)
    (sector ∩ strip).Nonempty := by
  let δmax := min Real.pi (hi - lo)
  have hmax : 0 < δmax := lt_min Real.pi_pos (sub_pos.mpr hangle)
  let A (δ : ℝ) := s * Real.cos δ
  let B (δ : ℝ) := s * Real.sin δ
  have ha : Continuous A := by dsimp [A]; fun_prop
  have hb : Continuous B := by dsimp [B]; fun_prop
  have hA : {δ | A δ ∈ Ioo l r} ∈ 𝓝 (0 : ℝ) :=
    ha.continuousAt.preimage_mem_nhds (Ioo_mem_nhds
      (by simpa [A] using hs'.1) (by simpa [A] using hs'.2))
  have hB : {δ | B δ ∈ Iio ε} ∈ 𝓝 (0 : ℝ) :=
    hb.continuousAt.preimage_mem_nhds (Iio_mem_nhds (by simpa [B] using hε))
  have hzero : (0 : ℝ) ∈ closure (Ioo 0 δmax) := by
    rw [closure_Ioo hmax.ne]
    exact ⟨le_rfl, hmax.le⟩
  obtain ⟨δ, ⟨hδA, hδB⟩, hδ⟩ :=
    mem_closure_iff_nhds.mp hzero _ (inter_mem hA hB)
  have lengths : A δ ∈ Icc l r ∧ B δ ∈ Ioo 0 ε :=
    ⟨⟨hδA.1.le, hδA.2.le⟩,
      ⟨mul_pos hs.1 (Real.sin_pos_of_pos_of_lt_pi hδ.1
        (hδ.2.trans_le (min_le_left _ _))), hδB⟩⟩
  have δgap : δ < hi - lo := hδ.2.trans_le (min_le_right _ _)
  have angle : α + σ * δ ∈ Ioo lo hi := by
    rcases side with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      constructor <;> linarith [hδ.1]
  refine ⟨p + s • Complex.exp ((↑(α + σ * δ) : ℂ) * Complex.I),
    ⟨(s, α + σ * δ), ⟨hs, angle⟩, rfl⟩, ⟨(A δ, B δ), lengths, ?_⟩⟩
  dsimp only
  rw [exp_signed_turn α δ σ (side.imp And.right And.right)]
  simp only [A, B, Complex.real_smul]
  push_cast
  ring

/-- A fixed interior point of a bounding ray has arbitrarily
small positive inward normal offsets lying in the sector. -/
theorem sector_meets_normal_offsets (p : ℂ) {ρ ε lo hi α s σ : ℝ}
    (hε : 0 < ε) (hangle : lo < hi)
    (side : (α = lo ∧ σ = 1) ∨ (α = hi ∧ σ = -1)) (hs : s ∈ Ioo 0 ρ) :
    ∃ t ∈ Ioo (0 : ℝ) ε,
      p + s • Complex.exp (α * Complex.I) +
        t • ((σ : ℂ) * Complex.I * Complex.exp (α * Complex.I)) ∈
        (fun z : ℝ × ℝ => p + z.1 • Complex.exp (z.2 * Complex.I)) ''
          (Ioo 0 ρ ×ˢ Ioo lo hi) := by
  let R (δ : ℝ) := s / Real.cos δ
  let B (δ : ℝ) := R δ * Real.sin δ
  have hr : ContinuousAt R 0 := continuousAt_const.div Real.continuous_cos.continuousAt (by simp)
  have hb : ContinuousAt B 0 := hr.mul Real.continuous_sin.continuousAt
  have hR : {δ | R δ ∈ Ioo 0 ρ} ∈ 𝓝 (0 : ℝ) :=
    hr.preimage_mem_nhds (Ioo_mem_nhds (by simpa [R] using hs.1) (by simpa [R] using hs.2))
  have hB : {δ | B δ ∈ Iio ε} ∈ 𝓝 (0 : ℝ) :=
    hb.preimage_mem_nhds (Iio_mem_nhds (by simpa [B] using hε))
  let δmax := min (Real.pi / 2) (hi - lo)
  have hmax : 0 < δmax := lt_min (half_pos Real.pi_pos) (sub_pos.mpr hangle)
  have hzero : (0 : ℝ) ∈ closure (Ioo 0 δmax) := by
    rw [closure_Ioo hmax.ne]
    exact ⟨le_rfl, hmax.le⟩
  obtain ⟨δ, ⟨hδR, hδB⟩, hδ⟩ :=
    mem_closure_iff_nhds.mp hzero _ (inter_mem hR hB)
  have hδπ := hδ.2.trans_le (min_le_left (Real.pi / 2) (hi - lo))
  have hsin := Real.sin_pos_of_pos_of_lt_pi hδ.1 (by linarith [Real.pi_pos])
  have hcos := Real.cos_pos_of_mem_Ioo
    (show δ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) from ⟨by linarith [hδ.1, Real.pi_pos], hδπ⟩)
  have scale : R δ * Real.cos δ = s := div_mul_cancel₀ _ hcos.ne'
  have δgap := hδ.2.trans_le (min_le_right (Real.pi / 2) (hi - lo))
  have angle : α + σ * δ ∈ Ioo lo hi := by
    rcases side with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      constructor <;> linarith [hδ.1]
  refine ⟨B δ, ⟨mul_pos hδR.1 hsin, hδB⟩, ⟨(R δ, α + σ * δ), ⟨hδR, angle⟩, ?_⟩⟩
  dsimp only
  rw [exp_signed_turn α δ σ (side.imp And.right And.right)]
  simp only [B, Complex.real_smul]
  push_cast
  rw [← scale]
  push_cast
  ring

/-- Two inward edge sides belong to the same component whenever
they border one connected sector of the complement. -/
theorem corner_side_components_eq {drawing : Set ℂ} {p x y : ℂ}
    {ρ lo hi s₁ s₂ : ℝ} (hangle : lo < hi) (hr₁ : s₁ ∈ Ioo 0 ρ) (hr₂ : s₂ ∈ Ioo 0 ρ)
    (safe : (fun z : ℝ × ℝ => p + z.1 • Complex.exp (z.2 * Complex.I)) ''
      (Ioo 0 ρ ×ˢ Ioo lo hi) ⊆ drawingᶜ)
    (h₁ : ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Ioo 0 ε,
      p + s₁ • Complex.exp (lo * Complex.I) + t • (Complex.I * Complex.exp (lo * Complex.I))
        ∈ connectedComponentIn drawingᶜ x)
    (h₂ : ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Ioo 0 ε,
      p + s₂ • Complex.exp (hi * Complex.I) + t • (-(Complex.I * Complex.exp (hi * Complex.I)))
        ∈ connectedComponentIn drawingᶜ y) :
    connectedComponentIn drawingᶜ x = connectedComponentIn drawingᶜ y := by
  obtain ⟨ε₁, hε₁, near₁⟩ := h₁
  obtain ⟨ε₂, hε₂, near₂⟩ := h₂
  obtain ⟨t₁, ht₁, sect₁⟩ :=
    sector_meets_normal_offsets p hε₁ hangle (Or.inl ⟨rfl, rfl⟩) hr₁
  obtain ⟨t₂, ht₂, sect₂⟩ :=
    sector_meets_normal_offsets p hε₂ hangle (Or.inr ⟨rfl, rfl⟩) hr₂
  simp only [Complex.ofReal_one, one_mul] at sect₁
  simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul] at sect₂
  have conn : IsConnected ((fun z : ℝ × ℝ => p + z.1 • Complex.exp (z.2 * Complex.I)) ''
      (Ioo 0 ρ ×ˢ Ioo lo hi)) :=
    ((isConnected_Ioo (hr₁.1.trans hr₁.2)).prod (isConnected_Ioo hangle)).image _
      (by fun_prop)
  have same := conn.isPreconnected.subset_connectedComponentIn sect₁ safe sect₂
  exact (connectedComponentIn_eq (near₁ t₁ ht₁)).trans
    ((connectedComponentIn_eq same).trans (connectedComponentIn_eq (near₂ t₂ ht₂)).symm)


end Erdos99Local


namespace Erdos99Local

open Set Complex Filter
open scoped Topology

/-- Looking from a point off the edge, the ratio of the two endpoint
vectors avoids the branch cut of the principal argument. -/
theorem edge_ratio_mem_slitPlane {a b z : ℂ} (hz : z ∉ segment ℝ a b) :
    (b - z) / (a - z) ∈ slitPlane := by
  have ha : a - z ≠ 0 := sub_ne_zero.mpr (fun h => hz (h ▸ left_mem_segment ℝ a b))
  rw [mem_slitPlane_iff_not_le_zero]
  intro bad
  let k := ((b - z) / (a - z)).re
  have hk : k ≤ 0 := bad.1
  have imag : ((b - z) / (a - z)).im = 0 := bad.2
  have eq : (b - z) / (a - z) = (k : ℂ) := by
    have h := re_add_im ((b - z) / (a - z))
    rw [imag, ofReal_zero, zero_mul, add_zero] at h
    exact h.symm
  have he := (div_eq_iff ha).mp eq
  have hp : 0 < 1 - k := by linarith
  let t := 1 / (1 - k)
  have ht : t ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg zero_le_one hp.le, (div_le_iff₀ hp).mpr (by linarith)⟩
  apply hz
  rw [segment_eq_image_lineMap]
  refine ⟨t, ht, ?_⟩
  rw [AffineMap.lineMap_apply_module', Complex.real_smul]
  dsimp [t]
  push_cast
  have hc : (1 : ℂ) - k ≠ 0 := by exact_mod_cast hp.ne'
  field_simp [hc]
  linear_combination he

/-- Total change of principal argument along the directed segments
of a finite permutation of vertices. For a polygon the permutation
is its cyclic successor. -/
noncomputable def polygonArgument {V : Type*} [Fintype V]
    (point : V → ℂ) (next : Equiv.Perm V) (z : ℂ) : ℝ :=
  ∑ v, Complex.arg ((point (next v) - z) / (point v - z))

private theorem continuousAt_edgeArgumentSum {V : Type*}
    (point : V → ℂ) (next : Equiv.Perm V) (S : Finset V) {z : ℂ}
    (miss : ∀ v ∈ S, z ∉ segment ℝ (point v) (point (next v))) :
    ContinuousAt (fun w : ℂ => ∑ v ∈ S, Complex.arg ((point (next v) - w) / (point v - w))) z := by
  have each (v : V) (hv : v ∈ S) :
      ContinuousAt (fun w : ℂ => Complex.arg ((point (next v) - w) / (point v - w))) z := by
    have hn : point v - z ≠ 0 := sub_ne_zero.mpr (fun h =>
      miss v hv (h ▸ left_mem_segment ℝ (point v) (point (next v))))
    have num : ContinuousAt (fun w : ℂ => point (next v) - w) z := by fun_prop
    have den : ContinuousAt (fun w : ℂ => point v - w) z := by fun_prop
    have ratio : ContinuousAt (fun w : ℂ => (point (next v) - w) / (point v - w)) z :=
      num.div den hn
    exact (Complex.continuousAt_arg (edge_ratio_mem_slitPlane (miss v hv))).comp
      (f := fun w : ℂ => (point (next v) - w) / (point v - w)) ratio
  clear miss
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (continuousAt_const (x := z) (y := (0 : ℝ)))
  | insert v S hv ih =>
    simp only [Finset.sum_insert hv]
    exact (each v (Finset.mem_insert_self _ _)).add
      (ih fun w hw => each w (Finset.mem_insert_of_mem hw))

theorem continuousOn_polygonArgument {V : Type*} [Fintype V]
    (point : V → ℂ) (next : Equiv.Perm V) :
    ContinuousOn (polygonArgument point next) (⋃ v, segment ℝ (point v) (point (next v)))ᶜ := by
  intro z hz
  exact (continuousAt_edgeArgumentSum point next Finset.univ
    (fun v _ h => hz (mem_iUnion.mpr ⟨v, h⟩))).continuousWithinAt

theorem polygonArgument_multiple_two_pi {V : Type*} [Fintype V]
    (point : V → ℂ) (next : Equiv.Perm V) {z : ℂ}
    (hz : ∀ v, point v ≠ z) :
    ∃ k : ℤ, k • (2 * Real.pi) = polygonArgument point next z := by
  apply Real.Angle.coe_eq_zero_iff.mp
  change Real.Angle.coeHom (∑ v, Complex.arg ((point (next v) - z) / (point v - z))) = 0
  rw [map_sum]
  calc
    _ = ∑ v, ((Complex.arg (point (next v) - z) : Real.Angle) -
        (Complex.arg (point v - z) : Real.Angle)) := by
      apply Finset.sum_congr rfl
      intro v _
      exact Complex.arg_div_coe_angle (sub_ne_zero.mpr (hz (next v))) (sub_ne_zero.mpr (hz v))
    _ = 0 := by
      have reorder := Equiv.sum_comp next (fun v : V => (Complex.arg (point v - z) : Real.Angle))
      rw [Finset.sum_sub_distrib, reorder, sub_self]

/-- The total argument is constant on every preconnected subset
of the complement of the polygon segments. -/
theorem polygonArgument_eq_on_component {V : Type*} [Fintype V]
    (point : V → ℂ) (next : Equiv.Perm V) {S : Set ℂ}
    (hconn : IsPreconnected S)
    (miss : S ⊆ (⋃ v, segment ℝ (point v) (point (next v)))ᶜ)
    {x y : ℂ} (hx : x ∈ S) (hy : y ∈ S) :
    polygonArgument point next x = polygonArgument point next y := by
  have multiples (z : ℂ) (hz : z ∈ S) :
      ∃ k : ℤ, (k : ℝ) * (2 * Real.pi) = polygonArgument point next z := by
    obtain ⟨k, hk⟩ := polygonArgument_multiple_two_pi point next (z := z) (fun v he =>
      miss hz (mem_iUnion.mpr ⟨v, he ▸ left_mem_segment ℝ (point v) (point (next v))⟩))
    exact ⟨k, by simpa [zsmul_eq_mul] using hk⟩
  have order (a b : ℂ) (ha : a ∈ S) (hb : b ∈ S) :
      ¬ polygonArgument point next a < polygonArgument point next b := by
    intro lt
    obtain ⟨k, hk⟩ := multiples a ha
    obtain ⟨j, hj⟩ := multiples b hb
    have period : 0 < 2 * Real.pi := Real.two_pi_pos
    have hkj : k < j := by
      exact_mod_cast (lt_of_mul_lt_mul_right (hk ▸ hj ▸ lt) period.le)
    let middle : ℝ := ((k : ℝ) + 1 / 2) * (2 * Real.pi)
    have hmid : middle ∈ Icc (polygonArgument point next a) (polygonArgument point next b) := by
      rw [← hk, ← hj]
      have hnext : (k : ℝ) + 1 ≤ j := by exact_mod_cast (show k + 1 ≤ j by omega)
      exact ⟨mul_le_mul_of_nonneg_right (by linarith) period.le,
        mul_le_mul_of_nonneg_right (by linarith) period.le⟩
    obtain ⟨w, hw, hwval⟩ := hconn.intermediate_value ha hb
      ((continuousOn_polygonArgument point next).mono miss) hmid
    obtain ⟨m, hm⟩ := multiples w hw
    have eq : (m : ℝ) = (k : ℝ) + 1 / 2 :=
      (mul_left_inj' period.ne').mp (hm.trans hwval)
    have a₁ : k < m := by exact_mod_cast (show (k : ℝ) < m by linarith)
    have a₂ : m < k + 1 := by exact_mod_cast (show (m : ℝ) < (k : ℝ) + 1 by linarith)
    omega
  exact le_antisymm (le_of_not_gt (order y x hy hx)) (le_of_not_gt (order x y hx hy))

/-- The selected edge contributes opposite limiting arguments on
the two normal rays through an interior point. -/
theorem edge_argument_one_sided_limits {a b : ℂ} {s : ℝ} (hab : a ≠ b)
    (hs : s ∈ Ioo (0 : ℝ) 1) :
    let offset := fun t : ℝ => AffineMap.lineMap a b s + t • (Complex.I * (b - a))
    let argument := fun t => Complex.arg ((b - offset t) / (a - offset t))
    Tendsto argument (𝓝[>] (0 : ℝ)) (𝓝 Real.pi) ∧
      Tendsto argument (𝓝[<] (0 : ℝ)) (𝓝 (-Real.pi)) := by
  let offset := fun t : ℝ => AffineMap.lineMap a b s + t • (Complex.I * (b - a))
  let ratio := fun t : ℝ => ((1 : ℂ) - s - t * Complex.I) / (-(s : ℂ) - t * Complex.I)
  have reduced (t : ℝ) : (b - offset t) / (a - offset t) = ratio t := by
    have hu : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
    dsimp [offset, ratio]
    rw [AffineMap.lineMap_apply_module']
    simp only [Complex.real_smul]
    rw [show b - ((s : ℂ) * (b - a) + a + t * (Complex.I * (b - a))) =
      (1 - (s : ℂ) - t * Complex.I) * (b - a) by ring,
      show a - ((s : ℂ) * (b - a) + a + t * (Complex.I * (b - a))) =
      (-(s : ℂ) - t * Complex.I) * (b - a) by ring, mul_div_mul_right _ _ hu]
  have atZero : ratio 0 = (↑((1 - s) / -s) : ℂ) := by
    simp [ratio]
  have hre : (ratio 0).re < 0 := by
    rw [atZero, Complex.ofReal_re]
    exact div_neg_of_pos_of_neg (sub_pos.mpr hs.2) (neg_lt_zero.mpr hs.1)
  have him : (ratio 0).im = 0 := by rw [atZero, Complex.ofReal_im]
  have denominator (t : ℝ) : (-(s : ℂ) - t * Complex.I) ≠ 0 := by
    intro he
    have h := congrArg Complex.re he
    simp at h
    exact hs.1.ne' h
  have continuousRatio : ContinuousAt ratio 0 := by
    dsimp [ratio]
    apply ContinuousAt.div
    · fun_prop
    · fun_prop
    · exact denominator 0
  have imag (t : ℝ) : (ratio t).im = t / Complex.normSq (-(s : ℂ) - t * Complex.I) := by
    dsimp [ratio]
    rw [Complex.div_im]
    simp only [Complex.sub_im, Complex.sub_re, Complex.one_im, Complex.one_re,
      Complex.ofReal_im, Complex.ofReal_re, Complex.mul_im, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.neg_im, Complex.neg_re, mul_zero,
      mul_one, sub_zero, add_zero, neg_zero]
    rw [← sub_div]
    congr 1
    ring
  have posMap : Tendsto ratio (𝓝[>] (0 : ℝ)) (𝓝[{z : ℂ | 0 ≤ z.im}] (ratio 0)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within ratio
      (continuousRatio.tendsto.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
    rw [imag]
    exact div_nonneg ht.le (Complex.normSq_nonneg _)
  have negMap : Tendsto ratio (𝓝[<] (0 : ℝ)) (𝓝[{z : ℂ | z.im < 0}] (ratio 0)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within ratio
      (continuousRatio.tendsto.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin (s := Iio (0 : ℝ))] with t ht
    rw [imag]
    exact div_neg_of_neg_of_pos ht (Complex.normSq_pos.mpr (denominator t))
  constructor
  · have h := (Complex.tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero hre him).comp posMap
    exact h.congr (fun t => congrArg Complex.arg (reduced t).symm)
  · have h := (Complex.tendsto_arg_nhdsWithin_im_neg_of_re_neg_of_im_zero hre him).comp negMap
    exact h.congr (fun t => congrArg Complex.arg (reduced t).symm)

/-- Crossing the interior of a single polygon edge gives one-sided
limits of the total argument differing by exactly one full turn. -/
theorem polygonArgument_edge_jump {V : Type*} [Fintype V]
    (point : V → ℂ) (next : Equiv.Perm V) (v : V) {s : ℝ}
    (hEdge : point v ≠ point (next v)) (hs : s ∈ Ioo (0 : ℝ) 1)
    (miss : ∀ w ≠ v, AffineMap.lineMap (point v) (point (next v)) s ∉
      segment ℝ (point w) (point (next w))) :
    let offset := fun t : ℝ => AffineMap.lineMap (point v) (point (next v)) s +
      t • (Complex.I * (point (next v) - point v))
    ∃ c : ℝ,
      Tendsto (polygonArgument point next ∘ offset) (𝓝[>] (0 : ℝ)) (𝓝 (c + Real.pi)) ∧
      Tendsto (polygonArgument point next ∘ offset) (𝓝[<] (0 : ℝ)) (𝓝 (c - Real.pi)) := by
  classical
  let offset := fun t : ℝ => AffineMap.lineMap (point v) (point (next v)) s +
      t • (Complex.I * (point (next v) - point v))
  let rest := fun z : ℂ => ∑ w ∈ Finset.univ.erase v,
    Complex.arg ((point (next w) - z) / (point w - z))
  have restCont : ContinuousAt rest (offset 0) := by
    apply continuousAt_edgeArgumentSum
    intro w hw
    simpa [offset] using miss w (Finset.ne_of_mem_erase hw)
  have offsetCont : Continuous offset := by dsimp [offset]; fun_prop
  have termSplit (t : ℝ) : polygonArgument point next (offset t) =
      rest (offset t) + Complex.arg ((point (next v) - offset t) / (point v - offset t)) :=
    (Finset.sum_erase_add _ _ (Finset.mem_univ v)).symm
  obtain ⟨pos, neg⟩ := edge_argument_one_sided_limits hEdge hs
  have tail : Tendsto (rest ∘ offset) (𝓝 (0 : ℝ)) (𝓝 (rest (offset 0))) :=
    restCont.tendsto.comp (offsetCont.tendsto 0)
  refine ⟨rest (offset 0), ?_, ?_⟩
  · exact ((tail.mono_left nhdsWithin_le_nhds).add pos).congr (fun t => (termSplit t).symm)
  · rw [sub_eq_add_neg]
    exact ((tail.mono_left nhdsWithin_le_nhds).add neg).congr (fun t => (termSplit t).symm)

/-- The two small normal rays at an interior point of a simple
polygon edge cannot belong to a single complement component. -/
theorem polygon_edge_sides_separated {V : Type*} [Fintype V]
    (point : V → ℂ) (next : Equiv.Perm V) (v : V) {s : ℝ}
    (hEdge : point v ≠ point (next v)) (hs : s ∈ Ioo (0 : ℝ) 1)
    (miss : ∀ w ≠ v, AffineMap.lineMap (point v) (point (next v)) s ∉
      segment ℝ (point w) (point (next w)))
    {S : Set ℂ} (hconn : IsPreconnected S)
    (outside : S ⊆ (⋃ w, segment ℝ (point w) (point (next w)))ᶜ)
    {ε : ℝ} (hε : 0 < ε) :
    let offset := fun t : ℝ => AffineMap.lineMap (point v) (point (next v)) s +
      t • (Complex.I * (point (next v) - point v))
    ¬ ((∀ t ∈ Ioo 0 ε, offset t ∈ S) ∧ (∀ t ∈ Ioo (-ε) 0, offset t ∈ S)) := by
  intro offset h
  obtain ⟨c, pos, neg⟩ := polygonArgument_edge_jump point next v hEdge hs miss
  let value := polygonArgument point next (offset (ε / 2))
  have start : offset (ε / 2) ∈ S := h.1 _ ⟨by linarith, by linarith⟩
  have same (t : ℝ) (ht : offset t ∈ S) :
      value = (polygonArgument point next ∘ offset) t :=
    polygonArgument_eq_on_component point next hconn outside start ht
  have upper : Tendsto (polygonArgument point next ∘ offset) (𝓝[>] 0) (𝓝 value) := by
    refine tendsto_const_nhds.congr' ?_
    exact mem_of_superset (Ioo_mem_nhdsGT hε) (fun t ht => same t (h.1 t ht))
  have lower : Tendsto (polygonArgument point next ∘ offset) (𝓝[<] 0) (𝓝 value) := by
    refine tendsto_const_nhds.congr' ?_
    exact mem_of_superset (Ioo_mem_nhdsLT (neg_lt_zero.mpr hε)) (fun t ht => same t (h.2 t ht))
  have hpos := tendsto_nhds_unique pos upper
  have hneg := tendsto_nhds_unique neg lower
  linarith [Real.pi_pos]


end Erdos99Local


namespace Erdos99Local

open Set
open scoped InnerProductSpace

/-- The nonempty components of a set, represented by the sets themselves. -/
def componentFamily {X : Type*} [TopologicalSpace X] (U : Set X) : Set (Set X) :=
  range (fun x : U => connectedComponentIn U (x : X))

/-- If every old component still has a point after deletion, there
is a surjection from the new component family to the old one.
A split makes its cardinality strictly increase. -/
theorem component_count_increases {X : Type*} [TopologicalSpace X] {old new : Set X}
    (subsetOld : new ⊆ old) [Finite (componentFamily new)] [Finite (componentFamily old)]
    (survives : ∀ x ∈ old, ∃ y ∈ new, y ∈ connectedComponentIn old x)
    {x y : X} (hx : x ∈ new) (hy : y ∈ new)
    (same : connectedComponentIn old x = connectedComponentIn old y)
    (split : connectedComponentIn new x ≠ connectedComponentIn new y) :
    Nat.card (componentFamily old) < Nat.card (componentFamily new) := by
  classical
  let _ := Fintype.ofFinite (componentFamily old)
  let _ := Fintype.ofFinite (componentFamily new)
  let representative (c : componentFamily new) : new := Classical.choose c.property
  have represents (c : componentFamily new) :
      connectedComponentIn new (representative c : X) = c.val :=
    Classical.choose_spec c.property
  let project : componentFamily new → componentFamily old := fun c =>
    ⟨connectedComponentIn old (representative c : X),
      ⟨⟨representative c, subsetOld (representative c).property⟩, rfl⟩⟩
  let pack (z : X) (hz : z ∈ new) : componentFamily new :=
    ⟨connectedComponentIn new z, ⟨⟨z, hz⟩, rfl⟩⟩
  have projects (z : X) (hz : z ∈ new) :
      (project (pack z hz)).val = connectedComponentIn old z := by
    have sameNew : (representative (pack z hz) : X) ∈ connectedComponentIn new z := by
      change (representative (pack z hz) : X) ∈ (pack z hz).val
      rw [← represents (pack z hz)]
      exact mem_connectedComponentIn (representative (pack z hz)).property
    exact (connectedComponentIn_eq (connectedComponentIn_mono z subsetOld sameNew)).symm
  have onto : Function.Surjective project := by
    intro c
    obtain ⟨w, hw⟩ := c.property
    obtain ⟨z, hz, hzC⟩ := survives w w.property
    exact ⟨pack z hz, Subtype.ext ((projects z hz).trans ((connectedComponentIn_eq hzC).symm.trans hw))⟩
  have multiple : ¬ Function.Injective project := by
    intro oneToOne
    have h : project (pack x hx) = project (pack y hy) :=
      Subtype.ext ((projects x hx).trans (same.trans (projects y hy).symm))
    exact split (congrArg Subtype.val (oneToOne h))
  simpa only [Nat.card_eq_fintype_card] using
    Fintype.card_lt_of_surjective_not_injective project onto multiple

/-- Deleting a set with dense complement preserves a representative
of every component of an open set. -/
theorem open_components_survive_deletion {X : Type*} [TopologicalSpace X]
    [LocallyConnectedSpace X] {old removed : Set X} (hopen : IsOpen old)
    (dense : Dense removedᶜ) {x : X} (hx : x ∈ old) :
    ∃ y ∈ old ∩ removedᶜ, y ∈ connectedComponentIn old x := by
  obtain ⟨y, hyC, hy⟩ := dense.inter_open_nonempty (connectedComponentIn old x)
    hopen.connectedComponentIn ⟨x, mem_connectedComponentIn hx⟩
  exact ⟨y, ⟨connectedComponentIn_subset _ _ hyC, hy⟩, hyC⟩

/-- A nontrivial complex segment has dense complement. A normal ray
approaches any point of the segment through points off its line. -/
theorem dense_compl_complex_segment {a b : ℂ} (hab : a ≠ b) :
    Dense (segment ℝ a b)ᶜ := by
  intro z
  by_cases hz : z ∈ segment ℝ a b
  · let n := Complex.I * (b - a)
    have hn : n ≠ 0 := mul_ne_zero Complex.I_ne_zero (sub_ne_zero.mpr hab.symm)
    have ortho : ⟪b - a, n⟫_ℝ = 0 := real_inner_I_smul_self ℂ (b - a)
    have onLine (q : ℂ) (hq : q ∈ segment ℝ a b) : ⟪q - a, n⟫_ℝ = 0 := by
      obtain ⟨t, _, rfl⟩ := (segment_eq_image_lineMap ℝ _ _).subset hq
      rw [AffineMap.lineMap_apply_module', add_sub_cancel_right,
        real_inner_smul_left, ortho, mul_zero]
    let ray := fun t : ℝ => z + t • n
    have hc : Continuous ray := by dsimp [ray]; fun_prop
    have avoids : MapsTo ray (Ioi 0) (segment ℝ a b)ᶜ := by
      intro t ht hseg
      have zero := onLine _ hseg
      change ⟪z + t • n - a, n⟫_ℝ = 0 at zero
      rw [show z + t • n - a = (z - a) + t • n by abel,
        inner_add_left, onLine z hz, real_inner_smul_left, real_inner_self_eq_norm_sq,
        zero_add] at zero
      exact (mul_pos ht (sq_pos_of_pos (norm_pos_iff.mpr hn))).ne' zero
    have zeroIn : (0 : ℝ) ∈ closure (Ioi 0) := by simp
    simpa [ray] using map_mem_closure hc zeroIn avoids
  · exact subset_closure hz

/-- Inserting a segment strictly increases the component count once
two surviving points of the same old component are separated. -/
theorem component_count_increases_after_segment {old : Set ℂ} {a b x y : ℂ}
    (hopen : IsOpen old) (hab : a ≠ b)
    [Finite (componentFamily old)] [Finite (componentFamily (old ∩ (segment ℝ a b)ᶜ))]
    (hx : x ∈ old ∩ (segment ℝ a b)ᶜ) (hy : y ∈ old ∩ (segment ℝ a b)ᶜ)
    (same : connectedComponentIn old x = connectedComponentIn old y)
    (split : connectedComponentIn (old ∩ (segment ℝ a b)ᶜ) x ≠
      connectedComponentIn (old ∩ (segment ℝ a b)ᶜ) y) :
    Nat.card (componentFamily old) < Nat.card (componentFamily (old ∩ (segment ℝ a b)ᶜ)) :=
  component_count_increases inter_subset_left
    (fun _ hx' => open_components_survive_deletion hopen (dense_compl_complex_segment hab) hx')
    hx hy same split

/-- An edge insertion raises the number of complement components
when the new edge completes a polygon cycle and an interior point
of that edge was previously free. -/
theorem polygon_edge_insertion_increases_components {V : Type*} [Fintype V]
    (point : V → ℂ) (next : Equiv.Perm V) (v : V) {s : ℝ} {old : Set ℂ}
    (hopen : IsOpen old) (hs : s ∈ Ioo (0 : ℝ) 1) (hab : point v ≠ point (next v))
    (hfree : AffineMap.lineMap (point v) (point (next v)) s ∈ old)
    (miss : ∀ w ≠ v, AffineMap.lineMap (point v) (point (next v)) s ∉
      segment ℝ (point w) (point (next w)))
    (polygonRemoved : old ∩ (segment ℝ (point v) (point (next v)))ᶜ ⊆
      (⋃ w, segment ℝ (point w) (point (next w)))ᶜ)
    [Finite (componentFamily old)]
    [Finite (componentFamily (old ∩ (segment ℝ (point v) (point (next v)))ᶜ))] :
    Nat.card (componentFamily old) <
      Nat.card (componentFamily (old ∩ (segment ℝ (point v) (point (next v)))ᶜ)) := by
  let a := point v
  let b := point (next v)
  let new := old ∩ (segment ℝ a b)ᶜ
  let q := AffineMap.lineMap a b s
  let n := Complex.I * (b - a)
  let offset := fun t : ℝ => q + t • n
  have hn : n ≠ 0 := mul_ne_zero Complex.I_ne_zero (sub_ne_zero.mpr hab.symm)
  have hc : Continuous offset := by dsimp [offset]; fun_prop
  have ortho : ⟪b - a, n⟫_ℝ = 0 := real_inner_I_smul_self ℂ (b - a)
  have onLine (p : ℂ) (hp : p ∈ segment ℝ a b) : ⟪p - a, n⟫_ℝ = 0 := by
    obtain ⟨t, _, rfl⟩ := (segment_eq_image_lineMap ℝ _ _).subset hp
    rw [AffineMap.lineMap_apply_module', add_sub_cancel_right,
      real_inner_smul_left, ortho, mul_zero]
  have lineQ : ⟪q - a, n⟫_ℝ = 0 := onLine q
    (segment_eq_image_lineMap ℝ a b ▸ mem_image_of_mem _ ⟨hs.1.le, hs.2.le⟩)
  have avoids {t : ℝ} (ht : t ≠ 0) : offset t ∉ segment ℝ a b := by
    intro h
    have eq := onLine _ h
    change ⟪q + t • n - a, n⟫_ℝ = 0 at eq
    rw [show q + t • n - a = q - a + t • n by abel,
      inner_add_left, lineQ, real_inner_smul_left, real_inner_self_eq_norm_sq,
      zero_add] at eq
    exact (mul_ne_zero ht (pow_ne_zero _ (norm_ne_zero_iff.mpr hn))) eq
  have openParam := hopen.preimage hc
  have zeroIn : (0 : ℝ) ∈ offset ⁻¹' old := by simpa [offset, q] using hfree
  obtain ⟨ε, hε, param⟩ := Metric.isOpen_iff.mp openParam 0 zeroIn
  have localOld (t : ℝ) (ht : t ∈ Ioo (-ε) ε) : offset t ∈ old := by
    apply param
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
    exact ht
  let x := offset (ε / 2)
  let y := offset (-(ε / 2))
  have tx : ε / 2 ∈ Ioo (0 : ℝ) ε := ⟨by linarith, by linarith⟩
  have ty : -(ε / 2) ∈ Ioo (-ε) 0 := ⟨by linarith, by linarith⟩
  have hpos : MapsTo offset (Ioo 0 ε) new :=
    fun t ht => ⟨localOld t ⟨by linarith [ht.1], ht.2⟩, avoids ht.1.ne'⟩
  have hneg : MapsTo offset (Ioo (-ε) 0) new :=
    fun t ht => ⟨localOld t ⟨ht.1, by linarith [ht.2]⟩, avoids ht.2.ne⟩
  have linked : offset '' Ioo (-ε) ε ⊆ connectedComponentIn old x :=
    (isPreconnected_Ioo.image offset hc.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ ⟨by linarith, tx.2⟩) (image_subset_iff.mpr localOld)
  have same := connectedComponentIn_eq
    (linked (mem_image_of_mem offset ⟨ty.1, by linarith [ty.2]⟩))
  apply component_count_increases_after_segment hopen hab (hpos tx) (hneg ty) same
  intro eq
  have pos := (isPreconnected_Ioo.image offset hc.continuousOn).subset_connectedComponentIn
    (mem_image_of_mem offset tx) hpos.image_subset
  have neg := (isPreconnected_Ioo.image offset hc.continuousOn).subset_connectedComponentIn
    (mem_image_of_mem offset ty) hneg.image_subset
  rw [← eq] at neg
  exact polygon_edge_sides_separated point next v hab hs miss
    isPreconnected_connectedComponentIn ((connectedComponentIn_subset _ _).trans polygonRemoved)
    hε ⟨fun _ ht => pos (mem_image_of_mem _ ht), fun _ ht => neg (mem_image_of_mem _ ht)⟩


end Erdos99Local


namespace Erdos99Local

open SimpleGraph Set
open scoped InnerProductSpace ComplexConjugate Topology

/-- Along a directed edge, use the normal pointing to its right.
When turning counterclockwise from the incoming dart's reverse to
the outgoing dart, this rule keeps the same complement component. -/
theorem contact_corner_preserves_component {a p b x y : ℂ}
    (edges : Finset (ℂ × ℂ))
    (unitLength : ∀ e ∈ edges, dist e.1 e.2 = 1)
    (separated : ∀ e ∈ edges, p ≠ e.1 → 1 ≤ dist p e.1)
    {lo hi : ℝ} (hangle : lo < hi)
    (lower : Complex.exp (lo * Complex.I) = a - p)
    (upper : Complex.exp (hi * Complex.I) = b - p)
    (gap : ∀ θ ∈ Ioo lo hi, ∀ e ∈ edges,
      (e.1 = p → Complex.exp (θ * Complex.I) ≠ e.2 - p) ∧
      (e.2 = p → Complex.exp (θ * Complex.I) ≠ e.1 - p))
    (hx : ∀ s ∈ Ioo (0 : ℝ) 1, ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Ioo 0 ε,
      AffineMap.lineMap a p s + t • (-(Complex.I * (p - a))) ∈
        connectedComponentIn (⋃ e ∈ edges, segment ℝ e.1 e.2)ᶜ x)
    (hy : ∀ s ∈ Ioo (0 : ℝ) 1, ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Ioo 0 ε,
      AffineMap.lineMap p b s + t • (-(Complex.I * (b - p))) ∈
        connectedComponentIn (⋃ e ∈ edges, segment ℝ e.1 e.2)ᶜ y) :
    connectedComponentIn (⋃ e ∈ edges, segment ℝ e.1 e.2)ᶜ x =
      connectedComponentIn (⋃ e ∈ edges, segment ℝ e.1 e.2)ᶜ y := by
  obtain ⟨ρ, hρ, _, safe, _⟩ := contact_vertex_sector edges unitLength separated hangle gap
  let s := min ρ 1 / 2
  have hs : 0 < s := half_pos (lt_min hρ zero_lt_one)
  have hsρ : s < ρ := by dsimp [s]; linarith [min_le_left ρ 1]
  have hs₁ : s < 1 := by dsimp [s]; linarith [min_le_right ρ 1]
  obtain ⟨εx, hεx, nearX⟩ := hx (1 - s) ⟨by linarith, by linarith⟩
  obtain ⟨εy, hεy, nearY⟩ := hy s ⟨hs, hs₁⟩
  apply corner_side_components_eq hangle ⟨hs, hsρ⟩ ⟨hs, hsρ⟩ safe
  · refine ⟨εx, hεx, fun t ht => ?_⟩
    rw [lower]
    have h := nearX t ht
    rw [AffineMap.lineMap_apply_one_sub, AffineMap.lineMap_apply_module'] at h
    rw [show -(Complex.I * (p - a)) = Complex.I * (a - p) by ring,
      add_comm (s • (a - p)) p] at h
    exact h
  · refine ⟨εy, hεy, fun t ht => ?_⟩
    rw [upper]
    have h := nearY t ht
    rw [AffineMap.lineMap_apply_module', add_comm (s • (b - p)) p] at h
    exact h

/-- The drawing can keep both orientations of each contact edge.
Their closed segments coincide, so the union is unaffected. -/
noncomputable def contactEdgePairs {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (point : V → ℂ) : Finset (ℂ × ℂ) :=
  Finset.univ.image (fun d : G.Dart => (point d.fst, point d.snd))

/-- The angular order produces a face successor that preserves the
right-side complement component. Each dart's anchor is specified
by sufficiently small right-normal offsets at every interior point. -/
theorem contact_face_successor_preserves_component {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (point : V → ℂ) (injective : Function.Injective point)
    (unit : ∀ ⦃v w⦄, G.Adj v w → dist (point v) (point w) = 1)
    (separated : ∀ ⦃v w⦄, v ≠ w → 1 ≤ dist (point v) (point w))
    (anchor : G.Dart → ℂ)
    (rightSide : ∀ d : G.Dart, ∀ s ∈ Ioo (0 : ℝ) 1, ∃ ε : ℝ, 0 < ε ∧
      ∀ t ∈ Ioo 0 ε,
        AffineMap.lineMap (point d.fst) (point d.snd) s +
          t • (-(Complex.I * (point d.snd - point d.fst))) ∈
            connectedComponentIn (⋃ e ∈ contactEdgePairs G point, segment ℝ e.1 e.2)ᶜ
              (anchor d)) :
    ∃ rotation : ∀ v, Equiv.Perm (G.neighborSet v),
      (∀ v (x y : G.neighborSet v), ∃ n : ℕ, (rotation v)^[n] x = y) ∧
      ∀ d f : G.Dart, (faceSuccessor rotation).SameCycle d f →
        connectedComponentIn (⋃ e ∈ contactEdgePairs G point, segment ℝ e.1 e.2)ᶜ (anchor d) =
          connectedComponentIn (⋃ e ∈ contactEdgePairs G point, segment ℝ e.1 e.2)ᶜ
            (anchor f) := by
  obtain ⟨rotation, orbit, ordered⟩ := contact_graph_angular_rotations G point injective unit
  let component (d : G.Dart) :=
    connectedComponentIn (⋃ e ∈ contactEdgePairs G point, segment ℝ e.1 e.2)ᶜ (anchor d)
  have step (d : G.Dart) : component d = component (faceSuccessor rotation d) := by
    let next := faceSuccessor rotation d
    let incoming : G.neighborSet d.snd := ⟨d.fst, d.adj.symm⟩
    obtain ⟨lo, hi, hangle, lower, upper, gap⟩ := ordered d.snd incoming
    have membership {e : ℂ × ℂ} (he : e ∈ contactEdgePairs G point) :
        ∃ f : G.Dart, (point f.fst, point f.snd) = e := by
      obtain ⟨f, _, hf⟩ := Finset.mem_image.mp he
      exact ⟨f, hf⟩
    have hgap (θ : ℝ) (hθ : θ ∈ Ioo lo hi) (e : ℂ × ℂ) (he : e ∈ contactEdgePairs G point) :
        (e.1 = point d.snd → Complex.exp (θ * Complex.I) ≠ e.2 - point d.snd) ∧
        (e.2 = point d.snd → Complex.exp (θ * Complex.I) ≠ e.1 - point d.snd) := by
      obtain ⟨f, rfl⟩ := membership he
      constructor
      · intro h
        have heq := injective h
        exact gap θ hθ ⟨f.snd, heq ▸ f.adj⟩
      · intro h
        have heq := injective h
        exact gap θ hθ ⟨f.fst, heq ▸ f.adj.symm⟩
    refine contact_corner_preserves_component (contactEdgePairs G point) ?_ ?_ hangle lower upper
      hgap (rightSide d) ?_
    · intro e he
      obtain ⟨f, rfl⟩ := membership he
      exact unit f.adj
    · intro e he h
      obtain ⟨f, rfl⟩ := membership he
      exact separated (fun heq => h (congrArg point heq))
    · have hs := rightSide next
      unfold next at hs
      rw [faceSuccessor_fst] at hs
      exact hs
  refine ⟨rotation, orbit, fun d f hf => ?_⟩
  obtain ⟨n, hn⟩ := hf.exists_nat_pow_eq
  rw [Equiv.Perm.coe_pow] at hn
  rw [← hn]
  clear hn hf f
  change component d = component ((faceSuccessor rotation)^[n] d)
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (step _)

private theorem contact_edge_rest {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (point : V → ℂ) (unit : ∀ ⦃v w⦄, G.Adj v w → dist (point v) (point w) = 1)
    (separated : ∀ ⦃v w⦄, v ≠ w → 1 ≤ dist (point v) (point w))
    (d : G.Dart) :
    let a := point d.fst
    let b := point d.snd
    let drawing := ⋃ e ∈ contactEdgePairs G point, segment ℝ e.1 e.2
    ∃ rest : Finset (ℂ × ℂ), segment ℝ a b ∪ (⋃ e ∈ rest, segment ℝ e.1 e.2) = drawing ∧
      (∀ e ∈ rest, dist e.1 e.2 = 1) ∧
      (∀ e ∈ rest, ¬ ((a = e.1 ∧ b = e.2) ∨ (a = e.2 ∧ b = e.1))) ∧
      (∀ e ∈ rest, ∀ x ∈ ({a,b} : Set ℂ), ∀ y ∈ ({e.1,e.2} : Set ℂ),
        x ≠ y → 1 ≤ dist x y) := by
  classical
  let drawing := ⋃ e ∈ contactEdgePairs G point, segment ℝ e.1 e.2
  have membership {e : ℂ × ℂ} (he : e ∈ contactEdgePairs G point) :
      ∃ f : G.Dart, (point f.fst, point f.snd) = e := by
    obtain ⟨f, _, hf⟩ := Finset.mem_image.mp he
    exact ⟨f, hf⟩
  let a := point d.fst
  let b := point d.snd
  let same (e : ℂ × ℂ) := (a = e.1 ∧ b = e.2) ∨ (a = e.2 ∧ b = e.1)
  let rest := (contactEdgePairs G point).filter (fun e => ¬ same e)
  have edge : (a, b) ∈ contactEdgePairs G point := Finset.mem_image.mpr ⟨d, by simp, rfl⟩
  have union : segment ℝ a b ∪ (⋃ e ∈ rest, segment ℝ e.1 e.2) = drawing := by
    ext q
    constructor
    · rintro (hq | hq)
      · exact Set.mem_iUnion₂.mpr ⟨(a, b), edge, hq⟩
      · obtain ⟨e, he, h⟩ := Set.mem_iUnion₂.mp hq
        exact Set.mem_iUnion₂.mpr ⟨e, (Finset.mem_filter.mp he).1, h⟩
    · intro hq
      obtain ⟨e, he, h⟩ := Set.mem_iUnion₂.mp hq
      by_cases hs : same e
      · left
        rcases hs with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · rwa [h₁, h₂]
        · rwa [h₁, h₂, segment_symm]
      · exact Or.inr (Set.mem_iUnion₂.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hs⟩, h⟩)
  have unitRest (e : ℂ × ℂ) (he : e ∈ rest) : dist e.1 e.2 = 1 := by
    obtain ⟨f, rfl⟩ := membership (Finset.mem_filter.mp he).1
    exact unit f.adj
  have other (e : ℂ × ℂ) (he : e ∈ rest) : ¬ same e := (Finset.mem_filter.mp he).2
  have sep (e : ℂ × ℂ) (he : e ∈ rest) (x : ℂ) (hx : x ∈ ({a,b} : Set ℂ))
      (y : ℂ) (hy : y ∈ ({e.1,e.2} : Set ℂ)) (hne : x ≠ y) : 1 ≤ dist x y := by
    obtain ⟨f, rfl⟩ := membership (Finset.mem_filter.mp he).1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      exact separated (fun heq => hne (congrArg point heq))
  exact ⟨rest, union, unitRest, other, sep⟩

/-- The right-side anchors exist for every dart of a finite
unit-contact graph. Both orientations of the selected edge are
removed before applying the isolated-edge strip construction. -/
theorem contact_graph_right_side_anchors {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (point : V → ℂ) (unit : ∀ ⦃v w⦄, G.Adj v w → dist (point v) (point w) = 1)
    (separated : ∀ ⦃v w⦄, v ≠ w → 1 ≤ dist (point v) (point w)) :
    let drawing := ⋃ e ∈ contactEdgePairs G point, segment ℝ e.1 e.2
    ∃ anchor : G.Dart → ℂ, ∀ d : G.Dart,
      anchor d ∈ drawingᶜ ∧
      segment ℝ (point d.fst) (point d.snd) ⊆ closure (connectedComponentIn drawingᶜ (anchor d)) ∧
      ∀ s ∈ Ioo (0 : ℝ) 1, ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Ioo 0 ε,
        AffineMap.lineMap (point d.fst) (point d.snd) s +
          t • (-(Complex.I * (point d.snd - point d.fst))) ∈
            connectedComponentIn drawingᶜ (anchor d) := by
  classical
  let drawing := ⋃ e ∈ contactEdgePairs G point, segment ℝ e.1 e.2
  have one (d : G.Dart) :
      ∃ x ∈ drawingᶜ,
        segment ℝ (point d.fst) (point d.snd) ⊆ closure (connectedComponentIn drawingᶜ x) ∧
        ∀ s ∈ Ioo (0 : ℝ) 1, ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Ioo 0 ε,
          AffineMap.lineMap (point d.fst) (point d.snd) s +
            t • (-(Complex.I * (point d.snd - point d.fst))) ∈
              connectedComponentIn drawingᶜ x := by
    obtain ⟨rest, union, unitRest, other, sep⟩ := contact_edge_rest G point unit separated d
    let a := point d.fst
    let b := point d.snd
    have hab : dist a b = 1 := unit d.adj
    have hne : b - a ≠ 0 := sub_ne_zero.mpr (by intro h; simp [h] at hab)
    have hn : -(Complex.I * (b - a)) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero Complex.I_ne_zero hne)
    have ortho : ⟪b - a, -(Complex.I * (b - a))⟫_ℝ = 0 := by
      rw [inner_neg_right]
      exact neg_eq_zero.mpr (real_inner_I_smul_self ℂ (b - a))
    have result := contact_edge_side_component rest hab hn ortho unitRest other sep
    rw [union] at result
    exact result
  choose anchor property using one
  exact ⟨anchor, property⟩

/-- Each face walk of a finite unit-contact drawing has a verified
right-side complement component. The component closure contains
every edge of the walk. -/
theorem contact_face_component_labels {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (point : V → ℂ) (injective : Function.Injective point)
    (unit : ∀ ⦃v w⦄, G.Adj v w → dist (point v) (point w) = 1)
    (separated : ∀ ⦃v w⦄, v ≠ w → 1 ≤ dist (point v) (point w)) :
    let drawing := ⋃ e ∈ contactEdgePairs G point, segment ℝ e.1 e.2
    ∃ (rotation : ∀ v, Equiv.Perm (G.neighborSet v)) (anchor : G.Dart → ℂ),
      (∀ v (x y : G.neighborSet v), ∃ n : ℕ, (rotation v)^[n] x = y) ∧
      (∀ d, anchor d ∈ drawingᶜ) ∧
      ∀ d f, (faceSuccessor rotation).SameCycle d f →
        segment ℝ (point f.fst) (point f.snd) ⊆ closure (connectedComponentIn drawingᶜ (anchor d)) := by
  obtain ⟨anchor, ha⟩ := contact_graph_right_side_anchors G point unit separated
  obtain ⟨rotation, orbit, same⟩ := contact_face_successor_preserves_component G point
    injective unit separated anchor (fun d => (ha d).2.2)
  refine ⟨rotation, anchor, orbit, (fun d => (ha d).1), ?_⟩
  intro d f hf
  rw [same d f hf]
  exact (ha f).2.1

/-- A complement component of a closed planar drawing has an
accumulation point on the drawing outside any countable exception
set, provided the drawing contains a point outside that set. -/
theorem component_closure_meets_drawing_away {drawing exceptions : Set ℂ} {x : ℂ}
    (closed : IsClosed drawing) (countable : exceptions.Countable)
    (hx : x ∈ drawingᶜ) (hxe : x ∉ exceptions)
    (existsDrawing : (drawing \ exceptions).Nonempty) :
    (closure (connectedComponentIn drawingᶜ x) ∩ (drawing \ exceptions)).Nonempty := by
  let C := connectedComponentIn drawingᶜ x
  have xIn : x ∈ C := mem_connectedComponentIn hx
  have openC : IsOpen C := closed.isOpen_compl.connectedComponentIn
  have relative : closure C ∩ drawingᶜ ⊆ C := by
    rintro q ⟨hq, houtside⟩
    have neigh := connectedComponentIn_mem_nhds (closed.isOpen_compl.mem_nhds houtside)
    obtain ⟨z, hz, hzC⟩ := mem_closure_iff_nhds.mp hq _ neigh
    have same := (connectedComponentIn_eq hzC).trans (connectedComponentIn_eq hz).symm
    change q ∈ connectedComponentIn drawingᶜ x
    rw [same]
    exact mem_connectedComponentIn houtside
  by_contra h
  have inside : closure C ∩ exceptionsᶜ ⊆ C := by
    rintro q ⟨hcl, hnot⟩
    apply relative
    refine ⟨hcl, fun hdraw => ?_⟩
    exact h ⟨q, hcl, hdraw, hnot⟩
  have rank : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two
  have hconn := (countable.isPathConnected_compl_of_one_lt_rank rank).isConnected.isPreconnected
  have all := hconn.subset_of_closure_inter_subset openC ⟨x, hxe, xIn⟩ inside
  obtain ⟨q, hq, hqe⟩ := existsDrawing
  exact connectedComponentIn_subset _ _ (all hqe) hq

/-- Every complement component of a nonempty finite unit-contact
drawing touches the interior of a contact edge. -/
theorem contact_component_closure_meets_edge_interior {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (point : V → ℂ) (unit : ∀ ⦃v w⦄, G.Adj v w → dist (point v) (point w) = 1)
    (separated : ∀ ⦃v w⦄, v ≠ w → 1 ≤ dist (point v) (point w))
    (incident : ∀ v, ∃ d : G.Dart, d.fst = v)
    (edge : G.Dart) {x : ℂ}
    (hx : x ∈ (⋃ e ∈ contactEdgePairs G point, segment ℝ e.1 e.2)ᶜ) :
    ∃ d : G.Dart, (closure (connectedComponentIn
      (⋃ e ∈ contactEdgePairs G point, segment ℝ e.1 e.2)ᶜ x) ∩
        openSegment ℝ (point d.fst) (point d.snd)).Nonempty := by
  let drawing := ⋃ e ∈ contactEdgePairs G point, segment ℝ e.1 e.2
  have closed : IsClosed drawing := by
    apply isClosed_biUnion_finset
    intro e _
    rw [segment_eq_image_lineMap]
    exact (isCompact_Icc.image (by rw [AffineMap.coe_lineMap]; fun_prop)).isClosed
  have verticesDrawn : range point ⊆ drawing := by
    rintro _ ⟨v, rfl⟩
    obtain ⟨d, hd⟩ := incident v
    exact Set.mem_iUnion₂.mpr ⟨(point d.fst, point d.snd),
      Finset.mem_image.mpr ⟨d, Finset.mem_univ _, rfl⟩, hd ▸ left_mem_segment ℝ _ _⟩
  let a := point edge.fst
  let b := point edge.snd
  let mid := AffineMap.lineMap a b (1 / 2 : ℝ)
  have hab : dist a b = 1 := unit edge.adj
  have ab : a ≠ b := by intro h; simp [h] at hab
  have hm : mid ∈ segment ℝ a b := by
    rw [segment_eq_image_lineMap]
    exact ⟨1 / 2, by norm_num, rfl⟩
  have notVertex : mid ∉ range point := by
    rintro ⟨v, hv⟩
    have sep (h : mid ≠ a) : 1 ≤ dist mid a := by
      rw [← hv]
      exact separated (fun he => h (hv ▸ congrArg point he))
    have ends := contact_segment_vertex hab sep hm
    simp [mid, ab] at ends
  have existsDrawing : (drawing \ range point).Nonempty :=
    ⟨mid, Set.mem_iUnion₂.mpr ⟨(a, b), Finset.mem_image.mpr ⟨edge, Finset.mem_univ _, rfl⟩, hm⟩,
      notVertex⟩
  obtain ⟨q, hq, hqd, hvertex⟩ := component_closure_meets_drawing_away closed
    (Set.finite_range point).countable hx (fun hv => hx (verticesDrawn hv)) existsDrawing
  obtain ⟨e, he, hseg⟩ := Set.mem_iUnion₂.mp hqd
  obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp he
  rw [← insert_endpoints_openSegment] at hseg
  simp only [Set.mem_insert_iff] at hseg
  rcases hseg with h | h | h
  · exact (hvertex ⟨d.fst, h.symm⟩).elim
  · exact (hvertex ⟨d.snd, h.symm⟩).elim
  · exact ⟨d, q, hq, h⟩

/-- The two normal strips and their common edge cover a neighborhood
of every interior parameter. A component accumulating at that
parameter must therefore be the component of one of the strips. -/
theorem accumulating_component_is_edge_side {drawing : Set ℂ} {a b x left right : ℂ}
    {l s r ε₁ ε₂ : ℝ} (hab : dist a b = 1) (hl : 0 ≤ l) (hr : r ≤ 1) (hs : s ∈ Ioo l r)
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (edgeIn : segment ℝ a b ⊆ drawing)
    (hacc : AffineMap.lineMap a b s ∈ closure (connectedComponentIn drawingᶜ x))
    (strip₁ : (fun z : ℝ × ℝ => AffineMap.lineMap a b z.1 +
        z.2 • (Complex.I * (b - a))) '' (Icc l r ×ˢ Ioo 0 ε₁) ⊆
          connectedComponentIn drawingᶜ left)
    (strip₂ : (fun z : ℝ × ℝ => AffineMap.lineMap a b z.1 +
        z.2 • (-(Complex.I * (b - a)))) '' (Icc l r ×ˢ Ioo 0 ε₂) ⊆
          connectedComponentIn drawingᶜ right) :
    connectedComponentIn drawingᶜ x = connectedComponentIn drawingᶜ left ∨
      connectedComponentIn drawingᶜ x = connectedComponentIn drawingᶜ right := by
  let u := b - a
  let coords := fun z : ℂ => (z - a) * conj u
  have hc : Continuous coords := by dsimp [coords]; fun_prop
  have normU : ‖u‖ = 1 := by rw [show u = b - a from rfl, ← dist_eq_norm, _root_.dist_comm b a, hab]
  have mulU : u * conj u = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, normU]
    norm_num
  have decode (z : ℂ) : a + (coords z).re • u + (coords z).im • (Complex.I * u) = z := by
    simp only [Complex.real_smul]
    calc
      _ = a + ((↑(coords z).re : ℂ) + ↑(coords z).im * Complex.I) * u := by ring
      _ = a + coords z * u := by rw [Complex.re_add_im]
      _ = a + (z - a) * (u * conj u) := by dsimp [coords]; ring
      _ = z := by rw [mulU, mul_one]; abel
  have center : coords (AffineMap.lineMap a b s) = (s : ℂ) := by
    dsimp [coords]
    rw [AffineMap.lineMap_apply_module', add_sub_cancel_right, Complex.real_smul]
    change (s : ℂ) * u * conj u = _
    rw [mul_assoc, mulU, mul_one]
  let neighborhood := {z : ℂ | (coords z).re ∈ Ioo l r ∧ (coords z).im ∈ Ioo (-ε₂) ε₁}
  have openN : IsOpen neighborhood :=
    (isOpen_Ioo.preimage (Complex.continuous_re.comp hc)).inter
      (isOpen_Ioo.preimage (Complex.continuous_im.comp hc))
  have centerIn : AffineMap.lineMap a b s ∈ neighborhood := by
    change (coords _).re ∈ Ioo l r ∧ (coords _).im ∈ Ioo (-ε₂) ε₁
    rw [center, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨hs, ⟨neg_lt_zero.mpr hε₂, hε₁⟩⟩
  obtain ⟨z, hz, hzC⟩ := mem_closure_iff_nhds.mp hacc neighborhood (openN.mem_nhds centerIn)
  have he := decode z
  have bounds : (coords z).re ∈ Icc l r := ⟨hz.1.1.le, hz.1.2.le⟩
  rcases lt_trichotomy (coords z).im 0 with hneg | hzero | hpos
  · have hin : z ∈ connectedComponentIn drawingᶜ right := by
      apply strip₂
      refine ⟨((coords z).re, -(coords z).im), ⟨bounds, ⟨neg_pos.mpr hneg, ?_⟩⟩, ?_⟩
      · linarith [hz.2.1]
      · dsimp only
        rw [AffineMap.lineMap_apply_module', add_comm _ a, neg_smul, smul_neg, neg_neg]
        exact he
    exact Or.inr ((connectedComponentIn_eq hzC).trans (connectedComponentIn_eq hin).symm)
  · have on : z ∈ segment ℝ a b := by
      rw [segment_eq_image_lineMap]
      refine ⟨(coords z).re, ⟨hl.trans bounds.1, bounds.2.trans hr⟩, ?_⟩
      rw [hzero, zero_smul, add_zero] at he
      rw [AffineMap.lineMap_apply_module', add_comm _ a]
      exact he
    exact (connectedComponentIn_subset _ _ hzC (edgeIn on)).elim
  · have hin : z ∈ connectedComponentIn drawingᶜ left := by
      apply strip₁
      refine ⟨((coords z).re, (coords z).im), ⟨bounds, ⟨hpos, hz.2.2⟩⟩, ?_⟩
      dsimp only
      rw [AffineMap.lineMap_apply_module', add_comm _ a]
      exact he
    exact Or.inl ((connectedComponentIn_eq hzC).trans (connectedComponentIn_eq hin).symm)

/-- A component touching an edge interior takes one of that edge's two labels. -/
theorem contact_component_at_edge {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (point : V → ℂ) (unit : ∀ ⦃v w⦄, G.Adj v w → dist (point v) (point w) = 1)
    (separated : ∀ ⦃v w⦄, v ≠ w → 1 ≤ dist (point v) (point w))
    (anchor : G.Dart → ℂ) :
    let drawing := ⋃ e ∈ contactEdgePairs G point, segment ℝ e.1 e.2
    (∀ d : G.Dart, ∀ s ∈ Ioo (0 : ℝ) 1, ∃ ε : ℝ, 0 < ε ∧
      ∀ t ∈ Ioo 0 ε,
        AffineMap.lineMap (point d.fst) (point d.snd) s +
          t • (-(Complex.I * (point d.snd - point d.fst))) ∈
            connectedComponentIn drawingᶜ (anchor d)) →
    ∀ (x : ℂ) (d : G.Dart) (q : ℂ), q ∈ closure (connectedComponentIn drawingᶜ x) →
      q ∈ openSegment ℝ (point d.fst) (point d.snd) →
      connectedComponentIn drawingᶜ x = connectedComponentIn drawingᶜ (anchor d.symm) ∨
      connectedComponentIn drawingᶜ x = connectedComponentIn drawingᶜ (anchor d) := by
  intro drawing side x d q hq hqEdge
  let a := point d.fst
  let b := point d.snd
  obtain ⟨s, hs, rfl⟩ := (openSegment_eq_image_lineMap ℝ a b).subset hqEdge
  obtain ⟨rest, union, unitRest, other, sep⟩ := contact_edge_rest G point unit separated d
  let l := s / 2
  let r := (s + 1) / 2
  have hl : 0 < l := half_pos hs.1
  have hr : r < 1 := by dsimp [r]; linarith [hs.2]
  have hs' : s ∈ Ioo l r := ⟨by dsimp [l]; linarith [hs.1], by dsimp [r]; linarith [hs.2]⟩
  have hab : dist a b = 1 := unit d.adj
  have hne : b - a ≠ 0 := sub_ne_zero.mpr (by intro h; simp [h] at hab)
  let n := Complex.I * (b - a)
  have hn : n ≠ 0 := mul_ne_zero Complex.I_ne_zero hne
  have ortho : ⟪b - a, n⟫_ℝ = 0 := real_inner_I_smul_self ℂ (b - a)
  have stripIn (normal y : ℂ) (hN : normal ≠ 0) (hO : ⟪b - a, normal⟫_ℝ = 0)
      (near : ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Ioo 0 ε,
        AffineMap.lineMap a b s + t • normal ∈ connectedComponentIn drawingᶜ y) :
      ∃ δ > 0, (fun z : ℝ × ℝ => AffineMap.lineMap a b z.1 + z.2 • normal) ''
        (Icc l r ×ˢ Ioo 0 δ) ⊆ connectedComponentIn drawingᶜ y := by
    obtain ⟨δ, hδ, conn, free⟩ :=
      contact_edge_side_strip rest hab hN hO unitRest other sep hl (hs'.1.trans hs'.2).le hr
    rw [union] at free
    obtain ⟨ε, hε, near⟩ := near
    let t := min δ ε / 2
    have ht : 0 < t := half_pos (lt_min hδ hε)
    have htδ : t < δ := by dsimp [t]; linarith [min_le_left δ ε]
    have htε : t < ε := by dsimp [t]; linarith [min_le_right δ ε]
    have sample := near t ⟨ht, htε⟩
    refine ⟨δ, hδ, ?_⟩
    rw [connectedComponentIn_eq sample]
    exact conn.isPreconnected.subset_connectedComponentIn
      ⟨(s, t), ⟨⟨hs'.1.le, hs'.2.le⟩, ⟨ht, htδ⟩⟩, rfl⟩ free
  have back : ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Ioo 0 ε,
      AffineMap.lineMap a b s + t • n ∈ connectedComponentIn drawingᶜ (anchor d.symm) := by
    have hr := side d.symm (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    change ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Ioo 0 ε,
      AffineMap.lineMap b a (1 - s) + t • (-(Complex.I * (a - b))) ∈
        connectedComponentIn drawingᶜ (anchor d.symm) at hr
    rw [AffineMap.lineMap_apply_one_sub, show -(Complex.I * (a - b)) = n by dsimp [n]; ring] at hr
    exact hr
  obtain ⟨δ₁, hδ₁, strip₁⟩ := stripIn n (anchor d.symm) hn ortho back
  obtain ⟨δ₂, hδ₂, strip₂⟩ :=
    stripIn (-n) (anchor d) (neg_ne_zero.mpr hn)
      (by rw [inner_neg_right, ortho, neg_zero]) (side d s hs)
  have edgeIn : segment ℝ a b ⊆ drawing := by
    exact subset_union_left.trans union.subset
  rcases accumulating_component_is_edge_side hab hl.le hr.le hs' hδ₁ hδ₂ edgeIn hq
      strip₁ strip₂ with h | h
  · exact .inl h
  · exact .inr h

/-- Every complement component receives a dart's right-side label.
The two sides of the edge found in the boundary correspond to its
two orientations. -/
theorem contact_component_has_dart {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (point : V → ℂ) (unit : ∀ ⦃v w⦄, G.Adj v w → dist (point v) (point w) = 1)
    (separated : ∀ ⦃v w⦄, v ≠ w → 1 ≤ dist (point v) (point w))
    (incident : ∀ v, ∃ d : G.Dart, d.fst = v) (edge : G.Dart)
    (anchor : G.Dart → ℂ) :
    let drawing := ⋃ e ∈ contactEdgePairs G point, segment ℝ e.1 e.2
    (∀ d : G.Dart, ∀ s ∈ Ioo (0 : ℝ) 1, ∃ ε : ℝ, 0 < ε ∧
      ∀ t ∈ Ioo 0 ε,
        AffineMap.lineMap (point d.fst) (point d.snd) s +
          t • (-(Complex.I * (point d.snd - point d.fst))) ∈
            connectedComponentIn drawingᶜ (anchor d)) →
    ∀ x ∈ drawingᶜ, ∃ d : G.Dart,
      connectedComponentIn drawingᶜ x = connectedComponentIn drawingᶜ (anchor d) := by
  intro drawing side x hx
  obtain ⟨d, q, hq, hqEdge⟩ :=
    contact_component_closure_meets_edge_interior G point unit separated incident edge hx
  rcases contact_component_at_edge G point unit separated anchor side x d q hq hqEdge with h | h
  · exact ⟨d.symm, h⟩
  · exact ⟨d, h⟩

/-- The face walks of a finite unit-contact drawing surject onto its
complement components. No injectivity of this assignment is assumed. -/
theorem contact_face_components_surjective {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (point : V → ℂ) (injective : Function.Injective point)
    (unit : ∀ ⦃v w⦄, G.Adj v w → dist (point v) (point w) = 1)
    (separated : ∀ ⦃v w⦄, v ≠ w → 1 ≤ dist (point v) (point w))
    (incident : ∀ v, ∃ d : G.Dart, d.fst = v) (edge : G.Dart) :
    let drawing := ⋃ e ∈ contactEdgePairs G point, segment ℝ e.1 e.2
    ∃ (rotation : ∀ v, Equiv.Perm (G.neighborSet v)) (anchor : G.Dart → ℂ),
      (∀ v (x y : G.neighborSet v), ∃ n : ℕ, (rotation v)^[n] x = y) ∧
      (∀ d, anchor d ∈ drawingᶜ) ∧
      (∀ d f, (faceSuccessor rotation).SameCycle d f →
        connectedComponentIn drawingᶜ (anchor d) = connectedComponentIn drawingᶜ (anchor f)) ∧
      (∀ x ∈ drawingᶜ, ∃ d, connectedComponentIn drawingᶜ x =
        connectedComponentIn drawingᶜ (anchor d)) := by
  obtain ⟨anchor, ha⟩ := contact_graph_right_side_anchors G point unit separated
  obtain ⟨rotation, orbit, same⟩ := contact_face_successor_preserves_component G point
    injective unit separated anchor (fun d => (ha d).2.2)
  exact ⟨rotation, anchor, orbit, (fun d => (ha d).1), same,
    contact_component_has_dart G point unit separated incident edge anchor (fun d => (ha d).2.2)⟩



end Erdos99Local


namespace Erdos99Local

open SimpleGraph Set

/-- Index the simple path from the second endpoint back to the first.
Cyclic successor follows only old edges except at the wrap, which
is the proposed edge. -/
theorem reachable_closing_polygon {V : Type*} (G : SimpleGraph V)
    {a b : V} (reachable : G.Reachable b a) :
    ∃ (n : ℕ) (vertices : Fin (n + 1) → V), Function.Injective vertices ∧
      vertices (Fin.last n) = a ∧ vertices (finRotate (n + 1) (Fin.last n)) = b ∧
      ∀ i ≠ Fin.last n, G.Adj (vertices i) (vertices (finRotate (n + 1) i)) := by
  obtain ⟨p, path⟩ := reachable.exists_isPath
  let vertices (i : Fin (p.length + 1)) := p.getVert i.val
  refine ⟨p.length, vertices, ?_, ?_, ?_, ?_⟩
  · intro i j h
    let idx : Fin (p.length + 1) ≃ Fin p.support.length :=
      finCongr p.length_support.symm
    apply idx.injective
    apply List.nodup_iff_injective_getElem.mp path.support_nodup
    change p.support[(idx i).val] = p.support[(idx j).val]
    rw [Walk.support_getElem_eq_getVert, Walk.support_getElem_eq_getVert]
    exact h
  · exact p.getVert_of_length_le le_rfl
  · have zero : finRotate (p.length + 1) (Fin.last p.length) = 0 := by
      apply Fin.ext
      rw [coe_finRotate, if_pos rfl]
      rfl
    rw [zero]
    exact p.getVert_zero
  · intro i hi
    change G.Adj (p.getVert i.val) (p.getVert (finRotate (p.length + 1) i).val)
    rw [coe_finRotate_of_ne_last hi]
    exact p.adj_getVert_succ (Fin.val_lt_last hi)

/-- Strict growth of the complement-component count when adding a
segment to a geometric graph that already connects its endpoints.
The new segment has an interior point in the old complement, and
all old edge segments are excluded from that complement. -/
theorem reachable_edge_insertion_increases_components {V : Type*} (G : SimpleGraph V)
    (point : V → ℂ) {a b : V} {s : ℝ} {old : Set ℂ}
    (reachable : G.Reachable b a) (hopen : IsOpen old)
    (hs : s ∈ Ioo (0 : ℝ) 1) (hab : point a ≠ point b)
    (hfree : AffineMap.lineMap (point a) (point b) s ∈ old)
    (edgeAbsent : ∀ ⦃u w⦄, G.Adj u w → segment ℝ (point u) (point w) ⊆ oldᶜ)
    [Finite (componentFamily old)]
    [Finite (componentFamily (old ∩ (segment ℝ (point a) (point b))ᶜ))] :
    Nat.card (componentFamily old) <
      Nat.card (componentFamily (old ∩ (segment ℝ (point a) (point b))ᶜ)) := by
  obtain ⟨n, vertices, _, first, last, adj⟩ := reachable_closing_polygon G reachable
  let i := Fin.last n
  let next := finRotate (n + 1)
  have oldSeg (j : Fin (n + 1)) (hj : j ≠ i) :
      segment ℝ (point (vertices j)) (point (vertices (next j))) ⊆ oldᶜ :=
    edgeAbsent (adj j hj)
  have hEdge : (point ∘ vertices) i ≠ (point ∘ vertices) (next i) := by
    change point (vertices (Fin.last n)) ≠ point (vertices (finRotate (n + 1) (Fin.last n)))
    rwa [first, last]
  have eqSeg : segment ℝ ((point ∘ vertices) i) ((point ∘ vertices) (next i)) =
      segment ℝ (point a) (point b) := by
    change segment ℝ (point (vertices (Fin.last n))) (point (vertices (finRotate _ (Fin.last n)))) = _
    rw [first, last]
  have eqPoint : AffineMap.lineMap ((point ∘ vertices) i) ((point ∘ vertices) (next i)) s =
      AffineMap.lineMap (point a) (point b) s := by
    change AffineMap.lineMap (point (vertices (Fin.last n)))
      (point (vertices (finRotate _ (Fin.last n)))) s = _
    rw [first, last]
  have excluded : old ∩ (segment ℝ ((point ∘ vertices) i) ((point ∘ vertices) (next i)))ᶜ ⊆
      (⋃ j, segment ℝ ((point ∘ vertices) j) ((point ∘ vertices) (next j)))ᶜ := by
    intro z hz hpoly
    obtain ⟨j, hj⟩ := mem_iUnion.mp hpoly
    by_cases h : j = i
    · exact hz.2 (h ▸ hj)
    · exact oldSeg j h hj hz.1
  let _ : Finite (componentFamily
      (old ∩ (segment ℝ ((point ∘ vertices) i) ((point ∘ vertices) (next i)))ᶜ)) := by
    rw [eqSeg]
    infer_instance
  have increase := polygon_edge_insertion_increases_components (point ∘ vertices) next i
    hopen hs hEdge (eqPoint.symm ▸ hfree)
    (fun j hj h => oldSeg j hj h (eqPoint.symm ▸ hfree)) excluded
  simpa only [eqSeg] using increase

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (point : V → ℂ)

def contactDrawing : Set ℂ :=
  ⋃ e ∈ contactEdgePairs G point, segment ℝ e.1 e.2

theorem finite_contact_components (injective : Function.Injective point)
    (unit : ∀ ⦃v w⦄, G.Adj v w → dist (point v) (point w) = 1)
    (separated : ∀ ⦃v w⦄, v ≠ w → 1 ≤ dist (point v) (point w))
    (incident : ∀ v, ∃ d : G.Dart, d.fst = v) (edge : G.Dart) :
    Finite (componentFamily (contactDrawing G point)ᶜ) := by
  obtain ⟨_, anchor, _, outside, _, covers⟩ :=
    contact_face_components_surjective G point injective unit separated incident edge
  let f : G.Dart → componentFamily (contactDrawing G point)ᶜ := fun d =>
    ⟨connectedComponentIn _ (anchor d), ⟨⟨anchor d, outside d⟩, rfl⟩⟩
  apply Finite.of_surjective f
  rintro ⟨_, ⟨x, rfl⟩⟩
  obtain ⟨d, hd⟩ := covers x x.property
  exact ⟨d, Subtype.ext hd.symm⟩

theorem mem_contactDrawing {z : ℂ} : z ∈ contactDrawing G point ↔
    ∃ u v, G.Adj u v ∧ z ∈ segment ℝ (point u) (point v) := by
  constructor
  · intro hz
    obtain ⟨e, he, h⟩ := mem_iUnion₂.mp hz
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp he
    exact ⟨_, _, d.adj, h⟩
  · rintro ⟨u, v, huv, h⟩
    exact mem_iUnion₂.mpr ⟨(point u, point v),
      Finset.mem_image.mpr ⟨⟨(u,v), huv⟩, Finset.mem_univ _, rfl⟩, h⟩

/-- Adding a missing unit edge between connected vertices of a finite
contact drawing with no isolated vertices creates at least one region. -/
theorem contact_insertion_increases_components (H : SimpleGraph V) [DecidableRel H.Adj]
    {a b : V} (reachable : G.Reachable b a) (missing : ¬ G.Adj a b)
    (added : ∀ u v, H.Adj u v ↔ G.Adj u v ∨ (u = a ∧ v = b) ∨ (u = b ∧ v = a))
    (unit : ∀ ⦃v w⦄, H.Adj v w → dist (point v) (point w) = 1)
    (separated : ∀ ⦃v w⦄, v ≠ w → 1 ≤ dist (point v) (point w))
    (incident : ∀ v, ∃ w, G.Adj v w) :
    Nat.card (componentFamily (contactDrawing G point)ᶜ) <
      Nat.card (componentFamily (contactDrawing H point)ᶜ) := by
  have sub : G ≤ H := fun u v h => (added u v).mpr (.inl h)
  have ab := (added a b).mpr (.inr (.inl ⟨rfl,rfl⟩))
  have inj : Function.Injective point := by
    intro x y he
    by_contra h
    have bad := separated h
    norm_num [he] at bad
  have inc (K : SimpleGraph V) (hk : G ≤ K) (v : V) : ∃ d : K.Dart, d.fst = v := by
    obtain ⟨w, hw⟩ := incident v
    exact ⟨⟨(v,w), hk hw⟩, rfl⟩
  obtain ⟨d, _⟩ := inc G le_rfl a
  have oldUnit : ∀ ⦃u v⦄, G.Adj u v → dist (point u) (point v) = 1 :=
    fun _ _ h => unit (sub h)
  have finiteOld := finite_contact_components G point inj oldUnit separated (inc G le_rfl) d
  have eq : (contactDrawing H point)ᶜ =
      (contactDrawing G point)ᶜ ∩ (segment ℝ (point a) (point b))ᶜ := by
    rw [← compl_union]
    congr 1
    ext z
    simp only [mem_union, mem_contactDrawing, added]
    constructor
    · rintro ⟨u,v,h|⟨rfl,rfl⟩|⟨rfl,rfl⟩,hz⟩
      · exact .inl ⟨u,v,h,hz⟩
      · exact .inr hz
      · right; rwa [segment_symm]
    · rintro (⟨u,v,h,hz⟩|hz)
      · exact ⟨u,v,.inl h,hz⟩
      · exact ⟨a,b,.inr (.inl ⟨rfl,rfl⟩),hz⟩
  have finiteNew : Finite (componentFamily
      ((contactDrawing G point)ᶜ ∩ (segment ℝ (point a) (point b))ᶜ)) := by
    rw [← eq]
    exact finite_contact_components H point inj unit separated (inc H sub) ⟨(a,b),ab⟩
  have closed : IsClosed (contactDrawing G point) := by
    apply isClosed_biUnion_finset
    intro e _
    rw [segment_eq_image_lineMap]
    exact (isCompact_Icc.image (by rw [AffineMap.coe_lineMap]; fun_prop)).isClosed
  rw [eq]
  apply reachable_edge_insertion_increases_components G point reachable closed.isOpen_compl
    (s := 1/2) (by constructor <;> norm_num) (inj.ne ab.ne)
  · intro hit
    obtain ⟨u,v,h,hz⟩ := (mem_contactDrawing G point).mp hit
    have meet := (contact_segments_meet_at_vertex (unit ab) (oldUnit h) (by
      intro x hx y hy ne
      simp only [mem_insert_iff, mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        exact separated (fun e => ne (congrArg point e))) (by
      simp only [inj.eq_iff]
      rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · exact missing h
      · exact missing h.symm) (by
      rw [segment_eq_image_lineMap]
      exact ⟨1/2, by constructor <;> norm_num, rfl⟩) hz).1
    norm_num [inj.ne ab.ne] at meet
  · intro u v h z hz
    exact fun outside => outside ((mem_contactDrawing G point).mpr ⟨u,v,h,hz⟩)


/-- Euler's lower bound for connected straight-line contact drawings.
A maximal connected subgraph satisfying the bound contains every edge,
since a missing edge increases both sides by at least the required amount. -/
theorem contact_component_lower_bound [Nontrivial V] (conn : G.Connected)
    (unit : ∀ ⦃v w⦄, G.Adj v w → dist (point v) (point w) = 1)
    (separated : ∀ ⦃v w⦄, v ≠ w → 1 ≤ dist (point v) (point w)) :
    G.edgeFinset.card + 2 ≤ Fintype.card V +
      Nat.card (componentFamily (contactDrawing G point)ᶜ) := by
  classical
  let good : Set (SimpleGraph V) := {K | K ≤ G ∧ K.Connected ∧
    K.edgeFinset.card + 2 ≤ Fintype.card V +
      Nat.card (componentFamily (contactDrawing K point)ᶜ)}
  have seed : good.Nonempty := by
    obtain ⟨T, sub, tree⟩ := conn.exists_isTree_le
    refine ⟨T, sub, tree.connected, ?_⟩
    have inc (v : V) : ∃ d : T.Dart, d.fst = v := by
      obtain ⟨w, hw⟩ := tree.connected.preconnected.exists_adj_of_nontrivial v
      exact ⟨⟨(v,w), hw⟩, rfl⟩
    obtain ⟨v⟩ := conn.nonempty
    obtain ⟨d, _⟩ := inc v
    have inj : Function.Injective point := by
      intro x y he
      by_contra h
      have bad := separated h
      norm_num [he] at bad
    have tu : ∀ ⦃u w⦄, T.Adj u w → dist (point u) (point w) = 1 :=
      fun _ _ h => unit (sub h)
    have fin := finite_contact_components T point inj tu separated inc d
    obtain ⟨_, anchor, _, out, _, _⟩ :=
      contact_face_components_surjective T point inj tu separated inc d
    have inhabited : Nonempty (componentFamily (contactDrawing T point)ᶜ) :=
      ⟨⟨connectedComponentIn _ (anchor d), ⟨⟨anchor d, out d⟩, rfl⟩⟩⟩
    have pos := Nat.card_pos (α := componentFamily (contactDrawing T point)ᶜ)
    have count := tree.card_edgeFinset
    omega
  obtain ⟨K, ⟨sub, connected, bound⟩, maximal⟩ := good.toFinite.exists_maximal seed
  have eq : K = G := by
    refine le_antisymm sub ?_
    intro a b hab
    by_contra missing
    let H := K ⊔ edge a b
    have le : K ≤ H := le_sup_left
    have upper : H ≤ G := sup_le sub ((edge_le_iff G).mpr (.inr hab))
    have added (u v : V) : H.Adj u v ↔ K.Adj u v ∨ (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by
      simp only [H, sup_adj, edge_adj]
      have ne := hab.ne
      grind
    have increase := contact_insertion_increases_components K point H
      (connected b a) missing added (fun _ _ h => unit (upper h)) separated
      connected.preconnected.exists_adj_of_nontrivial
    have more : H.edgeFinset.card = K.edgeFinset.card + 1 :=
      K.card_edgeFinset_sup_edge missing hab.ne
    have next : H ∈ good := by
      refine ⟨upper, connected.mono le, ?_⟩
      have step : H.edgeFinset.card + 2 ≤ Fintype.card V +
          Nat.card (componentFamily (contactDrawing H point)ᶜ) := by omega
      convert! step using 2 <;> congr 6
      exact Subsingleton.elim _ _
    exact missing (maximal next le ((added a b).mpr (.inr (.inl ⟨rfl,rfl⟩))))
  subst K
  convert! bound


end Erdos99Local


namespace Erdos99Local

open SimpleGraph Finset

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Vertex differences are orthogonal to functions constant on face walks. -/
theorem sum_vertex_face (rotation : ∀ v, Equiv.Perm (G.neighborSet v))
    (p : V → ℝ) (q : G.Dart → ℝ) (step : ∀ d, q (faceSuccessor rotation d) = q d) :
    ∑ d : G.Dart, (p d.fst - p d.snd) * q d = 0 := by
  simp only [sub_mul, sum_sub_distrib]
  have h := Equiv.sum_comp (faceSuccessor rotation) (fun d => p d.fst * q d)
  simp only [step, faceSuccessor_fst] at h
  exact sub_eq_zero.mpr h.symm

/-- A face difference orthogonal to its defining label vanishes. -/
theorem zero_face_difference (g q : G.Dart → ℝ)
    (rev : ∀ d, g d.symm = -g d)
    (h : ∀ d, g d = q d - q d.symm)
    (zero : ∑ d, g d * q d = 0) : ∀ d, g d = 0 := by
  have flip := Equiv.sum_comp (Dart.symm_involutive (G := G)).toPerm (fun d => g d * q d)
  have other : ∑ d, g d * q d.symm = 0 := by
    change ∑ d : G.Dart, g d.symm * q d.symm = ∑ d, g d * q d at flip
    simpa only [rev, neg_mul, sum_neg_distrib, zero, neg_eq_zero] using flip
  have sq : ∑ d, (g d)^2 = 0 := by
    calc
      _ = ∑ d, g d * (q d - q d.symm) := by
        apply sum_congr rfl
        intro d _
        rw [← h, pow_two]
      _ = 0 := by simp only [mul_sub, sum_sub_distrib, zero, other, sub_zero]
  intro d
  exact sq_eq_zero_iff.mp
    ((sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp sq d (mem_univ _))

/-- A vertex difference that is also a face difference vanishes. -/
theorem zero_common_difference (rotation : ∀ v, Equiv.Perm (G.neighborSet v))
    (p : V → ℝ) (q : G.Dart → ℝ) (step : ∀ d, q (faceSuccessor rotation d) = q d)
    (h : ∀ d : G.Dart, p d.fst - p d.snd = q d - q d.symm) :
    ∀ d : G.Dart, p d.fst = p d.snd := by
  let g (d : G.Dart) := p d.fst - p d.snd
  have zero : ∑ d, g d * q d = 0 := sum_vertex_face rotation p q step
  exact fun d => sub_eq_zero.mp (zero_face_difference g q
    (fun _ => (neg_sub _ _).symm) h zero d)

omit [Fintype V] [DecidableRel G.Adj] in
/-- A label constant under face successor and reversal is constant on
all darts, by transitivity at vertices and connectivity. -/
theorem dart_label_constant (conn : G.Connected)
    (rotation : ∀ v, Equiv.Perm (G.neighborSet v))
    (orbit : ∀ v (x y : G.neighborSet v), ∃ n : ℕ, (rotation v)^[n] x = y)
    (q : G.Dart → ℝ) (step : ∀ d, q (faceSuccessor rotation d) = q d)
    (rev : ∀ d, q d = q d.symm) (a b : G.Dart) : q a = q b := by
  have localEq (v : V) (x y : G.neighborSet v) :
      q (G.dartOfNeighborSet v x) = q (G.dartOfNeighborSet v y) := by
    obtain ⟨n, rfl⟩ := orbit v x y
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans ((rev _).trans (step _).symm)
  have same (d e : G.Dart) (h : d.fst = e.fst) : q d = q e := by
    rcases d with ⟨⟨u,v⟩,hu⟩
    rcases e with ⟨⟨w,z⟩,hw⟩
    change u = w at h
    subst w
    exact localEq u ⟨v,hu⟩ ⟨z,hw⟩
  have travel {u v : V} (walk : G.Walk u v) (d : G.Dart) (hd : d.fst = u)
      (hv : b.fst = v) : q d = q b := by
    induction walk generalizing d with
    | nil => exact same d b (hd.trans hv.symm)
    | @cons x y z h _ ih =>
      let e : G.Dart := ⟨(x,y),h⟩
      exact (same d e hd).trans ((rev e).trans (ih e.symm rfl hv))
  exact travel (conn a.fst b.fst).some a rfl rfl


/-- The vertex and face differences, together with a symmetric edge
value, embed into dart functions once two additive constants are fixed. -/
theorem rotation_euler_upper (conn : G.Connected)
    (rotation : ∀ v, Equiv.Perm (G.neighborSet v))
    (orbit : ∀ v (x y : G.neighborSet v), ∃ n : ℕ, (rotation v)^[n] x = y)
    {C : Type*} [Fintype C] (region : G.Dart → C) (onto : Function.Surjective region)
    (step : ∀ d, region (faceSuccessor rotation d) = region d)
    (base : G.Dart) :
    Fintype.card V + Fintype.card C ≤ G.edgeFinset.card + 2 ∧
    (G.edgeFinset.card + 2 ≤ Fintype.card V + Fintype.card C →
      ∀ w : G.Dart → ℝ, (∀ d, w d.symm = -w d) →
      ∃ (p : V → ℝ) (q : C → ℝ), q (region base) = 0 ∧
        ∀ d : G.Dart, p d.fst - p d.snd - w d = q (region d) - q (region d.symm)) := by
  classical
  let edge (d : G.Dart) : G.edgeSet := ⟨d.edge, d.edge_mem⟩
  let L : ((V → ℝ) × (C → ℝ) × (G.edgeSet → ℝ)) →ₗ[ℝ] ((G.Dart → ℝ) × ℝ × ℝ) :=
    { toFun := fun x => (fun d => x.1 d.fst - x.1 d.snd -
          (x.2.1 (region d) - x.2.1 (region d.symm)) + x.2.2 (edge d),
        x.1 base.fst, x.2.1 (region base))
      map_add' := by
        intro x y
        apply Prod.ext
        · funext d; simp; ring
        · rfl
      map_smul' := by
        intro r x
        apply Prod.ext
        · funext d; simp; ring
        · rfl }
  have inj : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨p,q,z⟩ h
    have eq (d : G.Dart) :
        p d.fst - p d.snd - (q (region d) - q (region d.symm)) + z (edge d) = 0 :=
      congrArg (fun x => x.1 d) h
    have zp : p base.fst = 0 := congrArg (fun x => x.2.1) h
    have zq : q (region base) = 0 := congrArg (fun x => x.2.2) h
    have ze (d : G.Dart) : z (edge d) = 0 := by
      have flip := eq d.symm
      rw [show edge d.symm = edge d from Subtype.ext d.edge_symm] at flip
      change p d.snd - p d.fst - (q (region d.symm) - q (region d)) + z (edge d) = 0 at flip
      linarith [eq d]
    have diff (d : G.Dart) : p d.fst - p d.snd = q (region d) - q (region d.symm) := by
      linarith [eq d, ze d]
    have qs (d : G.Dart) : q (region (faceSuccessor rotation d)) = q (region d) :=
      congrArg q (step d)
    have flat := zero_common_difference rotation p (q ∘ region) qs diff
    have walkEq {a b : V} (w : G.Walk a b) : p a = p b := by
      induction w with
      | nil => rfl
      | cons h _ ih => exact (flat ⟨(_, _), h⟩).trans ih
    have rev (d : G.Dart) : q (region d) = q (region d.symm) := by
      linarith [flat d, diff d]
    have ep : p = 0 := funext fun v => (walkEq (conn v base.fst).some).trans zp
    have eq' : q = 0 := by
      funext c
      obtain ⟨d, rfl⟩ := onto c
      exact (dart_label_constant conn rotation orbit (q ∘ region) qs rev d base).trans zq
    have ez : z = 0 := by
      funext e
      rcases e with ⟨e, he⟩
      induction e using Sym2.inductionOn with
      | _ a b => exact ze ⟨(a,b),he⟩
    rw [ep, eq', ez]
    rfl
  have dim := LinearMap.finrank_le_finrank_of_injective inj
  simp only [Module.finrank_prod, Module.finrank_pi, Module.finrank_self,
    G.dart_card_eq_twice_card_edges, G.card_edgeSet] at dim
  refine ⟨by omega, ?_⟩
  intro lower w rev
  have sur : Function.Surjective L := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank _).mp inj
    simp only [Module.finrank_prod, Module.finrank_pi, Module.finrank_self,
      G.dart_card_eq_twice_card_edges, G.card_edgeSet]
    omega
  obtain ⟨⟨p,q,z⟩, h⟩ := sur (w,0,0)
  have eq (d : G.Dart) :
      p d.fst - p d.snd - (q (region d) - q (region d.symm)) + z (edge d) = w d :=
    congrArg (fun x => x.1 d) h
  refine ⟨p, q, congrArg (fun x => x.2.2) h, fun d => ?_⟩
  have flip := eq d.symm
  rw [show edge d.symm = edge d from Subtype.ext d.edge_symm, rev] at flip
  change p d.snd - p d.fst - (q (region d.symm) - q (region d)) + z (edge d) = -w d at flip
  linarith [eq d]


/-- If two walks carry one label, assigning a fresh label to just one
walk violates the upper bound. -/
theorem one_walk_per_region (conn : G.Connected)
    (rotation : ∀ v, Equiv.Perm (G.neighborSet v))
    (orbit : ∀ v (x y : G.neighborSet v), ∃ n : ℕ, (rotation v)^[n] x = y)
    {C : Type*} [Fintype C] (region : G.Dart → C) (onto : Function.Surjective region)
    (step : ∀ d, region (faceSuccessor rotation d) = region d)
    (same : ∀ d e, (faceSuccessor rotation).SameCycle d e → region d = region e)
    (lower : G.edgeFinset.card + 2 ≤ Fintype.card V + Fintype.card C)
    (a b : G.Dart) (eq : region a = region b) : (faceSuccessor rotation).SameCycle a b := by
  classical
  by_contra diff
  let f := faceSuccessor rotation
  let split (d : G.Dart) : Option C := if f.SameCycle a d then none else some (region d)
  have covers : Function.Surjective split := by
    rintro (_ | c)
    · exact ⟨a, by simp [split, Equiv.Perm.SameCycle.rfl]⟩
    · obtain ⟨d, rfl⟩ := onto c
      by_cases h : f.SameCycle a d
      · exact ⟨b, by rw [← same a d h, eq]; simp [split, f, diff]⟩
      · exact ⟨d, by simp [split, h]⟩
  have stable (d : G.Dart) : split (faceSuccessor rotation d) = split d := by
    simp [split, f, Equiv.Perm.sameCycle_apply_right, step]
  have upper := (rotation_euler_upper conn rotation orbit split covers stable a).1
  rw [Fintype.card_option] at upper
  omega


/-- A signed dart weight that cancels on opposite sides of every
non-exterior quadrilateral integrates to a vertex potential. -/
theorem integrate_dart_weight (conn : G.Connected)
    (rotation : ∀ v, Equiv.Perm (G.neighborSet v))
    (orbit : ∀ v (x y : G.neighborSet v), ∃ n : ℕ, (rotation v)^[n] x = y)
    {C : Type*} [Fintype C] (region : G.Dart → C) (onto : Function.Surjective region)
    (step : ∀ d, region (faceSuccessor rotation d) = region d)
    (lower : G.edgeFinset.card + 2 ≤ Fintype.card V + Fintype.card C)
    (outer : C) (w : G.Dart → ℝ) (rev : ∀ d, w d.symm = -w d)
    (cancel : ∀ d, region d ≠ outer → w (faceSuccessor rotation (faceSuccessor rotation d)) = -w d) :
    ∃ p : V → ℝ, ∀ d : G.Dart, p d.fst - p d.snd = w d := by
  obtain ⟨base, rfl⟩ := onto outer
  obtain ⟨p,q,z,h⟩ := (rotation_euler_upper conn rotation orbit region onto step base).2 lower w rev
  let f := faceSuccessor rotation
  let Q := q ∘ region
  have stable (d : G.Dart) : Q (f d) = Q d := congrArg q (step d)
  have orth : ∑ d, w d * Q d = 0 := by
    have swap (d : G.Dart) : w (f (f d)) * Q (f (f d)) = -(w d * Q d) := by
      rw [stable, stable]
      by_cases he : region d = region base
      · simp [Q, he, z]
      · rw [show w (f (f d)) = -w d from cancel d he, neg_mul]
    have perm := Equiv.sum_comp (f.trans f) (fun d => w d * Q d)
    change ∑ d, w (f (f d)) * Q (f (f d)) = ∑ d, w d * Q d at perm
    simp only [swap, sum_neg_distrib] at perm
    linarith
  let g (d : G.Dart) := p d.fst - p d.snd - w d
  have flip (d : G.Dart) : g d.symm = -g d := by
    change p d.snd - p d.fst - w d.symm = -(p d.fst - p d.snd - w d)
    rw [rev]; ring
  have zero : ∑ d, g d * Q d = 0 := by
    simp only [g, sub_mul, sum_sub_distrib]
    have aux := sum_vertex_face rotation p Q stable
    simp only [sub_mul, sum_sub_distrib] at aux
    linarith
  exact ⟨p, fun d => sub_eq_zero.mp (zero_face_difference g Q flip h zero d)⟩

end Erdos99Local


namespace Erdos99Local

open SimpleGraph Finset

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- Every nonempty union of face walks uses at least four darts.
If it has exactly four, it is one simple quadrilateral. -/
theorem region_four_darts (conn : G.Connected) (size : 4 ≤ Fintype.card V)
    (free : ¬ ∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a)
    (rotation : ∀ v, Equiv.Perm (G.neighborSet v))
    (orbit : ∀ v (x y : G.neighborSet v), ∃ n : ℕ, (rotation v)^[n] x = y)
    (S : Finset G.Dart) (ne : S.Nonempty)
    (closed : ∀ d ∈ S, faceSuccessor rotation d ∈ S) :
    let f := faceSuccessor rotation
    4 ≤ S.card ∧ (S.card = 4 → ∀ d ∈ S, f (f (f (f d))) = d ∧
      Function.Injective ![d.fst, (f d).fst, (f (f d)).fst, (f (f (f d))).fst]) := by
  classical
  let f := faceSuccessor rotation
  have one (d : G.Dart) : f d ≠ d := faceSuccessor_ne rotation d
  have two (d : G.Dart) : f (f d) ≠ d := by
    intro eq
    have inj := faceSuccessor_four_distinct_vertices conn size rotation orbit
      d (f d) d (f d) rfl eq rfl eq
    exact (by decide : (0 : Fin 4) ≠ 2) (inj (a₁ := 0) (a₂ := 2) rfl)
  have three (d : G.Dart) : f (f (f d)) ≠ d :=
    fun h => free (triangle_of_faceSuccessor_three rotation d h)
  let firstFour (d : G.Dart) : Finset G.Dart := {f (f (f d)), f (f d), f d, d}
  have count (d : G.Dart) : (firstFour d).card = 4 := by
    simp [firstFour, one, two, three]
  have sub (d : G.Dart) (hd : d ∈ S) : firstFour d ⊆ S := by
    intro y hy
    simp only [firstFour, mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact closed _ (closed _ (closed _ hd))
    · exact closed _ (closed _ hd)
    · exact closed _ hd
    · exact hd
  obtain ⟨x, hx⟩ := ne
  refine ⟨(count x).symm.trans_le (card_le_card (sub x hx)), ?_⟩
  intro h d hd
  have eq := eq_of_subset_of_card_le (sub d hd) (by rw [count, h])
  have last : f (f (f (f d))) ∈ firstFour d := by
    rw [eq]
    exact closed _ (closed _ (closed _ (closed _ hd)))
  simp [firstFour, one, two, three] at last
  exact ⟨last, faceSuccessor_four_distinct_vertices conn size rotation orbit
    d (f d) (f (f d)) (f (f (f d))) rfl rfl rfl last⟩


/-- Count by components directly. This only uses a lower bound on
the number of regions, and allows several walks per region. -/
theorem mixed_count_of_regions [DecidableEq V] [DecidableRel G.Adj]
    (conn : G.Connected) (size : 4 ≤ Fintype.card V)
    (free : ¬ ∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a)
    (diameter : SimpleGraph V) [DecidableRel diameter.Adj]
    (matching : ∀ ⦃x y z⦄, diameter.Adj x y → diameter.Adj x z → y = z)
    (rotation : ∀ v, Equiv.Perm (G.neighborSet v))
    (orbit : ∀ v (x y : G.neighborSet v), ∃ n : ℕ, (rotation v)^[n] x = y)
    {C : Type*} [Fintype C] [DecidableEq C] (region : G.Dart → C)
    (onto : Function.Surjective region)
    (same : ∀ d, region (faceSuccessor rotation d) = region d)
    (lower : G.edgeFinset.card + 2 ≤ Fintype.card V + Fintype.card C)
    (outer : C) (covers : ∀ d : diameter.Dart, ∃ e, region e = outer ∧ e.fst = d.fst) :
    let exterior := univ.filter (fun e => region e = outer)
    let f := faceSuccessor rotation
    G.edgeFinset.card + diameter.edgeFinset.card + 2 ≤ 2 * Fintype.card V ∧
    (G.edgeFinset.card + diameter.edgeFinset.card + 2 = 2 * Fintype.card V →
      exterior.image (fun e => e.fst) = univ.image (fun d : diameter.Dart => d.fst) ∧
      Set.InjOn (fun e : G.Dart => e.fst) exterior ∧
      G.edgeFinset.card + 2 = Fintype.card V + Fintype.card C ∧
      ∀ d, region d ≠ outer →
        (univ.filter (fun e => region e = region d)).card = 4 ∧
        f (f (f (f d))) = d ∧
        Function.Injective ![d.fst, (f d).fst, (f (f d)).fst, (f (f (f d))).fst]) := by
  let darts (c : C) := univ.filter (fun e => region e = c)
  let length (c : C) := (darts c).card
  let inner := univ.erase outer
  have nonempty (c : C) : (darts c).Nonempty := by
    obtain ⟨d, rfl⟩ := onto c
    exact ⟨d, by simp [darts]⟩
  have closed (c : C) (d : G.Dart) (hd : d ∈ darts c) : faceSuccessor rotation d ∈ darts c := by
    simpa [darts, same] using hd
  have four (c : C) := region_four_darts conn size free rotation orbit (darts c)
    (nonempty c) (closed c)
  obtain ⟨ends, slots⟩ := exterior_slots_of_matching diameter matching (darts outer) (by
    intro d
    obtain ⟨e, he, eq⟩ := covers d
    exact ⟨e, by simp [darts, he], eq⟩)
  change 2 * diameter.edgeFinset.card ≤ length outer at ends
  have total : ∑ c, length c = 2 * G.edgeFinset.card := by
    unfold length darts
    rw [sum_card_fiberwise_eq_card_filter]
    simp [G.dart_card_eq_twice_card_edges]
  have split : (∑ c ∈ inner, length c) + length outer = 2 * G.edgeFinset.card :=
    (sum_erase_add _ _ (mem_univ outer)).trans total
  have nc : inner.card + 1 = Fintype.card C := by
    simpa [inner] using card_erase_add_one (mem_univ outer)
  have base : (∑ _c ∈ inner, (4 : ℕ)) = 4 * inner.card := by simp [Nat.mul_comm]
  have small : ∀ c ∈ inner, 4 ≤ length c := fun c _ => (four c).1
  have bound := sum_le_sum small
  refine ⟨by omega, ?_⟩
  intro eq
  have sharp : (∑ _c ∈ inner, (4 : ℕ)) = ∑ c ∈ inner, length c := by omega
  obtain ⟨vertices, unique⟩ := slots (show length outer = _ by omega)
  refine ⟨vertices, unique, by omega, ?_⟩
  intro d hd
  have exactFour : length (region d) = 4 :=
    ((sum_eq_sum_iff_of_le small).mp sharp _ (by simp [inner, hd] : region d ∈ inner)).symm
  exact ⟨exactFour, (four _).2 exactFour d (by simp [darts])⟩


end Erdos99Local


namespace Erdos99Local

open SimpleGraph Set Metric

/-- At every vertex in the closure of a region, that region also touches
the interior of an incident edge. A small circle meets the region and
an incident segment, so it must cross the region boundary. -/
theorem vertex_boundary_edge {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (point : V → ℂ)
    (unit : ∀ ⦃v w⦄, G.Adj v w → dist (point v) (point w) = 1)
    (separated : ∀ ⦃v w⦄, v ≠ w → 1 ≤ dist (point v) (point w))
    {v w : V} (adj : G.Adj v w) {x : ℂ}
    (touch : point v ∈ closure (connectedComponentIn (contactDrawing G point)ᶜ x)) :
    ∃ (d : G.Dart) (q : ℂ), d.fst = v ∧
      q ∈ closure (connectedComponentIn (contactDrawing G point)ᶜ x) ∧
      q ∈ openSegment ℝ (point d.fst) (point d.snd) := by
  classical
  let C := connectedComponentIn (contactDrawing G point)ᶜ x
  let p := point v
  have closed : IsClosed (contactDrawing G point) := by
    apply isClosed_biUnion_finset
    intro e _
    rw [segment_eq_image_lineMap]
    exact (isCompact_Icc.image (by rw [AffineMap.coe_lineMap]; fun_prop)).isClosed
  have outside : C ⊆ (contactDrawing G point)ᶜ := connectedComponentIn_subset _ _
  have mem : p ∈ contactDrawing G point :=
    (mem_contactDrawing G point).mpr ⟨v,w,adj,left_mem_segment ℝ _ _⟩
  obtain ⟨r, hr, rays⟩ := contact_drawing_local_rays (p := p) (contactEdgePairs G point)
    (by
      intro e he
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp he
      exact unit d.adj) (by
      intro e he ne
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp he
      exact separated (fun h => ne (congrArg point h)))
  obtain ⟨y, hy, hyC⟩ := mem_closure_iff_nhds.mp touch _
    (ball_mem_nhds p (lt_min hr (by norm_num : (0 : ℝ) < 1)))
  let ρ := dist y p
  have pos : 0 < ρ := dist_pos.mpr (fun h => outside hyC (h.symm ▸ mem))
  have small : ρ < min r 1 := hy
  have near := lt_min_iff.mp small
  have distance (u : V) (hu : G.Adj v u) (t : ℝ) (ht : 0 ≤ t) :
      dist (AffineMap.lineMap p (point u) t) p = t := by
    rw [dist_eq_norm, AffineMap.lineMap_apply_module', add_sub_cancel_right,
      norm_smul, ← dist_eq_norm, _root_.dist_comm, show dist p (point u) = 1 from unit hu,
      Real.norm_eq_abs, abs_of_nonneg ht, mul_one]
  have hit : ∃ q ∈ sphere p ρ, q ∈ closure C ∧ q ∈ contactDrawing G point := by
    by_contra! no
    have rank : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two
    have circle := (isConnected_sphere rank p pos.le).isPreconnected
    have all := circle.subset_of_closure_inter_subset
      (show IsOpen C from closed.isOpen_compl.connectedComponentIn)
      ⟨y, mem_sphere.mpr rfl, hyC⟩ (by
        rintro q ⟨hc, hs⟩
        have hq : q ∈ (contactDrawing G point)ᶜ := no q hs hc
        obtain ⟨z, hz, hzC⟩ := mem_closure_iff_nhds.mp hc _
          (connectedComponentIn_mem_nhds (closed.isOpen_compl.mem_nhds hq))
        unfold C
        rw [connectedComponentIn_eq hzC, ← connectedComponentIn_eq hz]
        exact mem_connectedComponentIn hq)
    exact outside (all (mem_sphere.mpr (distance w adj ρ pos.le)))
      ((mem_contactDrawing G point).mpr ⟨v,w,adj,by
        rw [segment_eq_image_lineMap]
        exact ⟨ρ, ⟨pos.le,near.2.le⟩, rfl⟩⟩)
  obtain ⟨q, hq, hc, hd⟩ := hit
  have distq := mem_sphere.mp hq
  obtain ⟨e, he, t, ht, dir⟩ := (rays q (mem_ball.mpr (distq.trans_lt near.1))).mp
    (by obtain ⟨i, hi, h⟩ := mem_iUnion₂.mp hd; exact ⟨i, hi, h⟩)
  obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp he
  have ray : ∃ u, G.Adj v u ∧ q = p + t • (point u - p) := by
    have inj : Function.Injective point := by
      intro a b eq
      by_contra h
      have bad := separated h
      norm_num [eq] at bad
    rcases dir with ⟨h, eq⟩ | ⟨h, eq⟩
    · exact ⟨d.snd, (inj (show point d.fst = point v from h)) ▸ d.adj, eq⟩
    · exact ⟨d.fst, (inj (show point d.snd = point v from h)) ▸ d.adj.symm, eq⟩
  obtain ⟨u, hu, eq⟩ := ray
  have line : AffineMap.lineMap p (point u) t = q := by
    rw [AffineMap.lineMap_apply_module', add_comm, ← eq]
  have tr := (distance u hu t ht).symm.trans (line ▸ distq : dist (AffineMap.lineMap p (point u) t) p = ρ)
  refine ⟨⟨(v,u),hu⟩, q, rfl, hc, ?_⟩
  rw [openSegment_eq_image_lineMap]
  exact ⟨t, tr.symm ▸ (show ρ ∈ Ioo (0 : ℝ) 1 from ⟨pos,near.2⟩), line⟩


end Erdos99Local


namespace Erdos99Local

open SimpleGraph Set Metric
open scoped InnerProductSpace

/-- The non-strict contact and diameter bound with geometric equality
data. Every vertex on a region boundary starts a dart of that region,
and every non-exterior region at equality is a simple quadrilateral. -/
theorem contact_diameter_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (diameter : SimpleGraph V) [DecidableRel diameter.Adj]
    (point : V → ℂ) (conn : G.Connected) (size : 4 ≤ Fintype.card V)
    (free : ¬ ∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a)
    (unit : ∀ ⦃v w⦄, G.Adj v w → dist (point v) (point w) = 1)
    (separated : ∀ ⦃v w⦄, v ≠ w → 1 ≤ dist (point v) (point w))
    (matching : ∀ ⦃x y z⦄, diameter.Adj x y → diameter.Adj x z → y = z)
    (maximal : ∀ ⦃v w⦄, diameter.Adj v w → ∀ u,
      dist (point u) (point w) ≤ dist (point v) (point w)) :
    G.edgeFinset.card + diameter.edgeFinset.card + 2 ≤ 2 * Fintype.card V ∧
    (G.edgeFinset.card + diameter.edgeFinset.card + 2 = 2 * Fintype.card V →
      ∃ (rotation : ∀ v, Equiv.Perm (G.neighborSet v))
        (region : G.Dart → Set ℂ) (outer : Set ℂ),
        let f := faceSuccessor rotation
        (∀ v (x y : G.neighborSet v), ∃ n : ℕ, (rotation v)^[n] x = y) ∧
        outer ∈ componentFamily (contactDrawing G point)ᶜ ∧
        (∀ d, region d ∈ componentFamily (contactDrawing G point)ᶜ) ∧
        (∀ d, ∀ s ∈ Ioo (0 : ℝ) 1, ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Ioo 0 ε,
          AffineMap.lineMap (point d.fst) (point d.snd) s +
            t • (-(Complex.I * (point d.snd - point d.fst))) ∈ region d) ∧
        (∀ c ∈ componentFamily (contactDrawing G point)ᶜ, ∀ v, point v ∈ closure c →
          ∃ d, region d = c ∧ d.fst = v) ∧
        (∀ a : V, ∀ u : ℂ, u ≠ 0 → (∀ w, ⟪point w - point a, u⟫_ℝ ≤ 0) →
          ∃ d, region d = outer ∧ d.fst = a) ∧
        (∀ d : diameter.Dart, ∃ e, region e = outer ∧ e.fst = d.fst) ∧
        (∀ d e, region d = region e ↔ f.SameCycle d e) ∧
        (∀ d, region (f d) = region d) ∧
        (∀ d, segment ℝ (point d.fst) (point d.snd) ⊆ closure (region d)) ∧
        (∀ d, region d = outer → ∃ w, diameter.Adj d.fst w) ∧
        (∀ d e, region d = outer → region e = outer → d.fst = e.fst → d = e) ∧
        (∀ w : G.Dart → ℝ, (∀ d, w d.symm = -w d) →
          (∀ d, region d ≠ outer → w (f (f d)) = -w d) →
          ∃ P : V → ℝ, ∀ d : G.Dart, P d.fst - P d.snd = w d) ∧
        (∀ d, region d ≠ outer → f (f (f (f d))) = d ∧
          Function.Injective ![d.fst, (f d).fst, (f (f d)).fst, (f (f (f d))).fst])) := by
  classical
  have nontriv : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have inj : Function.Injective point := by
    intro a b eq
    by_contra h
    have bad := separated h
    norm_num [eq] at bad
  have inc (v : V) : ∃ d : G.Dart, d.fst = v := by
    obtain ⟨w, hw⟩ := conn.preconnected.exists_adj_of_nontrivial v
    exact ⟨⟨(v,w), hw⟩, rfl⟩
  obtain ⟨v⟩ := conn.nonempty
  obtain ⟨edge, _⟩ := inc v
  let drawing := contactDrawing G point
  let C := ↥(componentFamily drawingᶜ)
  have fin : Finite C := finite_contact_components G point inj unit separated inc edge
  let ft : Fintype C := Fintype.ofFinite C
  have lower := contact_component_lower_bound G point conn unit separated
  change G.edgeFinset.card + 2 ≤ Fintype.card V + Nat.card C at lower
  rw [Nat.card_eq_fintype_card] at lower
  obtain ⟨anchor, ha⟩ := contact_graph_right_side_anchors G point unit separated
  obtain ⟨rotation, orbit, same⟩ := contact_face_successor_preserves_component G point
    inj unit separated anchor (fun d => (ha d).2.2)
  let region (d : G.Dart) : C :=
    ⟨connectedComponentIn drawingᶜ (anchor d), ⟨⟨anchor d, (ha d).1⟩, rfl⟩⟩
  have onto : Function.Surjective region := by
    rintro ⟨_, ⟨x, rfl⟩⟩
    obtain ⟨d, hd⟩ := contact_component_has_dart G point unit separated inc edge anchor
      (fun d => (ha d).2.2) x x.property
    exact ⟨d, Subtype.ext hd.symm⟩
  have step (d : G.Dart) : region (faceSuccessor rotation d) = region d :=
    Subtype.ext (same _ _ (Equiv.Perm.SameCycle.rfl.apply_left))
  have boundary (c : C) (a : V) (touch : point a ∈ closure c.val) :
      ∃ d, region d = c ∧ d.fst = a := by
    obtain ⟨_, ⟨x, rfl⟩⟩ := c
    obtain ⟨w, hw⟩ := conn.preconnected.exists_adj_of_nontrivial a
    obtain ⟨d, q, first, hc, hq⟩ := vertex_boundary_edge G point unit separated hw (x := x) touch
    rcases contact_component_at_edge G point unit separated anchor (fun d => (ha d).2.2)
        x d q hc hq with h | h
    · exact ⟨faceSuccessor rotation d.symm, (step _).trans (Subtype.ext h.symm),
        (faceSuccessor_fst rotation d.symm).trans first⟩
    · exact ⟨d, Subtype.ext h.symm, first⟩
  have hull : drawing ⊆ convexHull ℝ (range point) := by
    intro z hz
    obtain ⟨u,w,_,h⟩ := (mem_contactDrawing G point).mp hz
    exact (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ (range point) ⟨u,rfl⟩)
      (subset_convexHull ℝ (range point) ⟨w,rfl⟩) h
  obtain ⟨r, hr, hball⟩ := (finite_range point).isBounded.subset_ball_lt 0 0
  have inside : drawing ⊆ ball 0 r := hull.trans (convexHull_min hball (convex_ball _ _))
  have rank : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two
  obtain ⟨z, hz⟩ := (isConnected_sphere rank (0 : ℂ) hr.le).nonempty
  have out : z ∈ drawingᶜ := fun h => (mem_ball.mp (inside h)).ne (mem_sphere.mp hz)
  let outer : C := ⟨connectedComponentIn drawingᶜ z, ⟨⟨z,out⟩,rfl⟩⟩
  have covers (d : diameter.Dart) : ∃ e, region e = outer ∧ e.fst = d.fst := by
    apply boundary
    obtain ⟨w, hw⟩ := conn.preconnected.exists_adj_of_nontrivial d.fst
    exact diameter_endpoint_in_exterior_closure rank hull inside hz
      ((mem_contactDrawing G point).mpr ⟨_,_,hw,left_mem_segment ℝ _ _⟩)
      (inj.ne d.adj.ne) (by rintro _ ⟨u,rfl⟩; exact maximal d.adj u)
  obtain ⟨bound, sharp⟩ := mixed_count_of_regions conn size free diameter matching rotation
    orbit region onto step lower outer covers
  refine ⟨bound, fun eq => ?_⟩
  obtain ⟨ends, unique, _, quad⟩ := sharp eq
  refine ⟨rotation, fun d => (region d).val, outer.val, orbit, outer.property,
    fun d => (region d).property, fun d => (ha d).2.2, ?_, ?_, ?_,
    fun d e => ⟨fun h => one_walk_per_region conn rotation orbit region onto step
      (fun a b hab => Subtype.ext (same a b hab)) lower d e (Subtype.ext h), same d e⟩,
    fun d => congrArg Subtype.val (step d),
    fun d => (ha d).2.1, ?_, ?_, ?_, ?_⟩
  · intro c hc a h
    obtain ⟨d, hd, he⟩ := boundary ⟨c,hc⟩ a h
    exact ⟨d, congrArg Subtype.val hd, he⟩
  · intro a u ne support
    have ballA : point a ∈ ball 0 r := hball ⟨a,rfl⟩
    have all (y : ℂ) (hy : y ∈ drawing) : ⟪y - point a, u⟫_ℝ ≤ 0 := by
      obtain ⟨v,w,_,s,t,hs,ht,sum,eq⟩ := (mem_contactDrawing G point).mp hy
      rw [← eq, inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      simp only [inner_sub_left, sub_nonpos] at support
      nlinarith [mul_le_mul_of_nonneg_left (support v) hs,
        mul_le_mul_of_nonneg_left (support w) ht, congrArg (· * ⟪point a,u⟫_ℝ) sum]
    have touch := supporting_point_in_exterior_closure rank inside hz ballA ne all
    obtain ⟨d,hd,he⟩ := boundary outer a touch
    exact ⟨d, congrArg Subtype.val hd, he⟩
  · intro e
    obtain ⟨d, hd, he⟩ := covers e
    exact ⟨d, congrArg Subtype.val hd, he⟩
  · intro d hd
    have h : d.fst ∈ (Finset.univ.filter (fun e => region e = outer)).image (fun e => e.fst) :=
      Finset.mem_image.mpr ⟨d, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Subtype.ext hd⟩, rfl⟩
    rw [ends] at h
    obtain ⟨e, _, he⟩ := Finset.mem_image.mp h
    exact ⟨e.snd, he ▸ e.adj⟩
  · intro d e hd he h
    exact unique (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext hd⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext he⟩) h
  · intro w rev cancel
    exact integrate_dart_weight conn rotation orbit region onto step lower outer w rev
      (fun d hd => cancel d (fun h => hd (Subtype.ext h)))
  · intro d hd
    exact (quad d (fun h => hd (congrArg Subtype.val h))).2


end Erdos99Local


namespace Erdos99Local

open SimpleGraph
open scoped InnerProductSpace

variable {V : Type*} {G : SimpleGraph V}

def dartVector (p : V → ℂ) (d : G.Dart) : ℂ := p d.snd - p d.fst

/-- On a simple quadrilateral face the opposite dart is reversed and
the two successive directions make an angle between 60 and 120 degrees. -/
theorem quad_directions (p : V → ℂ)
    (unit : ∀ ⦃v w⦄, G.Adj v w ↔ dist (p v) (p w) = 1)
    (separated : ∀ ⦃v w⦄, v ≠ w → 1 ≤ dist (p v) (p w))
    (free : ¬ ∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a)
    (rotation : ∀ v, Equiv.Perm (G.neighborSet v)) (d : G.Dart) :
    let f := faceSuccessor rotation
    f (f (f (f d))) = d →
    Function.Injective ![d.fst, (f d).fst, (f (f d)).fst, (f (f (f d))).fst] →
    dartVector p (f (f d)) = -dartVector p d ∧
    |⟪dartVector p d, dartVector p (f d)⟫_ℝ| < 1 / 2 := by
  intro f ret inj
  let a := d.fst
  let b := (f d).fst
  let c := (f (f d)).fst
  let e := (f (f (f d))).fst
  have ab : G.Adj a b := d.adj
  have bc : G.Adj b c := (f d).adj
  have ce : G.Adj c e := (f (f d)).adj
  have ea : G.Adj e a := by
    have h : G.Adj e (f (f (f (f d)))).fst := (f (f (f d))).adj
    rwa [ret] at h
  have ac : 1 < dist (p a) (p c) := by
    refine lt_of_le_of_ne (separated ?_) ?_
    · exact fun h => (by decide : (0 : Fin 4) ≠ 2) (inj (a₁ := 0) (a₂ := 2) h)
    · exact fun h => free ⟨a,b,c,ab,bc,(unit.mpr h.symm).symm⟩
  have be : 1 < dist (p b) (p e) := by
    refine lt_of_le_of_ne (separated ?_) ?_
    · exact fun h => (by decide : (1 : Fin 4) ≠ 3) (inj (a₁ := 1) (a₂ := 3) h)
    · exact fun h => free ⟨b,c,e,bc,ce,(unit.mpr h.symm).symm⟩
  let L := Complex.orthonormalBasisOneI.repr
  have para : p a + p c = p b + p e := by
    apply L.injective
    rw [map_add, map_add]
    apply unit_quadrilateral_parallelogram
    · exact L.injective.ne (dist_pos.mp (by linarith : 0 < dist (p a) (p c)))
    · exact L.injective.ne (dist_pos.mp (by linarith : 0 < dist (p b) (p e)))
    · rw [L.dist_map]; exact unit.mp ab
    · rw [L.dist_map]; exact unit.mp bc
    · rw [L.dist_map]; exact unit.mp ce
    · rw [L.dist_map]; exact unit.mp ea
  change p e - p c = -(p b - p a) ∧ |⟪p b - p a, p c - p b⟫_ℝ| < 1 / 2
  constructor
  · linear_combination (norm := abel) -para
  apply rhombus_direction_bound
  · rw [← dist_eq_norm, _root_.dist_comm]; exact unit.mp ab
  · rw [← dist_eq_norm, _root_.dist_comm]; exact unit.mp bc
  · rw [show p b - p a - (p c - p b) = p b - p e by linear_combination (norm := abel) -para,
      ← dist_eq_norm]
    exact be
  · rw [show p b - p a + (p c - p b) = p c - p a by abel,
      ← dist_eq_norm, _root_.dist_comm]
    exact ac

/-- Reverse across an edge, then advance two darts around the new face.
This is a permutation even before restricting to quadrilateral faces. -/
def trackStep (rotation : ∀ v, Equiv.Perm (G.neighborSet v)) : Equiv.Perm G.Dart :=
  Dart.symm_involutive.toPerm.trans ((faceSuccessor rotation).trans (faceSuccessor rotation))

/-- The first return to the exterior exists by finiteness of the dart
permutation. Until then all crossed darts have the original vector. -/
theorem opposite_exterior_dart [Fintype V] [DecidableRel G.Adj]
    (p : V → ℂ) (rotation : ∀ v, Equiv.Perm (G.neighborSet v))
    (outer : G.Dart → Prop)
    (step : ∀ d, outer (faceSuccessor rotation d) ↔ outer d)
    (reverse : ∀ d, ¬outer d →
      dartVector p (faceSuccessor rotation (faceSuccessor rotation d)) = -dartVector p d)
    (d : G.Dart) (start : outer d) :
    let T := trackStep rotation
    ∃ n : ℕ, outer (T^[n] d).symm ∧
      (∀ i < n, ¬outer (T^[i] d).symm) ∧
      (∀ i ≤ n, dartVector p (T^[i] d) = dartVector p d) ∧
      dartVector p (T^[n] d).symm = -dartVector p d := by
  classical
  intro T
  have exits : ∃ n : ℕ, outer (T^[n] d).symm := by
    let n := orderOf T - 1
    have len : n + 1 = orderOf T := Nat.sub_add_cancel (orderOf_pos T)
    have back : T (T^[n] d) = d := by
      rw [← Function.iterate_succ_apply' (⇑T) n d, Nat.succ_eq_add_one, len, ← Equiv.Perm.coe_pow, pow_orderOf_eq_one]
      rfl
    refine ⟨n, (step _).mp ((step _).mp ?_)⟩
    change outer (T (T^[n] d))
    rwa [back]
  let n := Nat.find exits
  have first : ∀ i < n, ¬outer (T^[i] d).symm := fun _ h => Nat.find_min exits h
  have neg (e : G.Dart) : dartVector p e.symm = -dartVector p e := neg_sub _ _ |>.symm
  have along (i : ℕ) (hi : i ≤ n) : dartVector p (T^[i] d) = dartVector p d := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact (reverse _ (first i hi)).trans (by rw [neg, neg_neg, ih (by omega)])
  exact ⟨n, Nat.find_spec exits, first, along, by rw [neg, along n le_rfl]⟩

end Erdos99Local


namespace Erdos99Local

open SimpleGraph Set
open scoped InnerProductSpace

/-- Signed transverse coordinate relative to an oriented line. -/
noncomputable def transverse (a b z : ℂ) : ℝ := ((z - a) / (b - a)).im

/-- The line through two exposed points meets the drawing only
between those points. -/
theorem exposed_chord {a b q u v : ℂ} (ne : a ≠ b)
    (ua : ⟪b - a, u⟫_ℝ < 0) (vb : ⟪a - b, v⟫_ℝ < 0)
    (hu : ⟪q - a, u⟫_ℝ ≤ 0) (hv : ⟪q - b, v⟫_ℝ ≤ 0)
    (line : transverse a b q = 0) : q ∈ segment ℝ a b := by
  let t := ((q - a) / (b - a)).re
  have real : (t : ℂ) = (q - a) / (b - a) := by
    apply Complex.ext
    · rfl
    · exact line.symm
  have eq : q - a = t • (b - a) := by
    rw [Complex.real_smul, real, div_mul_cancel₀ _ (sub_ne_zero.mpr ne.symm)]
  have eq' : q - b = (1 - t) • (a - b) := by
    rw [sub_smul, one_smul, ← neg_sub b a, smul_neg, ← eq]
    abel
  rw [eq, real_inner_smul_left] at hu
  rw [eq', real_inner_smul_left] at hv
  rw [segment_eq_image_lineMap]
  refine ⟨t, ⟨?_, ?_⟩, ?_⟩
  · exact nonneg_of_mul_nonpos_left hu ua
  · exact sub_nonneg.mp (nonneg_of_mul_nonpos_left hv vb)
  · rw [AffineMap.lineMap_apply_module', ← eq, sub_add_cancel]

variable {V : Type*} {G : SimpleGraph V}

/-- The endpoints of a disjoint edge have strictly matching signs
relative to the line of an exposed contact edge. -/
theorem disjoint_edge_side (p : V → ℂ)
    (unit : ∀ ⦃v w⦄, G.Adj v w → dist (p v) (p w) = 1)
    (separated : ∀ ⦃v w⦄, v ≠ w → 1 ≤ dist (p v) (p w))
    (d e : G.Dart) (away : d.fst ≠ e.fst ∧ d.fst ≠ e.snd ∧ d.snd ≠ e.fst ∧ d.snd ≠ e.snd)
    (exposed : ∀ a ∈ ({d.fst,d.snd} : Set V), ∃ u : ℂ,
      ∀ w, w ≠ a → ⟪p w - p a, u⟫_ℝ < 0) :
    let L := transverse (p d.fst) (p d.snd)
    (0 < L (p e.fst) → 0 < L (p e.snd)) ∧
    (L (p e.fst) < 0 → L (p e.snd) < 0) := by
  intro L
  have inj : Function.Injective p := by
    intro x y he
    by_contra h
    have bad := separated h
    norm_num [he] at bad
  have miss (q : ℂ) (hq : q ∈ segment ℝ (p e.fst) (p e.snd)) : L q ≠ 0 := by
    intro line
    have support (a : V) (ha : a ∈ ({d.fst,d.snd} : Set V)) :
        ∃ u : ℂ, (∀ w, w ≠ a → ⟪p w - p a, u⟫_ℝ < 0) ∧ ⟪q - p a, u⟫_ℝ ≤ 0 := by
      obtain ⟨u, hu⟩ := exposed a ha
      refine ⟨u, hu, ?_⟩
      have bound (w : V) : ⟪p w, u⟫_ℝ ≤ ⟪p a, u⟫_ℝ := by
        by_cases h : w = a
        · rw [h]
        · simpa only [inner_sub_left, sub_nonpos] using (hu w h).le
      obtain ⟨s,t,hs,ht,sum,eq⟩ := hq
      rw [← eq, inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      nlinarith [mul_le_mul_of_nonneg_left (bound e.fst) hs,
        mul_le_mul_of_nonneg_left (bound e.snd) ht, congrArg (· * ⟪p a,u⟫_ℝ) sum]
    obtain ⟨u, hu, uq⟩ := support d.fst (by simp)
    obtain ⟨v, hv, vq⟩ := support d.snd (by simp)
    have h := exposed_chord (inj.ne d.adj.ne) (hu _ d.adj.ne.symm) (hv _ d.adj.ne) uq vq line
    have cross := contact_segments_meet_at_vertex (unit d.adj) (unit e.adj) (by
      intro x hx y hy ne
      simp only [mem_insert_iff, mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        exact separated (fun he => ne (congrArg p he))) (by
      simp only [inj.eq_iff]; tauto) h hq
    rcases cross with ⟨rfl | rfl, he⟩ <;> simp only [inj.eq_iff] at he <;> tauto
  have cont : Continuous L := by unfold L transverse; fun_prop
  have conn := (convex_segment (p e.fst) (p e.snd)).isPreconnected
  constructor
  · intro hp
    by_contra! hn
    obtain ⟨q,hq,eq⟩ := conn.intermediate_value (right_mem_segment ℝ _ _)
      (left_mem_segment ℝ _ _) cont.continuousOn (show 0 ∈ Icc _ _ from ⟨hn,hp.le⟩)
    exact miss q hq eq
  · intro hn
    by_contra! hp
    obtain ⟨q,hq,eq⟩ := conn.intermediate_value (left_mem_segment ℝ _ _)
      (right_mem_segment ℝ _ _) cont.continuousOn (show 0 ∈ Icc _ _ from ⟨hn.le,hp⟩)
    exact miss q hq eq


/-- The only vertices on the exposed chord line are its endpoints. -/
theorem exposed_chord_vertex (p : V → ℂ)
    (unit : ∀ ⦃v w⦄, G.Adj v w → dist (p v) (p w) = 1)
    (separated : ∀ ⦃v w⦄, v ≠ w → 1 ≤ dist (p v) (p w))
    (d : G.Dart) (exposed : ∀ a ∈ ({d.fst,d.snd} : Set V), ∃ u : ℂ,
      ∀ w, w ≠ a → ⟪p w - p a, u⟫_ℝ < 0)
    (w : V) (line : transverse (p d.fst) (p d.snd) (p w) = 0) :
    w = d.fst ∨ w = d.snd := by
  by_contra! h
  obtain ⟨u,hu⟩ := exposed d.fst (by simp)
  obtain ⟨v,hv⟩ := exposed d.snd (by simp)
  have ne : p d.fst ≠ p d.snd := by
    intro eq
    have bad := unit d.adj
    simp [eq] at bad
  have seg := exposed_chord ne (hu _ d.adj.ne.symm) (hv _ d.adj.ne)
    (hu w h.1).le (hv w h.2).le line
  rcases contact_segment_vertex (unit d.adj) (fun _ => separated h.1) seg with eq | eq
  · have bad := separated h.1
    norm_num [eq] at bad
  · have bad := separated h.2
    norm_num [eq] at bad

/-- On a single exterior walk visiting each exposed vertex once,
the rest of the walk stays strictly on one side of any chosen edge. -/
theorem exterior_support [Fintype V] [DecidableRel G.Adj]
    (p : V → ℂ) (unit : ∀ ⦃v w⦄, G.Adj v w → dist (p v) (p w) = 1)
    (separated : ∀ ⦃v w⦄, v ≠ w → 1 ≤ dist (p v) (p w))
    (rotation : ∀ v, Equiv.Perm (G.neighborSet v))
    (outer : G.Dart → Prop)
    (step : ∀ d, outer (faceSuccessor rotation d) ↔ outer d)
    (cycle : ∀ d e, outer d → outer e → (faceSuccessor rotation).SameCycle d e)
    (unique : ∀ d e, outer d → outer e → d.fst = e.fst → d = e)
    (expose : ∀ d, outer d → ∃ u : ℂ, ∀ w, w ≠ d.fst → ⟪p w - p d.fst, u⟫_ℝ < 0)
    (d : G.Dart) (hd : outer d) :
    let L := transverse (p d.fst) (p d.snd)
    (∀ e, outer e → 0 ≤ L (p e.fst)) ∨ (∀ e, outer e → L (p e.fst) ≤ 0) := by
  intro L
  let f := faceSuccessor rotation
  have next (e : G.Dart) (he : outer e) : outer (f e) := (step e).mpr he
  have exposed : ∀ a ∈ ({d.fst,d.snd} : Set V), ∃ u : ℂ,
      ∀ w, w ≠ a → ⟪p w - p a, u⟫_ℝ < 0 := by
    intro a ha
    simp only [mem_insert_iff, mem_singleton_iff] at ha
    rcases ha with rfl | rfl
    · exact expose d hd
    · exact expose (f d) (next d hd)
  have zeroA : L (p d.fst) = 0 := by simp [L, transverse]
  have zeroB : L (p d.snd) = 0 := by
    have ne : p d.snd - p d.fst ≠ 0 := sub_ne_zero.mpr (by
      intro h
      have bad := unit d.adj
      simp [h] at bad)
    simp [L, transverse, ne]
  have propagate (P : ℝ → Prop) (zero : P 0) (initial : P (L (p (f d).snd)))
      (move : ∀ e : G.Dart, d.fst ≠ e.fst ∧ d.fst ≠ e.snd ∧ d.snd ≠ e.fst ∧ d.snd ≠ e.snd →
        L (p e.fst) ≠ 0 → P (L (p e.fst)) → P (L (p e.snd))) :
      ∀ e, outer e → P (L (p e.fst)) := by
    intro e he
    obtain ⟨n, hn⟩ := (cycle d e hd he).exists_nat_pow_eq
    have iterate (k : ℕ) : outer (f^[k] d) ∧ P (L (p (f^[k] d).fst)) := by
      induction k with
      | zero => exact ⟨hd, zeroA.symm ▸ zero⟩
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        let a := f^[k] d
        refine ⟨next a ih.1, ?_⟩
        change P (L (p a.snd))
        by_cases h : d.fst = a.snd
        · rwa [← h, zeroA]
        by_cases j : d.snd = a.snd
        · rwa [← j, zeroB]
        by_cases l : d.fst = a.fst
        · exact (j (congrArg (fun t : G.Dart => t.snd) (unique d a hd ih.1 l))).elim
        by_cases m : d.snd = a.fst
        · rw [← unique (f d) a (next d hd) ih.1 m]
          exact initial
        refine move a ⟨l,h,m,j⟩ (fun heq => ?_) ih.2
        exact (exposed_chord_vertex p unit separated d exposed _ heq).elim
          (Ne.symm l) (Ne.symm m)
    rw [← hn, Equiv.Perm.coe_pow]
    exact (iterate n).2
  rcases le_total 0 (L (p (f d).snd)) with pos | neg
  · left
    exact propagate (0 ≤ ·) le_rfl pos fun e away ne h =>
      ((disjoint_edge_side p unit separated d e away exposed).1 (lt_of_le_of_ne h ne.symm)).le
  · right
    exact propagate (· ≤ 0) le_rfl neg fun e away ne h =>
      ((disjoint_edge_side p unit separated d e away exposed).2 (lt_of_le_of_ne h ne)).le


open scoped ComplexConjugate

theorem transverse_eq_inner (a b z : ℂ) (unit : dist a b = 1) :
    transverse a b z = ⟪z - a, Complex.I * (b - a)⟫_ℝ := by
  have norm : ‖b - a‖ = 1 := by rw [← dist_eq_norm, _root_.dist_comm, unit]
  rw [transverse, div_eq_mul_inv, Complex.inv_eq_conj norm, real_inner_comm]
  change ((z - a) * conj (b - a)).im = ((z - a) * conj (Complex.I * (b - a))).re
  simp [Complex.mul_re, Complex.mul_im]
  ring

/-- A supporting inequality on exterior darts extends to the full
drawing, since a maximizer of any nonzero projection is exterior. -/
theorem exterior_support_all [Fintype V] (p : V → ℂ) (outer : G.Dart → Prop)
    (top : ∀ a : V, ∀ u : ℂ, u ≠ 0 → (∀ w, ⟪p w - p a, u⟫_ℝ ≤ 0) →
      ∃ d, outer d ∧ d.fst = a)
    (d : G.Dart) (unit : dist (p d.fst) (p d.snd) = 1)
    (side : (∀ e, outer e → 0 ≤ transverse (p d.fst) (p d.snd) (p e.fst)) ∨
      (∀ e, outer e → transverse (p d.fst) (p d.snd) (p e.fst) ≤ 0)) :
    let N := Complex.I * dartVector p d
    (∀ v, 0 ≤ ⟪p v - p d.fst, N⟫_ℝ) ∨ (∀ v, ⟪p v - p d.fst, N⟫_ℝ ≤ 0) := by
  classical
  intro N
  have ne : N ≠ 0 := mul_ne_zero Complex.I_ne_zero (sub_ne_zero.mpr (by
    intro h
    simp [h] at unit))
  have bound (u : ℂ) (hu : u ≠ 0) (h : ∀ e, outer e → ⟪p e.fst - p d.fst, u⟫_ℝ ≤ 0) :
      ∀ v, ⟪p v - p d.fst, u⟫_ℝ ≤ 0 := by
    obtain ⟨a, _, best⟩ := Finset.exists_max_image Finset.univ (fun w => ⟪p w,u⟫_ℝ)
      ⟨d.fst, Finset.mem_univ _⟩
    obtain ⟨e, he, rfl⟩ := top a u hu (fun w => by
      rw [inner_sub_left, sub_nonpos]; exact best w (Finset.mem_univ _))
    intro v
    rw [inner_sub_left, sub_nonpos]
    exact (best v (Finset.mem_univ _)).trans (by simpa only [inner_sub_left, sub_nonpos] using h e he)
  simp only [transverse_eq_inner _ _ _ unit] at side
  rcases side with pos | neg
  · left
    have h := bound (-N) (neg_ne_zero.mpr ne) (fun e he => by
      rw [inner_neg_right, neg_nonpos]; exact pos e he)
    simpa only [inner_neg_right, neg_nonpos] using h
  · exact Or.inr (bound N ne neg)

end Erdos99Local


namespace Erdos99Local

open SimpleGraph
open scoped InnerProductSpace

/-- A failure of the strict bound produces a single exterior cycle
of supporting edges. Each such edge begins a nonempty strip of
quadrilaterals terminating at an oppositely directed exterior edge. -/
theorem tracks_of_mixed_equality {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (diameter : SimpleGraph V) [DecidableRel diameter.Adj]
    (p : V → ℂ) (conn : G.Connected) (size : 4 ≤ Fintype.card V)
    (free : ¬ ∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a)
    (unit : ∀ ⦃v w⦄, G.Adj v w ↔ dist (p v) (p w) = 1)
    (separated : ∀ ⦃v w⦄, v ≠ w → 1 ≤ dist (p v) (p w))
    (matching : ∀ ⦃x y z⦄, diameter.Adj x y → diameter.Adj x z → y = z)
    (maximal : ∀ ⦃v w⦄, diameter.Adj v w → ∀ u, dist (p u) (p w) ≤ dist (p v) (p w))
    (bad : 2 * Fintype.card V ≤ G.edgeFinset.card + diameter.edgeFinset.card + 2) :
    ∃ (rotation : ∀ v, Equiv.Perm (G.neighborSet v)) (outer : G.Dart → Prop),
      let f := faceSuccessor rotation
      let T := trackStep rotation
      (∀ v (x y : G.neighborSet v), ∃ n : ℕ, (rotation v)^[n] x = y) ∧
      (∀ d, outer (f d) ↔ outer d) ∧
      (∀ d e, outer d → outer e → f.SameCycle d e) ∧
      (∀ d e, outer d → outer e → d.fst = e.fst → d = e) ∧
      (∀ d : diameter.Dart, ∃ e, outer e ∧ e.fst = d.fst) ∧
      (∀ d, outer d → ∃ w, diameter.Adj d.fst w) ∧
      (∀ w : ℂ → ℝ, (∀ z, w (-z) = -w z) →
        ∃ P : V → ℝ, ∀ d : G.Dart, P d.fst - P d.snd = w (dartVector p d)) ∧
      (∀ d, ¬outer d → f (f (f (f d))) = d ∧
        dartVector p (f (f d)) = -dartVector p d ∧
        |⟪dartVector p d, dartVector p (f d)⟫_ℝ| < 1 / 2) ∧
      ∀ d, outer d →
        let N := Complex.I * dartVector p d
        ((∀ v, 0 ≤ ⟪p v - p d.fst, N⟫_ℝ) ∨ (∀ v, ⟪p v - p d.fst, N⟫_ℝ ≤ 0)) ∧
        (∀ w, ⟪p w - p d.fst, N⟫_ℝ = 0 → w = d.fst ∨ w = d.snd) ∧
        ∃ n : ℕ, 0 < n ∧ outer (T^[n] d).symm ∧
          (∀ i < n, ¬outer (T^[i] d).symm) ∧
          (∀ i ≤ n, dartVector p (T^[i] d) = dartVector p d) ∧
          dartVector p (T^[n] d).symm = -dartVector p d := by
  have length : ∀ ⦃v w⦄, G.Adj v w → dist (p v) (p w) = 1 := fun _ _ h => unit.mp h
  obtain ⟨le, sharp⟩ := contact_diameter_bound G diameter p conn size free length separated
    matching maximal
  obtain ⟨rotation, region, outside, orbit, _, _, _, _, top, covers, same, step, _, ends,
    unique, integrate, quad⟩ := sharp (le_antisymm le bad)
  let outer (d : G.Dart) := region d = outside
  let f := faceSuccessor rotation
  have stable (d : G.Dart) : outer (f d) ↔ outer d := by unfold outer; rw [step]
  have cycle (d e : G.Dart) (hd : outer d) (he : outer e) : f.SameCycle d e :=
    (same d e).mp (hd.trans he.symm)
  have expose (d : G.Dart) (hd : outer d) : ∃ u : ℂ, ∀ w, w ≠ d.fst →
      ⟪p w - p d.fst, u⟫_ℝ < 0 := by
    obtain ⟨v,hv⟩ := ends d hd
    refine ⟨p d.fst - p v, fun w hw => diameter_exposes ?_ (maximal hv w)⟩
    intro eq
    have h := separated hw
    norm_num [eq] at h
  have directions (d : G.Dart) (hd : ¬outer d) :=
    quad_directions p unit separated free rotation d (quad d hd).1 (quad d hd).2
  refine ⟨rotation, outer, orbit, stable, cycle, unique, covers, ends, ?_,
    fun d hd => ⟨(quad d hd).1, directions d hd⟩, ?_⟩
  · intro w odd
    apply integrate (fun d => w (dartVector p d))
    · intro d
      rw [show dartVector p d.symm = -dartVector p d from (neg_sub _ _).symm, odd]
    · intro d hd
      rw [(directions d hd).1, odd]
  intro d hd
  have side := exterior_support p length separated rotation outer stable cycle unique expose d hd
  refine ⟨exterior_support_all p outer top d (length d.adj) side, ?_, ?_⟩
  · intro w hw
    apply exposed_chord_vertex p length separated d _ w
    · rw [transverse_eq_inner _ _ _ (length d.adj)]
      exact hw
    · intro a ha
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
      rcases ha with rfl | rfl
      · exact expose d hd
      · exact expose (f d) ((stable d).mpr hd)
  · obtain ⟨n, exit, first, along, neg⟩ := opposite_exterior_dart p rotation outer stable
      (fun e he => (directions e he).1) d hd
    refine ⟨n, ?_, exit, first, along, neg⟩
    by_contra! h
    obtain rfl : n = 0 := by omega
    change outer d.symm at exit
    have h₁ : f d = d.symm := unique _ _ ((stable d).mpr hd) exit rfl
    have h₂ : f d.symm = d := unique _ _ ((stable d.symm).mpr exit) hd rfl
    have inj := faceSuccessor_four_distinct_vertices conn size rotation orbit
      d d.symm d d.symm h₁ h₂ h₁ h₂
    exact (by decide : (0 : Fin 4) ≠ 2) (inj (a₁ := 0) (a₂ := 2) rfl)

end Erdos99Local


namespace Erdos99Local

open SimpleGraph
open scoped InnerProductSpace

/-- Count a direction with signs, ignoring all other directions. -/
noncomputable def directionWeight (u z : ℂ) : ℝ := by
  classical
  exact (if z = u then (1 : ℝ) else 0) - (if z = -u then (1 : ℝ) else 0)

theorem directionWeight_neg (u z : ℂ) : directionWeight u (-z) = -directionWeight u z := by
  classical
  simp only [directionWeight, neg_eq_iff_eq_neg, neg_neg, neg_sub]

theorem directionWeight_self {u : ℂ} (hu : u ≠ 0) : directionWeight u u = 1 := by
  have ne : u ≠ -u := fun h => hu (by linear_combination h / 2)
  simp [directionWeight, ne]

variable {V : Type*} {G : SimpleGraph V}

/-- A strip joining distinct levels must cross a tile carrying the
chosen direction. Its two unit directions then satisfy the angle bound. -/
theorem strip_level_change (p : V → ℂ) (rotation : ∀ v, Equiv.Perm (G.neighborSet v))
    (outer : G.Dart → Prop) (u : ℂ) (P : V → ℝ)
    (level : ∀ e : G.Dart, P e.fst - P e.snd = directionWeight u (dartVector p e))
    (angle : ∀ e, ¬outer e →
      |⟪dartVector p e, dartVector p (faceSuccessor rotation e)⟫_ℝ| < 1 / 2)
    (d : G.Dart) (n : ℕ) :
    let T := trackStep rotation
    (∀ i < n, ¬outer (T^[i] d).symm) →
    (∀ i ≤ n, dartVector p (T^[i] d) = dartVector p d) →
    P d.fst ≠ P (T^[n] d).fst →
    |⟪dartVector p d, u⟫_ℝ| < 1 / 2 := by
  intro T inside along changeLevel
  by_contra! wide
  have constant (i : ℕ) (hi : i ≤ n) : P d.fst = P (T^[i] d).fst := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      apply (ih (by omega)).trans
      let e := T^[i] d
      let a := faceSuccessor rotation e.symm
      have h : |⟪dartVector p e.symm, dartVector p a⟫_ℝ| < 1 / 2 := angle _ (inside i hi)
      have neg : dartVector p e.symm = -dartVector p d :=
        (show dartVector p e.symm = -dartVector p e from (neg_sub _ _).symm).trans
          (congrArg Neg.neg (along i (by omega)))
      rw [neg, inner_neg_left, abs_neg] at h
      have ne : dartVector p a ≠ u := fun eq => (not_lt_of_ge wide) (eq ▸ h)
      have ne' : dartVector p a ≠ -u := by
        intro eq
        rw [eq, inner_neg_right, abs_neg] at h
        exact (not_lt_of_ge wide) h
      have zero := level a
      simp only [directionWeight, if_neg ne, if_neg ne', sub_zero] at zero
      exact sub_eq_zero.mp zero
  exact changeLevel (constant n le_rfl)

end Erdos99Local


namespace Erdos99Local

open SimpleGraph
open scoped InnerProductSpace ComplexConjugate

noncomputable def turn (s : ℝ) (u v : ℂ) : ℝ := s * ⟪v, Complex.I * u⟫_ℝ

theorem turn_coords (s : ℝ) (u v : ℂ) :
    turn s u v = s * (u.re * v.im - u.im * v.re) := by
  rw [turn, real_inner_comm]
  change s * (v * conj (Complex.I * u)).re = _
  congr 1
  simp [Complex.mul_re, Complex.mul_im]
  ring

theorem turn_skew (s : ℝ) (u v : ℂ) : turn s u v = -turn s v u := by
  simp only [turn_coords]; ring

@[simp] theorem turn_self (s : ℝ) (u : ℂ) : turn s u u = 0 := by
  rw [turn_coords]; ring

@[simp] theorem turn_neg (s : ℝ) (u v : ℂ) : turn s (-u) v = -turn s u v := by
  simp only [turn, mul_neg, inner_neg_right]

@[simp] theorem turn_neg_right (s : ℝ) (u v : ℂ) : turn s u (-v) = -turn s u v := by
  simp only [turn, inner_neg_left, mul_neg]

theorem turn_sub (s : ℝ) (u v w : ℂ) : turn s u (v - w) = turn s u v - turn s u w := by
  simp only [turn, inner_sub_left, mul_sub]

theorem turn_relation (s : ℝ) (u v w x : ℂ) :
    turn s v w * turn s u x =
      turn s u w * turn s v x - turn s u v * turn s w x := by
  simp only [turn_coords]; ring

theorem turn_zero_unit {s : ℝ} (hs : s ≠ 0) {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (zero : turn s u v = 0) : v = u ∨ v = -u := by
  have inv := Complex.inv_eq_conj hu
  have im : (v / u).im = 0 := by
    rw [div_eq_mul_inv, inv]
    rw [turn_coords] at zero
    have z := (mul_eq_zero.mp zero).resolve_left hs
    simp [Complex.mul_im]
    linarith
  have norm : ‖v / u‖ = 1 := by rw [norm_div, hu, hv, div_one]
  have real : ((v / u).re : ℂ) = v / u := Complex.ext rfl im.symm
  rw [← real, Complex.norm_real, Real.norm_eq_abs] at norm
  have ne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp norm with h | h
  · left
    rw [h, Complex.ofReal_one] at real
    exact (div_eq_one_iff_eq ne).mp real.symm
  · right
    rw [h, Complex.ofReal_neg, Complex.ofReal_one] at real
    simpa using (div_eq_iff ne).mp real.symm

/-- Two consecutive supporting edges bracket all vectors from their
common vertex. A sign reversal in transverse projection would make
this vertex a strict extremum, except at the vertex itself. -/
theorem turn_no_flip {s : ℝ} {u v w : ℂ} (corner : 0 < turn s v w)
    (other : ∀ t : ℝ, t = 1 ∨ t = -1 → ∃ x : ℂ,
      0 ≤ turn s v x ∧ 0 ≤ turn s w x ∧
      (0 < turn s v x ∨ 0 < turn s w x) ∧ 0 ≤ t * turn s u x) :
    ¬ (0 < turn s u v ∧ turn s u w < 0) ∧
    ¬ (turn s u v < 0 ∧ 0 < turn s u w) := by
  constructor
  · rintro ⟨a,b⟩
    obtain ⟨x,hv,hw,h,hu⟩ := other 1 (.inl rfl)
    rw [one_mul] at hu
    have bad := mul_nonneg corner.le hu
    rw [turn_relation] at bad
    rcases h with h | h
    · linarith [mul_neg_of_neg_of_pos b h, mul_nonneg a.le hw]
    · linarith [mul_nonpos_of_nonpos_of_nonneg b.le hv, mul_pos a h]
  · rintro ⟨a,b⟩
    obtain ⟨x,hv,hw,h,hu⟩ := other (-1) (.inr rfl)
    rw [neg_one_mul, neg_nonneg] at hu
    have bad := mul_nonpos_of_nonneg_of_nonpos corner.le hu
    rw [turn_relation] at bad
    rcases h with h | h
    · linarith [mul_pos b h, mul_nonpos_of_nonpos_of_nonneg a.le hw]
    · linarith [mul_nonneg b.le hv, mul_neg_of_neg_of_pos a h]


variable {V : Type*} {G : SimpleGraph V}

/-- Choose the sign of the first supporting line. At each corner the
previous vertex is strictly on that same side of the next edge. -/
theorem orient_exterior [Fintype V] [DecidableRel G.Adj]
    (p : V → ℂ) (f : Equiv.Perm G.Dart) (outer : G.Dart → Prop)
    (link : ∀ d, (f d).fst = d.snd)
    (step : ∀ d, outer (f d) ↔ outer d)
    (cycle : ∀ d e, outer d → outer e → f.SameCycle d e)
    (noBack : ∀ d, outer d → (f d).snd ≠ d.fst)
    (support : ∀ d, outer d →
      let N := Complex.I * dartVector p d
      ((∀ v, 0 ≤ ⟪p v - p d.fst, N⟫_ℝ) ∨ (∀ v, ⟪p v - p d.fst, N⟫_ℝ ≤ 0)) ∧
      (∀ w, ⟪p w - p d.fst, N⟫_ℝ = 0 → w = d.fst ∨ w = d.snd))
    (base : G.Dart) (hb : outer base) :
    ∃ s : ℝ, s ≠ 0 ∧ ∀ d, outer d →
      (∀ v, 0 ≤ turn s (dartVector p d) (p v - p d.fst)) ∧
      (∀ v, turn s (dartVector p d) (p v - p d.fst) = 0 → v = d.fst ∨ v = d.snd) ∧
      0 < turn s (dartVector p d) (dartVector p (f d)) := by
  let side (s : ℝ) (d : G.Dart) := ∀ v, 0 ≤ turn s (dartVector p d) (p v - p d.fst)
  have init : ∃ s : ℝ, s ≠ 0 ∧ side s base := by
    rcases (support base hb).1 with pos | neg
    · exact ⟨1, one_ne_zero, fun v => by simpa only [turn, one_mul] using pos v⟩
    · exact ⟨-1, by norm_num, fun v => by simpa only [turn, neg_one_mul, neg_nonneg] using neg v⟩
  obtain ⟨s,hs,start⟩ := init
  have strict (d : G.Dart) (hd : outer d) (v : V)
      (z : turn s (dartVector p d) (p v - p d.fst) = 0) : v = d.fst ∨ v = d.snd :=
    (support d hd).2 v ((mul_eq_zero.mp z).resolve_left hs)
  have corner (d : G.Dart) (hd : outer d) (h : side s d) :
      0 < turn s (dartVector p d) (dartVector p (f d)) := by
    have eq : turn s (dartVector p d) (dartVector p (f d)) =
        turn s (dartVector p d) (p (f d).snd - p d.fst) := by
      rw [show dartVector p (f d) = p (f d).snd - p d.fst - dartVector p d by
        unfold dartVector; rw [link]; abel, turn_sub, turn_self, sub_zero]
    rw [eq]
    refine lt_of_le_of_ne (h _) (fun z => ?_)
    exact (strict d hd _ z.symm).elim (noBack d hd) (by rw [← link d]; exact (f d).adj.ne.symm)
  have advance (d : G.Dart) (hd : outer d) (h : side s d) : side s (f d) := by
    have test : 0 < turn s (dartVector p (f d)) (p d.fst - p (f d).fst) := by
      rw [link, ← neg_sub, turn_neg_right, turn_skew, neg_neg]
      exact corner d hd h
    unfold turn at test
    rcases (support (f d) ((step d).mpr hd)).1 with pos | neg
    · have hpos : 0 < s := pos_of_mul_pos_left test (pos d.fst)
      exact fun v => mul_nonneg hpos.le (pos v)
    · have hneg : s ≤ 0 := le_of_not_gt fun hpos =>
        (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hpos.le (neg d.fst))) test
      exact fun v => mul_nonneg_of_nonpos_of_nonpos hneg (neg v)
  refine ⟨s,hs,?_⟩
  intro d hd
  obtain ⟨n, hn⟩ := (cycle base d hb hd).exists_nat_pow_eq
  have all (i : ℕ) : outer (f^[i] base) ∧ side s (f^[i] base) := by
    induction i with
    | zero => exact ⟨hb,start⟩
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨(step _).mpr ih.1, advance _ ih.1 ih.2⟩
  have h : side s d := by rw [← hn, Equiv.Perm.coe_pow]; exact (all n).2
  exact ⟨h,strict d hd,corner d hd h⟩

end Erdos99Local


namespace Erdos99Local

open SimpleGraph
open scoped InnerProductSpace

variable {V : Type*} {G : SimpleGraph V}

def SupportsWalk (p : V → ℂ) (f : Equiv.Perm G.Dart) (outer : G.Dart → Prop) (s : ℝ) :=
  ∀ d, outer d →
    (∀ v, 0 ≤ turn s (dartVector p d) (p v - p d.fst)) ∧
    (∀ v, turn s (dartVector p d) (p v - p d.fst) = 0 → v = d.fst ∨ v = d.snd) ∧
    0 < turn s (dartVector p d) (dartVector p (f d))

/-- The two supporting edges supply two minimizers and two maximizers.
Consequently no intermediate corner can reverse the projection strictly. -/
theorem exterior_no_flip (p : V → ℂ) (f : Equiv.Perm G.Dart) (outer : G.Dart → Prop)
    (link : ∀ d, (f d).fst = d.snd)
    (step : ∀ d, outer (f d) ↔ outer d)
    (noBack : ∀ d, outer d → (f d).snd ≠ d.fst)
    (s : ℝ) (support : SupportsWalk p f outer s)
    (a b : G.Dart) (ha : outer a) (hb : outer b) (opp : dartVector p b = -dartVector p a)
    (d : G.Dart) (hd : outer d) :
    let H := fun e => turn s (dartVector p a) (dartVector p e)
    ¬ (0 < H d ∧ H (f d) < 0) ∧ ¬ (H d < 0 ∧ 0 < H (f d)) := by
  apply turn_no_flip (support d hd).2.2
  intro t ht
  have candidate : ∃ v, v ≠ d.snd ∧ 0 ≤ t * turn s (dartVector p a) (p v - p d.snd) := by
    have low (c : G.Dart) (hc : outer c) :
        ∃ v, v ≠ d.snd ∧ turn s (dartVector p c) (p v - p d.snd) ≤ 0 := by
      have h := (support c hc).1 d.snd
      by_cases eq : c.fst = d.snd
      · refine ⟨c.snd, eq ▸ c.adj.ne.symm, ?_⟩
        rw [← eq]
        exact (turn_self s (dartVector p c)).le
      · exact ⟨c.fst,eq,by rw [← neg_sub,turn_neg_right]; exact neg_nonpos.mpr h⟩
    rcases ht with rfl | rfl
    · obtain ⟨v,hv,h⟩ := low b hb
      rw [opp,turn_neg,neg_nonpos] at h
      exact ⟨v,hv,by rwa [one_mul]⟩
    · obtain ⟨v,hv,h⟩ := low a ha
      exact ⟨v,hv,by rwa [neg_one_mul,neg_nonneg]⟩
  obtain ⟨v,hv,h⟩ := candidate
  have eq : turn s (dartVector p d) (p v - p d.snd) =
      turn s (dartVector p d) (p v - p d.fst) := by
    rw [show p v - p d.snd = p v - p d.fst - dartVector p d by unfold dartVector; abel,
      turn_sub,turn_self,sub_zero]
  have next := support (f d) ((step d).mpr hd)
  have he := next.1 v
  rw [link] at he
  refine ⟨p v - p d.snd, eq.symm ▸ (support d hd).1 v, he, ?_, h⟩
  rw [eq]
  rcases (support d hd).1 v |>.eq_or_lt with z | pos
  · have fst := ((support d hd).2.1 v z.symm).resolve_right hv
    right
    refine lt_of_le_of_ne he fun bad => ?_
    have hit := next.2.1 v (by rw [link]; exact bad.symm)
    rw [link] at hit
    exact noBack d hd ((hit.resolve_left hv).symm.trans fst)
  · exact Or.inl pos

/-- On a rising edge the tail has the lower potential. Include the
negative parallel edge at the end of the rising arc. -/
noncomputable def arcLevel (s : ℝ) (u v : ℂ) : ℝ := by
  classical
  exact if 0 < turn s u v ∨ v = -u then 1 else 0

theorem arcLevel_step {s : ℝ} (hs : s ≠ 0) {u v w : ℂ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (corner : 0 < turn s v w)
    (noFlip : ¬ (0 < turn s u v ∧ turn s u w < 0) ∧
      ¬ (turn s u v < 0 ∧ 0 < turn s u w)) :
    arcLevel s u w - arcLevel s u v = directionWeight u v := by
  classical
  have ne : u ≠ -u := by
    intro h
    have eq : u = 0 := by linear_combination h / 2
    simp [eq] at hu
  by_cases same : v = u
  · subst v
    simp [arcLevel,directionWeight,ne,corner]
  by_cases opp : v = -u
  · subst v
    rw [turn_neg] at corner
    have neg := neg_pos.mp corner
    have diff : w ≠ -u := by intro h; simp [h] at neg
    simp [arcLevel,directionWeight,ne.symm,diff,not_lt.mpr neg.le]
  have nz : turn s u v ≠ 0 := fun h =>
    (turn_zero_unit hs hu hv h).elim same opp
  have iff : (0 < turn s u w ∨ w = -u) ↔ 0 < turn s u v := by
    rcases lt_or_gt_of_ne nz with h | h
    · have le : turn s u w ≤ 0 := le_of_not_gt fun hw' => noFlip.2 ⟨h,hw'⟩
      have diff : w ≠ -u := by
        intro eq
        rw [eq,turn_neg_right,turn_skew,neg_neg] at corner
        exact (not_lt_of_ge h.le) corner
      simp [not_lt.mpr le,not_lt.mpr h.le,diff]
    · have le : 0 ≤ turn s u w := le_of_not_gt fun hw' => noFlip.1 ⟨h,hw'⟩
      refine iff_of_true ?_ h
      rcases le.eq_or_lt with eq | pos
      · right
        apply (turn_zero_unit hs hu hw eq.symm).resolve_left
        intro same'
        rw [same',turn_skew] at corner
        linarith
      · exact .inl pos
  simp [arcLevel,directionWeight,same,opp,iff]


theorem arcLevel_opposite {s : ℝ} {u v : ℂ} (nz : turn s u v ≠ 0) :
    arcLevel s u v ≠ arcLevel s u (-v) := by
  have n₁ : v ≠ u := fun h => nz (by simp [h])
  have n₂ : v ≠ -u := fun h => nz (by simp [h])
  rcases lt_or_gt_of_ne nz with h | h
  · simp [arcLevel, n₁, n₂, h, not_lt.mpr h.le]
  · simp [arcLevel, n₁, n₂, h, not_lt.mpr h.le]

/-- On the exterior the potential plus the arc indicator is constant.
Opposite edges in a transverse direction therefore have distinct levels. -/
theorem opposite_levels [Fintype V] [DecidableRel G.Adj]
    (p : V → ℂ) (f : Equiv.Perm G.Dart) (outer : G.Dart → Prop)
    (link : ∀ d, (f d).fst = d.snd)
    (step : ∀ d, outer (f d) ↔ outer d)
    (cycle : ∀ d e, outer d → outer e → f.SameCycle d e)
    (noBack : ∀ d, outer d → (f d).snd ≠ d.fst)
    (s : ℝ) (hs : s ≠ 0) (support : SupportsWalk p f outer s)
    (unit : ∀ e : G.Dart, ‖dartVector p e‖ = 1)
    (a b : G.Dart) (ha : outer a) (hb : outer b) (opp : dartVector p b = -dartVector p a)
    (P : V → ℝ)
    (level : ∀ e : G.Dart, P e.fst - P e.snd = directionWeight (dartVector p a) (dartVector p e))
    (d e : G.Dart) (hd : outer d) (he : outer e) (rev : dartVector p e = -dartVector p d)
    (nz : turn s (dartVector p a) (dartVector p d) ≠ 0) : P d.fst ≠ P e.snd := by
  let L (x : G.Dart) := arcLevel s (dartVector p a) (dartVector p x)
  have changeL (x : G.Dart) (hx : outer x) : P (f x).fst + L (f x) = P x.fst + L x := by
    have h : L (f x) - L x = directionWeight (dartVector p a) (dartVector p x) :=
      arcLevel_step hs (unit a) (unit x) (unit (f x)) (support x hx).2.2
        (exterior_no_flip p f outer link step noBack s support a b ha hb opp x hx)
    rw [link]
    linarith [level x]
  have along (n : ℕ) : outer (f^[n] d) ∧ P (f^[n] d).fst + L (f^[n] d) = P d.fst + L d := by
    induction n with
    | zero => exact ⟨hd,rfl⟩
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨(step _).mpr ih.1, (changeL _ ih.1).trans ih.2⟩
  obtain ⟨n, hn⟩ := (cycle d e hd he).exists_nat_pow_eq
  rw [Equiv.Perm.coe_pow] at hn
  have equal := (along n).2
  rw [hn] at equal
  have ne : L d ≠ L e := by unfold L; rw [rev]; exact arcLevel_opposite nz
  have n₁ : dartVector p e ≠ dartVector p a := by
    intro h
    apply nz
    rw [show dartVector p d = -dartVector p a by rw [← h,rev,neg_neg]]
    simp
  have n₂ : dartVector p e ≠ -dartVector p a := by
    intro h
    apply nz
    rw [neg_injective (rev.symm.trans h)]
    simp
  have h := level e
  simp only [directionWeight, if_neg n₁, if_neg n₂, sub_zero] at h
  intro eq
  apply ne
  linarith

end Erdos99Local


namespace Erdos99Local

open SimpleGraph
open scoped InnerProductSpace

/-- Among three successive directions, the last must reverse the first
if every transverse pair satisfies the rhombus bound. -/
theorem third_direction {s : ℝ} (hs : s ≠ 0) {u v w : ℂ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (uv : 0 < turn s u v) (vw : 0 < turn s v w)
    (small₁ : |⟪u,v⟫_ℝ| < 1 / 2) (small₂ : |⟪v,w⟫_ℝ| < 1 / 2)
    (small₃ : turn s u w ≠ 0 → |⟪u,w⟫_ℝ| < 1 / 2) : w = -u := by
  let L := Complex.orthonormalBasisOneI.repr
  have large := three_directions (L u) (L v) (L w)
    ((L.norm_map u).trans hu) ((L.norm_map v).trans hv) ((L.norm_map w).trans hw)
  rw [L.inner_map_map, L.inner_map_map, L.inner_map_map] at large
  have zero : turn s u w = 0 := by
    by_contra ne
    exact large.elim (not_le.mpr small₁)
      (fun h => h.elim (not_le.mpr (small₃ ne)) (not_le.mpr small₂))
  apply (turn_zero_unit hs hu hw zero).resolve_left
  intro eq
  rw [eq, turn_skew] at vw
  linarith

variable {V : Type*} {G : SimpleGraph V}

/-- Once the exterior vectors reverse every two steps, the exterior
closes in four steps and every exterior vertex is less than two away. -/
theorem outer_distance_lt_two [Fintype V] [DecidableRel G.Adj]
    (p : V → ℂ) (f : Equiv.Perm G.Dart) (outer : G.Dart → Prop)
    (link : ∀ d, (f d).fst = d.snd)
    (step : ∀ d, outer (f d) ↔ outer d)
    (cycle : ∀ d e, outer d → outer e → f.SameCycle d e)
    (unit : ∀ e : G.Dart, ‖dartVector p e‖ = 1)
    (reverse : ∀ d, outer d → dartVector p (f (f d)) = -dartVector p d)
    (small : ∀ d, outer d → |⟪dartVector p d,dartVector p (f d)⟫_ℝ| < 1 / 2)
    (a b : G.Dart) (ha : outer a) (hb : outer b) : dist (p a.fst) (p b.fst) < 2 := by
  have four (d : G.Dart) (hd : outer d) : p (f (f (f (f d)))).fst = p d.fst := by
    have h := reverse d hd
    have k := reverse (f d) ((step d).mpr hd)
    unfold dartVector at h k
    simp only [link] at h k ⊢
    linear_combination (norm := abel) h + k
  have reach (n : ℕ) : outer (f^[n] a) := by
    induction n with
    | zero => exact ha
    | succ i ih => rw [Function.iterate_succ_apply']; exact (step _).mpr ih
  have all (n : ℕ) : dist (p a.fst) (p (f^[n] a).fst) < 2 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      match n with
      | 0 => simp
      | 1 =>
        rw [_root_.dist_comm, dist_eq_norm]
        change ‖p (f a).fst - p a.fst‖ < 2
        rw [link]
        exact (unit a).trans_lt (by norm_num)
      | 2 =>
        rw [_root_.dist_comm, dist_eq_norm]
        change ‖p (f (f a)).fst - p a.fst‖ < 2
        have eq : p (f (f a)).fst - p a.fst = dartVector p a + dartVector p (f a) := by
          unfold dartVector; simp only [link]; abel
        rw [eq]
        have h := norm_add_sq_real (dartVector p a) (dartVector p (f a))
        rw [unit,unit] at h
        nlinarith [(abs_lt.mp (small a ha)).2]
      | 3 =>
        have h := unit (f (f (f a)))
        unfold dartVector at h
        rw [← link (f (f (f a))), four a ha] at h
        rw [dist_eq_norm]
        exact h.trans_lt (by norm_num)
      | k + 4 =>
        rw [Function.iterate_add_apply, show f^[k] (f^[4] a) = f^[4] (f^[k] a) by
          rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply]]
        change dist (p a.fst) (p (f (f (f (f (f^[k] a))))).fst) < 2
        rw [four _ (reach k)]
        exact ih k (by omega)
  obtain ⟨n, hn⟩ := (cycle a b ha hb).exists_nat_pow_eq
  rw [← hn, Equiv.Perm.coe_pow]
  exact all n

end Erdos99Local


namespace Erdos99Local

open SimpleGraph
open scoped InnerProductSpace

theorem strict_mixed_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (diameter : SimpleGraph V) [DecidableRel diameter.Adj]
    (p : V → ℂ) (conn : G.Connected) (size : 4 ≤ Fintype.card V)
    (free : ¬ ∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a)
    (unit : ∀ ⦃v w⦄, G.Adj v w ↔ dist (p v) (p w) = 1)
    (separated : ∀ ⦃v w⦄, v ≠ w → 1 ≤ dist (p v) (p w))
    (matching : ∀ ⦃x y z⦄, diameter.Adj x y → diameter.Adj x z → y = z)
    (maximal : ∀ ⦃v w⦄, diameter.Adj v w → ∀ u, dist (p u) (p w) ≤ dist (p v) (p w))
    (far : diameter.Dart) (large : 2 ≤ dist (p far.fst) (p far.snd)) :
    G.edgeFinset.card + diameter.edgeFinset.card + 2 < 2 * Fintype.card V := by
  by_contra! bad
  obtain ⟨rotation, outer, orbit, step, cycle, unique, covers, _, integrate, quad, tracks⟩ :=
    tracks_of_mixed_equality G diameter p conn size free unit separated matching maximal bad
  let f := faceSuccessor rotation
  let T := trackStep rotation
  obtain ⟨first,hfirst,fst⟩ := covers far
  obtain ⟨last,hlast,snd⟩ := covers far.symm
  have next (d : G.Dart) (hd : outer d) : outer (f d) := (step d).mpr hd
  have noBack (d : G.Dart) (hd : outer d) : (f d).snd ≠ d.fst := by
    intro back
    have eq : f (f d) = d := unique _ _ (next _ (next _ hd)) hd back
    have inj := faceSuccessor_four_distinct_vertices conn size rotation orbit
      d (f d) d (f d) rfl eq rfl eq
    exact (by decide : (0 : Fin 4) ≠ 2) (inj (a₁ := 0) (a₂ := 2) rfl)
  have length (e : G.Dart) : ‖dartVector p e‖ = 1 := by
    rw [dartVector, ← dist_eq_norm]
    exact unit.mp e.adj.symm
  obtain ⟨s,hs,support⟩ := orient_exterior p f outer (faceSuccessor_fst rotation)
    step cycle noBack (fun d hd => ⟨(tracks d hd).1, (tracks d hd).2.1⟩) first hfirst
  have pair (a d : G.Dart) (ha : outer a) (hd : outer d)
      (nz : turn s (dartVector p a) (dartVector p d) ≠ 0) :
      |⟪dartVector p a,dartVector p d⟫_ℝ| < 1 / 2 := by
    obtain ⟨m,_,hb,_,_,opp⟩ := (tracks a ha).2.2
    obtain ⟨n,_,he,inside,along,rev⟩ := (tracks d hd).2.2
    obtain ⟨P, level⟩ := integrate (directionWeight (dartVector p a))
      (directionWeight_neg _)
    have diff := opposite_levels p f outer (faceSuccessor_fst rotation) step cycle noBack
      s hs support length a (T^[m] a).symm ha hb opp P level d (T^[n] d).symm hd he rev nz
    rw [real_inner_comm]
    exact strip_level_change p rotation outer _ P level (fun e h => (quad e h).2.2)
      d n inside along diff
  have small (d : G.Dart) (hd : outer d) :
      |⟪dartVector p d,dartVector p (f d)⟫_ℝ| < 1 / 2 :=
    pair d (f d) hd (next d hd) (support d hd).2.2.ne'
  have reverse (d : G.Dart) (hd : outer d) : dartVector p (f (f d)) = -dartVector p d :=
    third_direction hs (length d) (length (f d)) (length (f (f d))) (support d hd).2.2
      (support _ (next d hd)).2.2 (small d hd) (small _ (next d hd))
      (pair _ _ hd (next _ (next _ hd)))
  have short := outer_distance_lt_two p f outer (faceSuccessor_fst rotation) step cycle
    length reverse small first last hfirst hlast
  rw [fst, snd] at short
  exact (not_lt_of_ge large) short

end Erdos99Local


namespace Erdos99Local

open Finset Metric Relation
open scoped Classical

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def distanceGraph (S : Finset Plane) (r : ℝ) : SimpleGraph S where
  Adj x y := x ≠ y ∧ dist (x : Plane) (y : Plane) = r
  symm := ⟨fun _ _ h => ⟨h.1.symm, dist_comm _ _ |>.trans h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem row_count (S : Finset Plane) (r : ℝ) [DecidableRel (distanceGraph S r).Adj] :
    (((S ×ˢ S).filter fun z => z.1 ≠ z.2 ∧ dist z.1 z.2 = r).image
      (fun z => Sym2.mk z.1 z.2)).card = (distanceGraph S r).edgeFinset.card := by
  classical
  let val : S → Plane := Subtype.val
  rw [← card_image_of_injective (distanceGraph S r).edgeFinset
    (Sym2.map.injective (show Function.Injective val from Subtype.val_injective))]
  congr 1
  ext e
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp h
    obtain ⟨hp,ne,eq⟩ := mem_filter.mp hab
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    refine mem_image.mpr ⟨s((⟨a,ha⟩ : S),(⟨b,hb⟩ : S)), ?_, rfl⟩
    rw [SimpleGraph.mem_edgeFinset]
    exact ⟨fun h => ne (congrArg val h),eq⟩
  · intro h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    induction z using Sym2.inductionOn with
    | _ a b =>
      rw [SimpleGraph.mem_edgeFinset] at hz
      change a ≠ b ∧ dist (val a) (val b) = r at hz
      exact mem_image.mpr ⟨(val a,val b), mem_filter.mpr
        ⟨mem_product.mpr ⟨a.property,b.property⟩,fun h => hz.1 (Subtype.ext h),hz.2⟩,rfl⟩

theorem distance_connected (S : Finset Plane) (ne : S.Nonempty)
    (connected : ∀ p ∈ S, ∀ q ∈ S,
      ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ dist x y = 1) p q) :
    (distanceGraph S 1).Connected := by
  have hne : Nonempty S := ne.to_subtype
  refine ⟨?_⟩
  intro a b
  have move {y : Plane} (h : ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ dist x y = 1) a.val y)
      (hy : y ∈ S) : (distanceGraph S 1).Reachable a ⟨y,hy⟩ := by
    induction h with
    | refl => exact SimpleGraph.Reachable.rfl
    | @tail x y _ edge ih =>
      have ad : (distanceGraph S 1).Adj ⟨x,edge.1⟩ ⟨y,hy⟩ := by
        refine ⟨?_,edge.2.2⟩
        intro eq
        have same : x = y := congrArg Subtype.val eq
        have bad := edge.2.2
        simp [same] at bad
      exact (ih edge.1).trans ad.reachable
  exact move (connected a a.property b b.property) b.property

theorem finite_diameter_pair (S : Finset Plane) (large : 2 ≤ diam (S : Set Plane)) :
    ∃ a b : S, a ≠ b ∧ dist a.val b.val = diam (S : Set Plane) := by
  classical
  have ne : S.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h] at large
    norm_num at large
  obtain ⟨⟨a,b⟩,hab,best⟩ := exists_max_image (S ×ˢ S) (fun z => dist z.1 z.2) (ne.product ne)
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  have d : dist a b = diam (S : Set Plane) :=
    le_antisymm (dist_le_diam_of_mem S.finite_toSet.isBounded ha hb)
      (diam_le_of_forall_dist_le dist_nonneg fun x hx y hy => best (x,y) (mem_product.mpr ⟨hx,hy⟩))
  refine ⟨⟨a,ha⟩,⟨b,hb⟩,?_,d⟩
  intro eq
  have same : a = b := congrArg Subtype.val eq
  rw [same, dist_self] at d
  linarith

def finiteTarget : Prop :=
  let E := EuclideanSpace ℝ (Fin 2)
  let rows (S : Finset E) (d : ℝ) : ℕ := by
    classical
    exact (((S ×ˢ S).filter fun z => z.1 ≠ z.2 ∧ dist z.1 z.2 = d).image
      (fun z => Sym2.mk z.1 z.2)).card
  ∀ S : Finset E,
    (∀ p ∈ S, ∀ q ∈ S, p ≠ q → 1 ≤ dist p q) →
    (¬ ∃ p ∈ S, ∃ q ∈ S, ∃ r ∈ S, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1) →
    (¬ ∃ p ∈ S, ∃ q ∈ S, ∃ r ∈ S, q ≠ r ∧
      dist p q = diam (S : Set E) ∧ dist p r = diam (S : Set E)) →
    (∀ p ∈ S, ∀ q ∈ S, ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ dist x y = 1) p q) →
    2 ≤ diam (S : Set E) → rows S 1 + rows S (diam (S : Set E)) + 2 < 2 * S.card

theorem finite_mixed_bound : finiteTarget := by
  classical
  unfold finiteTarget
  intro E rows S sep free matchD connected large
  let D := diam (S : Set Plane)
  let G := distanceGraph S 1
  let H := distanceGraph S D
  obtain ⟨a,b,ne,far⟩ := finite_diameter_pair S large
  have count (r : ℝ) : rows S r = (distanceGraph S r).edgeFinset.card := row_count S r
  rw [count, count, ← Fintype.card_coe S]
  change G.edgeFinset.card + H.edgeFinset.card + 2 < 2 * Fintype.card S
  by_cases size : 4 ≤ Fintype.card S
  · let L := Complex.orthonormalBasisOneI.repr.symm
    let p : S → ℂ := fun v => L v.val
    have distP (u v : S) : dist (p u) (p v) = dist u.val v.val := L.dist_map _ _
    let dart : H.Dart := ⟨(a,b),ne,far⟩
    apply strict_mixed_bound G H p (distance_connected S ⟨a,a.property⟩ connected) size
      _ _ _ _ _ dart
    · change 2 ≤ dist (p a) (p b)
      rwa [distP,far]
    · rintro ⟨x,y,z,h₁,h₂,h₃⟩
      exact free ⟨x,x.property,y,y.property,z,z.property,h₁.2,h₂.2,(dist_comm _ _).trans h₃.2⟩
    · intro x y
      rw [distP]
      refine ⟨fun h => h.2, fun h => ⟨?_,h⟩⟩
      intro he
      simp [he] at h
    · intro x y h
      rw [distP]
      exact sep x x.property y y.property (fun e => h (Subtype.ext e))
    · intro x y z hy hz
      by_contra h
      exact matchD ⟨x,x.property,y,y.property,z,z.property,fun e => h (Subtype.ext e),hy.2,hz.2⟩
    · intro x y h u
      rw [distP,distP,h.2]
      exact dist_le_diam_of_mem S.finite_toSet.isBounded u.property y.property
  · have dis : Disjoint G.edgeFinset H.edgeFinset := by
      apply disjoint_left.mpr
      intro e he hf
      induction e using Sym2.inductionOn with
      | _ x y =>
        rw [SimpleGraph.mem_edgeFinset] at he hf
        have h : (1 : ℝ) = diam (S : Set Plane) := he.2.symm.trans hf.2
        linarith
    have bound := (G ⊔ H).card_edgeFinset_le_card_choose_two
    rw [SimpleGraph.edgeFinset_sup, card_union_of_disjoint dis] at bound
    have low : 1 < Fintype.card S := Fintype.one_lt_card_iff_nontrivial.mpr ⟨⟨a,b,ne⟩⟩
    have cases : Fintype.card S = 2 ∨ Fintype.card S = 3 := by omega
    rcases cases with h | h <;> rw [h] at bound ⊢ <;> norm_num [Nat.choose] at bound <;> omega

end Erdos99Local

namespace RegularPacking
open Filter Metric EuclideanGeometry
open scoped InnerProductSpace Topology BigOperators
open scoped Classical


theorem pair_projection (A : Finset ℝ²) (d : ℝ) (hd : 0 < d) :
    ((A ×ˢ A).filter (fun z => dist z.1 z.2=d)).card ≤
    2*(((A ×ˢ A).filter fun z => z.1≠z.2 ∧ dist z.1 z.2=d).image
      (fun z => Sym2.mk z.1 z.2)).card := by
  classical
  let T := (A ×ˢ A).filter fun z => dist z.1 z.2=d
  have he : (A ×ˢ A).filter (fun z => z.1≠z.2 ∧ dist z.1 z.2=d) = T := by
    ext z
    simp only [T,Finset.mem_filter]
    constructor
    · exact fun h => ⟨h.1,h.2.2⟩
    · rintro ⟨h,h'⟩
      exact ⟨h,by intro ht; rw [ht,dist_self] at h'; linarith,h'⟩
  rw [he]
  apply Finset.card_le_mul_card_image
  intro b hb
  obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hb
  have hu : (T.filter fun w => Sym2.mk w.1 w.2=Sym2.mk z.1 z.2) ⊆ {z,z.swap} := by
    intro w hw
    simpa only [Finset.mem_insert,Finset.mem_singleton] using
      (Sym2.mk_eq_mk_iff (p:=w) (q:=z)).mp (Finset.mem_filter.mp hw).2
  refine (Finset.card_le_card hu).trans ?_
  by_cases h : z=z.swap
  · have hh : ({z,z.swap} : Finset (ℝ² × ℝ²))={z} := by ext w; simp; grind
    simp [hh]
  · rw [Finset.card_pair h]

-- Uses the connected mixed edge count from @ddanila, already checked in the project.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ad8b4e82fd8a9c8b0bee5552f01b35ebb3592173/proofs/Erdos99.erdos_99.R3.H2.R2.H2.R1.H1.R1.H2.lean
theorem diameter_fork (A : Finset ℝ²) (hne : A.Nonempty)
    (hD : 2 ≤ diam (A : Set ℝ²))
    (hs : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → 1 ≤ dist i j)
    (hm : ∀ B : Finset ℝ², B.card=A.card →
      (∀ i ∈ B, ∀ j ∈ B, i ≠ j → 1 ≤ dist i j) → diam (A : Set ℝ²) ≤ diam (B : Set ℝ²))
    (ht : ¬∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, dist p q=1 ∧ dist q r=1 ∧ dist p r=1) :
    ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, q ≠ r ∧
      dist p q=diam (A : Set ℝ²) ∧ dist p r=diam (A : Set ℝ²) := by
  classical
  by_contra hn
  obtain ⟨B,S,_,_,_,hb,htri,_,hmatch,hsub,hΔ,_,hconn,_,_,hcount,_⟩ :=
    regular_core A _ 1 hne (by linarith) zero_lt_one rfl hs hm ht
  have hno : ¬∃ p ∈ S, ∃ q ∈ S, ∃ r ∈ S, q ≠ r ∧
      dist p q=diam (S : Set ℝ²) ∧ dist p r=diam (S : Set ℝ²) := by
    rw [hΔ]
    exact fun ⟨x,hx,y,hy,z,hz,h⟩ => hmatch hn ⟨x,hsub hx,y,hsub hy,z,hsub hz,h⟩
  have hn' : ¬∃ p ∈ S, ∃ q ∈ S, ∃ r ∈ S, dist p q=1 ∧ dist q r=1 ∧ dist p r=1 :=
    fun ⟨x,hx,y,hy,z,hz,h⟩ => htri ⟨x,hsub hx,y,hsub hy,z,hsub hz,h⟩
  have hs' (p) (hp : p ∈ S) (q) (hq : q ∈ S) := hb p (hsub hp) q (hsub hq)
  have he : 2 ≤ diam (S : Set ℝ²) := hΔ.symm ▸ hD
  have hmixed := Erdos99Local.finite_mixed_bound S hs' hn' hno hconn he
  have h₁ := pair_projection S 1 zero_lt_one
  have h₂ := pair_projection S (diam (S : Set ℝ²)) (by linarith)
  rw [← hΔ] at hcount
  dsimp only at hmixed
  omega

end RegularPacking

open Filter Metric EuclideanGeometry
open scoped InnerProductSpace Topology BigOperators

theorem OMA.solution : OMA.R_Erdos99_erdos_99_R3_H2_R2.H2 := by
  unfold OMA.R_Erdos99_erdos_99_R3_H2_R2.H2
  intro E
  filter_upwards [Filter.eventually_ge_atTop (9:ℕ)] with n hn
  intro A hcard hsep hunit hlo _ _ _ _ _ _ _ _ htri _ hmatch _
  by_contra hno
  have hD : 2 ≤ diam (A : Set E) := by
    have hh : (9:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [Real.sqrt_nonneg (n:ℝ),Real.sq_sqrt (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have hne : A.Nonempty := by obtain ⟨p,hp,_⟩ := hunit; exact ⟨p,hp⟩
  apply hmatch
  apply RegularPacking.diameter_fork A hne hD hsep _ htri
  intro B hB hs
  exact le_of_not_gt (fun h => hno ⟨B,hB.trans hcard,hs,h⟩)
