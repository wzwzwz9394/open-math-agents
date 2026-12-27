import OMAReductions.R_Erdos99_erdos_99_R3

-- Reduction Erdos99.erdos_99.R3.H2.R3 of step Erdos99.erdos_99.R3.H2
-- Credit: @vovakirdan

/-
# An intrinsically rigid contact component and freely movable points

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

For n at least five million, sparse_profile gives strictly more than
24.9 percent loose vertices in a nearby optimum with the same n and
diameter. The rigid set alone has diameter more than 1.09 times the
circular lattice bound with additive constant three for its own size.
The two remaining questions are global packing problems for this
smaller rigid set and the freely movable complement.

The important geometric step is support_overlap: two rigid stresses
meet in at least two points. A path connecting a positive-tension
diameter separates the remaining long chords. A signed distance field
then rules out an isolated hinge. All active vertices synchronize.
Every remaining vertex has a full open neighborhood of independent
motions. This is a structural theorem for a hypothetical triangle-free
minimizer. It does not settle the full question.
-/

namespace OMA.R_Erdos99_erdos_99_R3_H2_R3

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

theorem diameter_vector_gap (p q u v : ℝ²) (D : ℝ)
    (h₁ : dist p q=D) (h₂ : dist u v=D) (h₃ : dist p v ≤ D) (h₄ : dist q u ≤ D) :
    dist p u^2+dist q v^2 ≤ dist (p-q) (u-v)^2 := by
  have he : dist (p-q) (u-v)^2+dist p v^2+dist q u^2 =
      dist p q^2+dist u v^2+dist p u^2+dist q v^2 := by
    simp only [plane_sq,PiLp.sub_apply]
    ring
  rw [h₁,h₂] at he
  linarith only [he,pow_le_pow_left₀ dist_nonneg h₃ 2,pow_le_pow_left₀ dist_nonneg h₄ 2]

-- Credit: @Stratkoss, for the normalization of Euclidean disk volume.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos99.erdos_99.R3.lean#L719-L729
lemma planar_ball_volume {p : ℝ²} {ρ : ℝ} (hρ : 0 ≤ ρ) :
    volume (Metric.ball p ρ) = ENNReal.ofReal (Real.pi * ρ ^ 2) := by
  rw [EuclideanSpace.volume_ball]
  simp only [Fintype.card_fin, Nat.cast_ofNat]
  have hsqpi : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  have hgam : Real.Gamma ((2 : ℝ) / 2 + 1) = 1 := by
    have : (2 : ℝ) / 2 + 1 = 2 := by norm_num
    rw [this, Real.Gamma_two]
  rw [hsqpi, hgam, div_one, ← ENNReal.ofReal_pow hρ, ← ENNReal.ofReal_mul (sq_nonneg ρ)]
  congr 1; ring

set_option maxHeartbeats 1300000 in
theorem diameter_annulus (A : Finset ℝ²) (D : ℝ) (hD : 1 < D)
    (hs : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → 1 ≤ dist i j)
    (hd : ∀ i ∈ A, ∀ j ∈ A, dist i j ≤ D) :
    ((((A ×ˢ A).filter fun z => dist z.1 z.2=D).card : ℕ) : ℝ) ≤ 8*D := by
  let T := (A ×ˢ A).filter fun z => dist z.1 z.2=D
  let u := fun z : ℝ² × ℝ² => z.1-z.2
  have ht (z) (hz : z ∈ T) : z.1 ∈ A ∧ z.2 ∈ A ∧ dist z.1 z.2=D := by
    obtain ⟨hm,he⟩ := Finset.mem_filter.mp hz
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hm
    exact ⟨h₁,h₂,he⟩
  have hu (z) (hz : z ∈ T) : dist (u z) 0=D := by
    simpa [u,dist_eq_norm] using (ht _ hz).2.2
  have hsep (z) (hz : z ∈ T) (w) (hw : w ∈ T) (hne : z ≠ w) : 1 ≤ dist (u z) (u w) := by
    obtain ⟨ha,hb,h₁⟩ := ht _ hz
    obtain ⟨hc,he,h₂⟩ := ht _ hw
    have hg := diameter_vector_gap _ _ _ _ D h₁ h₂ (hd _ ha _ he) (hd _ hb _ hc)
    change dist z.1 w.1^2+dist z.2 w.2^2 ≤ dist (u z) (u w)^2 at hg
    by_cases h : z.1=w.1
    · have h' : z.2 ≠ w.2 := fun hh => hne (Prod.ext h hh)
      nlinarith [hs _ hb _ he h',dist_nonneg (x:=u z) (y:=u w),sq_nonneg (dist z.1 w.1)]
    · nlinarith [hs _ ha _ hc h,dist_nonneg (x:=u z) (y:=u w),sq_nonneg (dist z.2 w.2)]
  let K := fun z => Metric.ball (u z) (1/2)
  let B := ⋃ z ∈ T, K z
  have hdis : (T : Set (ℝ² × ℝ²)).PairwiseDisjoint K := by
    intro z hz w hw hne
    exact Metric.ball_disjoint_ball (by linarith [hsep _ hz _ hw hne])
  have hinner : Disjoint B (Metric.ball (0:ℝ²) (D-1/2)) := by
    rw [Set.disjoint_left]
    intro x hx hh
    obtain ⟨z,hz,hx⟩ := Set.mem_iUnion₂.mp hx
    have h₀ : dist x 0 < D-1/2 := Metric.mem_ball.mp hh
    have h₁ : dist x (u z)<1/2 := Metric.mem_ball.mp hx
    linarith [dist_triangle_left (u z) 0 x,hu z hz]
  have houter : B ∪ Metric.ball (0:ℝ²) (D-1/2) ⊆ Metric.ball 0 (D+1/2) := by
    intro x hx
    rcases hx with h|h
    · obtain ⟨z,hz,hx⟩ := Set.mem_iUnion₂.mp h
      have hh : dist x (u z)<1/2 := Metric.mem_ball.mp hx
      exact Metric.mem_ball.mpr (by linarith [dist_triangle x (u z) 0,hu z hz])
    · exact Metric.mem_ball.mpr (lt_trans (Metric.mem_ball.mp h) (by linarith))
  have hvol : volume B=ENNReal.ofReal ((T.card:ℝ)*(Real.pi*(1/2)^2)) := by
    unfold B
    rw [MeasureTheory.measure_biUnion_finset hdis (fun _ _ => measurableSet_ball)]
    simp only [K,planar_ball_volume (by norm_num : (0:ℝ) ≤ 1/2), Finset.sum_const,
      nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have he := (measure_mono houter : volume _ ≤ volume _)
  rw [measure_union hinner measurableSet_ball,hvol,planar_ball_volume (by linarith : 0 ≤ D-1/2),
    planar_ball_volume (by linarith : 0 ≤ D+1/2),← ENNReal.ofReal_add (by positivity) (by positivity)] at he
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp he
  change (T.card:ℝ) ≤ 8*D
  apply le_of_mul_le_mul_left _ Real.pi_pos
  linarith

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

theorem sparse_count (A S : Finset ℝ²) (D : ℝ) (hd : 1 < D)
    (hsub : S ⊆ A)
    (hs : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → 1 ≤ dist i j)
    (hu : ∀ i ∈ A, ∀ j ∈ A, dist i j ≤ D)
    (h : ((A ×ˢ A).filter fun z => dist z.1 z.2=1).card < 3*A.card)
    (hc : 4*S.card ≤ ((S ×ˢ S).filter (fun z => dist z.1 z.2=1)).card+
      ((S ×ˢ S).filter (fun z => dist z.1 z.2=D)).card + 4) :
    (A.card:ℝ) < 4*((A \ S).card:ℝ) + 8*D + 4 := by
  have ht := diameter_annulus S D hd (fun _ hp _ hq => hs _ (hsub hp) _ (hsub hq))
    (fun _ hp _ hq => hu _ (hsub hp) _ (hsub hq))
  have hm : ((S ×ˢ S).filter fun z => dist z.1 z.2=1).card ≤
      ((A ×ˢ A).filter fun z => dist z.1 z.2=1).card := by
    refine Finset.card_le_card ?_
    intro z hz
    obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hz
    obtain ⟨hp,hq⟩ := Finset.mem_product.mp ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsub hp,hsub hq⟩,hb⟩
  have hsize := Finset.card_sdiff_add_card_eq_card hsub
  have hv : A.card < 4*(A \ S).card+
      ((S ×ˢ S).filter fun z => dist z.1 z.2=D).card + 4 := by omega
  have hcast : (A.card:ℝ) < 4*((A \ S).card:ℝ)+
      (((S ×ˢ S).filter fun z => dist z.1 z.2=D).card:ℝ) + 4 := by exact_mod_cast hv
  linarith

theorem quarter_lower (n l : ℕ) (D : ℝ) (hn : 5000000 ≤ n)
    (hu : D ≤ Real.sqrt (2*Real.sqrt 3/Real.pi*(n:ℝ))+3)
    (h : (n:ℝ) < 4*l + 8*D + 4) :
    249*n < 1000*l := by
  have h₀ : (5000000:ℝ) ≤ n := by exact_mod_cast hn
  have ht : 2*Real.sqrt 3/Real.pi ≤ (1.051:ℝ)^2 := by
    apply (div_le_iff₀ Real.pi_pos).mpr
    have hu : Real.sqrt 3 < (1.733:ℝ) := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    linarith [Real.pi_gt_d2]
  have h₁ := Real.sq_sqrt (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  have h₂ : 2200 ≤ Real.sqrt n := by nlinarith [Real.sqrt_nonneg n]
  have h₃ : Real.sqrt (2*Real.sqrt 3/Real.pi*(n:ℝ)) ≤ 1.051*Real.sqrt n := by
    apply Real.sqrt_le_iff.mpr
    rw [mul_pow,h₁]
    exact ⟨by positivity,mul_le_mul_of_nonneg_right ht (by positivity)⟩
  have h₄ : 2200*Real.sqrt n ≤ n := by nlinarith
  have he : 249*(n:ℝ) < 1000*l := by linarith
  exact_mod_cast he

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
theorem side_test {u v s t x y : ℝ} (hu : 0 < u) (hs : s < 0)
    (hd : 0 < u*s+v*t)
    (hp : 0 < u*x+v*y) (hq : 0 < s*(x-1)+t*y)
    (h₁ : 1 ≤ x^2+y^2) :
    0 < v*y := by
  by_contra! h
  have ht : 0 < v*t := by linarith [mul_neg_of_pos_of_neg hu hs]
  have hty : t*y ≤ 0 := by
    by_contra! hg
    have hh := mul_nonpos_of_nonpos_of_nonneg h hg.le
    have hpos := mul_pos ht (sq_pos_of_ne_zero (show y ≠ 0 by intro hy; simp [hy] at hg))
    linarith only [hh,hpos]
  have hxl : 0 < x := pos_of_mul_pos_right (by linarith only [h,hp]) hu.le
  have hxr : x < 1 := sub_neg.mp (neg_of_mul_pos_left (by linarith only [hty,hq]) hs.le)
  have hmn : x*(1-x) ≤ y^2 := by linarith only [h₁,hxr]
  have hab : (-v*y)*(-t*y) < (u*x)*(s*(x-1)) :=
    mul_lt_mul_of_nonneg_of_pos (by linarith only [hp]) (by linarith only [hq])
      (by linarith only [h]) (mul_pos_of_neg_of_neg hs (sub_neg.mpr hxr))
  have hh := mul_pos hd (mul_pos hxl (sub_pos.mpr hxr))
  have hg := mul_le_mul_of_nonneg_left hmn ht.le
  linarith only [hab,hh,hg]

set_option maxHeartbeats 1300000 in
theorem exposed_pin_edge (A : Finset ℝ²) (D : ℝ) (hD : 3 ≤ D)
    (hs : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → 1 ≤ dist i j)
    (hmax : ∀ i ∈ A, ∀ j ∈ A, dist i j ≤ D)
    (a b p q : ℝ²) (ha : a ∈ A) (hb : b ∈ A) (hp : p ∈ A) (hq : q ∈ A)
    (hab : dist a b=1) (hap : dist a p=D) (hbq : dist b q=D) :
    ∃ n : ℝ², ⟪b-a,n⟫_ℝ = 0 ∧ n ≠ 0 ∧
      ∀ z ∈ A, z ≠ a → z ≠ b → 0 < ⟪z-a,n⟫_ℝ := by
  obtain ⟨X,Y,_,n,hxa,hxb,hya,hyb,hn,_,hy,hd⟩ :=
    axis_coordinates a b 1 hab zero_lt_one
  have hle (i) (hi : i ∈ A) (j) (hj : j ∈ A) :
      (X i-X j)^2+(Y i-Y j)^2 ≤ D^2 := by
    rw [← hd]
    exact pow_le_pow_left₀ dist_nonneg (hmax _ hi _ hj) 2
  have hge (i) (hi : i ∈ A) (j) (hj : j ∈ A) (hne : i ≠ j) :
      1 ≤ (X i-X j)^2+(Y i-Y j)^2 := by
    rw [← hd]
    nlinarith [hs _ hi _ hj hne]
  have h₁ := hd a p
  have h₂ := hd b q
  rw [hxa,hya,hap] at h₁
  rw [hxb,hyb,hbq] at h₂
  have h₃ := hle b hb p hp
  have h₄ := hle a ha q hq
  rw [hxb,hyb] at h₃
  rw [hxa,hya] at h₄
  have hpx : 0 < X p := by linarith only [h₁,h₃]
  have hqx : X q-1 < 0 := by linarith only [h₂,h₄]
  have hdot : 0 < X p*(X q-1)+Y p*Y q := by
    have h₅ := hle p hp q hq
    have h₈ : X p-X q ≤ D := by nlinarith only [h₅,hD,sq_nonneg (Y p-Y q)]
    nlinarith only [h₁,h₂,h₅,h₈,hD]
  have hpy : Y p ≠ 0 := by
    intro he; rw [he] at hdot
    linarith [mul_neg_of_pos_of_neg hpx hqx]
  refine ⟨Y p • n,?_,smul_ne_zero hpy hn,?_⟩
  · rw [inner_smul_right,← hy,hyb,hya,sub_zero,mul_zero]
  · intro z hz hza hzb
    have hd₁ := hle p hp z hz
    have hd₂ := hle q hq z hz
    have hz₁ := hge z hz a ha hza
    have hz₂ := hge z hz b hb hzb
    rw [hxa,hya] at hz₁
    rw [hxb,hyb] at hz₂
    rw [inner_smul_right,← hy,hya,sub_zero]
    exact side_test (x:=X z) hpx hqx hdot (by linarith only [h₁,hd₁,hz₁])
      (by linarith only [h₂,hd₂,hz₂]) (by linarith only [hz₁])

theorem is_blocked (S : Finset ℝ²) (D : ℝ) (hd : 1 < D)
    (hlock : ∀ v : ℝ² → ℝ²,
      (∀ p ∈ S, ∀ q ∈ S, dist p q=1 → 0 ≤ ⟪p-q,v p-v q⟫_ℝ) →
      (∀ p ∈ S, ∀ q ∈ S, dist p q=D → ⟪p-q,v p-v q⟫_ℝ ≤ 0) →
      ∃ (t : ℝ) (u : ℝ²), ∀ p ∈ S, v p=u+t • (WithLp.toLp 2 ![-p 1,p 0] : ℝ²))
    (hstar : ∀ p : ℝ², ∃ x ∈ S, ∃ y ∈ S, dist x y=D ∧ x ≠ p ∧ y ≠ p)
    (p) (hp : p ∈ S) (n : ℝ²) (hn : n ≠ 0) :
    (∃ q ∈ S, dist p q=1 ∧ 0 < ⟪q-p,n⟫_ℝ) ∨ (∃ q ∈ S, dist p q=D ∧ ⟪q-p,n⟫_ℝ < 0) := by
  classical
  by_contra! h
  let v (i : ℝ²) := if i=p then n else 0
  have he (q : ℝ²) (hneq : p ≠ q) : ⟪p-q,v p-v q⟫_ℝ = -⟪q-p,n⟫_ℝ := by
    rw [show v p=n from if_pos rfl,show v q=0 from if_neg hneq.symm,
      sub_zero,← neg_sub q p,inner_neg_left]
  have hboth := supported_velocity S {p} D v (by
    intro i hi; exact if_neg (mt Finset.mem_singleton.mpr hi)) (by
    intro i hi q hq
    obtain rfl := Finset.mem_singleton.mp hi
    constructor
    · intro hd
      rw [he _ (by intro h'; rw [h',dist_self] at hd; norm_num at hd)]
      exact neg_nonneg.mpr (h.1 q hq hd)
    · intro he'
      rw [he _ (by intro h'; rw [h',dist_self] at he'; linarith)]
      exact neg_nonpos.mpr (h.2 q hq he'))
  obtain ⟨x,hx,y,hy,hh,hxp,hyp⟩ := hstar p
  have hxy : x ≠ y := by intro h; rw [h,dist_self] at hh; linarith
  have hu := fixed_bar_pair S v (hlock _ hboth.1 hboth.2) x hx y hy hxy
    (by simp [v,hxp,hyp]) p hp
  exact hn (by simpa [v,hxp] using hu)

theorem exposed_degree (A : Finset ℝ²) (p : ℝ²) (T : Finset ℝ²)
    (ha : T ⊆ A) (hn : ∀ a ∈ T, a ≠ p)
    (he : ∀ q ∈ T, ∃ n : ℝ², ⟪q-p,n⟫_ℝ = 0 ∧ n ≠ 0 ∧
      ∀ z ∈ A, z ≠ p → z ≠ q → 0 < ⟪z-p,n⟫_ℝ) :
    T.card ≤ 2 := by
  by_contra! h
  obtain ⟨a,b,c,h₁,h₂,h₃,hab,hac,hbc⟩ := Finset.two_lt_card_iff.mp h
  obtain ⟨J,hJ,_,_,_,hturn⟩ := quarter_turn
  let W (a b : ℝ²) := ⟪b-p,J (a-p)⟫_ℝ
  have hskew (a b) : W a b= -W b a := by
    unfold W
    rw [plane_inner,plane_inner,hJ,hJ]
    change (b-p) 0 * (-(a-p) 1)+(b-p) 1 * (a-p) 0 =
      -((a-p) 0 * (-(b-p) 1)+(a-p) 1 * (b-p) 0)
    ring
  have hh (i j k) (hi : i ∈ T) (hj : j ∈ T) (hk : k ∈ T) (hij : i ≠ j) (hik : i ≠ k) :
      0 < W i j * W i k := by
    obtain ⟨n,h₀,_,hpos⟩ := he _ hi
    obtain ⟨t,ht⟩ := hturn (i-p) n (sub_ne_zero.mpr (hn _ hi)) h₀
    have hu := hpos _ (ha hj) (hn _ hj) hij.symm
    have hv := hpos _ (ha hk) (hn _ hk) hik.symm
    rw [ht,inner_smul_right] at hu hv
    apply pos_of_mul_pos_right (a:=t^2) _ (sq_nonneg _)
    dsimp only [W]
    linarith only [mul_pos hu hv]
  have hx := hh _ _ _ h₁ h₂ h₃ hab hac
  have hy := hh _ _ _ h₂ h₁ h₃ hab.symm hbc
  have hz := hh _ _ _ h₃ h₁ h₂ hac.symm hbc.symm
  rw [hskew b a] at hy
  rw [hskew c a,hskew c b] at hz
  have hbad : 0 < -(W a b * W a c * W b c)^2 := by
    linarith only [mul_pos hx (mul_pos hy hz)]
  exact hbad.not_ge (neg_nonpos.mpr (sq_nonneg _))

set_option maxHeartbeats 850000 in
theorem pinned_polygon (S : Finset ℝ²) (D : ℝ) (hd : 3 ≤ D)
    (hs : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 ≤ dist i j)
    (hmax : ∀ i ∈ S, ∀ j ∈ S, dist i j ≤ D)
    (hp : ∀ p ∈ S, ∃ q ∈ S, dist p q=D)
    (hu : ∀ p ∈ S, ∀ n : ℝ², n ≠ 0 →
      (∃ q ∈ S, dist p q=1 ∧ 0 < ⟪q-p,n⟫_ℝ) ∨ (∃ q ∈ S, dist p q=D ∧ ⟪q-p,n⟫_ℝ < 0)) :
    ∀ p ∈ S, (S.filter fun q => dist p q=1).card=2 ∧
      ∀ q ∈ S, dist p q=1 → ∃ n : ℝ², ⟪q-p,n⟫_ℝ = 0 ∧ n ≠ 0 ∧
        ∀ z ∈ S, z ≠ p → z ≠ q → 0 < ⟪z-p,n⟫_ℝ := by
  classical
  intro p h
  obtain ⟨x,hx,hpx⟩ := hp p h
  let T := S.filter fun q => dist p q=1
  have ht (q) (hq : q ∈ T) : q ≠ p := by
    intro he
    have hh := (Finset.mem_filter.mp hq).2
    rw [he,dist_self] at hh
    norm_num at hh
  have he (q) (hq : q ∈ T) : ∃ n : ℝ², ⟪q-p,n⟫_ℝ = 0 ∧ n ≠ 0 ∧
      ∀ z ∈ S, z ≠ p → z ≠ q → 0 < ⟪z-p,n⟫_ℝ := by
    obtain ⟨hq',hd'⟩ := Finset.mem_filter.mp hq
    obtain ⟨y,hy,hqy⟩ := hp q hq'
    exact exposed_pin_edge S D hd hs hmax p q x y h hq' hx hy hd' hpx hqy
  refine ⟨le_antisymm (exposed_degree S p T (Finset.filter_subset _ _) ht he) ?_,
    fun q hq h' => he q (Finset.mem_filter.mpr ⟨hq,h'⟩)⟩
  have hi : x-p ≠ 0 := sub_ne_zero.mpr (by intro ht; rw [ht,dist_self] at hpx; linarith)
  obtain ⟨q,hq⟩ : T.Nonempty := by
    rcases hu p h (x-p) hi with ⟨q,hq,h₁,_⟩|⟨q,hq,h₁,h₂⟩
    · exact ⟨q,Finset.mem_filter.mpr ⟨hq,h₁⟩⟩
    · have h₃ := pow_le_pow_left₀ dist_nonneg (hmax _ hq _ hx) 2
      have hh : dist q x^2 = D^2-2 * ⟪q-p,x-p⟫_ℝ + D^2 := by
        rw [dist_eq_norm,show q-x=(q-p)-(x-p) by abel,norm_sub_sq_real,
          ← dist_eq_norm,← dist_eq_norm,dist_comm q p,dist_comm x p,hpx,h₁]
      nlinarith
  obtain ⟨n,h₀,hn,hside⟩ := he q hq
  rcases hu p h n hn with ⟨z,hz,h₁,h₂⟩|⟨z,hz,h₁,h₂⟩
  · have hne : q ≠ z := by intro he; rw [← he,h₀] at h₂; linarith
    have hsub : ({q,z}:Finset ℝ²) ⊆ T := by
      intro i hm
      simp only [Finset.mem_insert,Finset.mem_singleton] at hm
      rcases hm with he|he <;> subst i
      · exact hq
      · exact Finset.mem_filter.mpr ⟨hz,h₁⟩
    have := Finset.card_le_card hsub
    rwa [Finset.card_pair hne] at this
  · have hpz : z ≠ p := by intro he; rw [he,dist_self] at h₁; linarith
    have hqz : z ≠ q := by intro he; rw [he,h₀] at h₂; linarith
    exact (h₂.not_ge (hside _ hz hpz hqz).le).elim

theorem inefficient_core (n m : ℕ) (D : ℝ)
    (hn : 5000000 ≤ n) (hm : 1000*m ≤ 751*n)
    (hd : Real.sqrt (n:ℝ)-1 ≤ D) :
    (109:ℝ)/100*(Real.sqrt (2*Real.sqrt 3/Real.pi*(m:ℝ))+3) < D := by
  have hn' : (5000000:ℝ) ≤ n := by exact_mod_cast hn
  have hm' : 1000*(m:ℝ) ≤ 751*n := by exact_mod_cast hm
  have ht : 2*Real.sqrt 3/Real.pi ≤ (1.051:ℝ)^2 := by
    apply (div_le_iff₀ Real.pi_pos).mpr
    have hu : Real.sqrt 3 < (1.733:ℝ) := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    linarith [Real.pi_gt_d2]
  have h₁ := Real.sq_sqrt (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  have h₂ : 2200 ≤ Real.sqrt n := by nlinarith [Real.sqrt_nonneg n]
  have h₃ : Real.sqrt (2*Real.sqrt 3/Real.pi*(m:ℝ)) ≤ 0.912*Real.sqrt n := by
    apply Real.sqrt_le_iff.mpr
    rw [mul_pow,h₁]
    exact ⟨by positivity,by linarith only [hm',hn',mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg m)]⟩
  linarith

theorem count_polygon (S : Finset ℝ²) (D : ℝ) (hd : 1 < D)
    (hs : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 ≤ dist i j)
    (hu : ∀ i ∈ S, ∀ j ∈ S, dist i j ≤ D)
    (hp : ∀ p ∈ S, (S.filter fun q => dist p q=1).card=2)
    (hc : 4*S.card ≤ ((S ×ˢ S).filter (fun z => dist z.1 z.2=1)).card+
      ((S ×ˢ S).filter (fun z => dist z.1 z.2=D)).card + 4) :
    (S.card:ℝ) ≤ 4*D+2 ∧
      2*S.card ≤ ((S ×ˢ S).filter (fun z => dist z.1 z.2=D)).card + 4 := by
  have he : ((S ×ˢ S).filter (fun z => dist z.1 z.2=1)).card = 2*S.card := by
    have hh : ((S ×ˢ S).filter (fun z => dist z.1 z.2=1)).card =
        ∑ p ∈ S, (S.filter fun q => dist p q=1).card := by
      rw [Finset.card_filter,Finset.sum_product]
      exact Finset.sum_congr rfl fun p _ => (Finset.card_filter _ _).symm
    rw [hh,Finset.sum_congr rfl hp,Finset.sum_const,smul_eq_mul,Nat.mul_comm]
  have hn : 2*S.card ≤ ((S ×ˢ S).filter (fun z => dist z.1 z.2=D)).card + 4 := by omega
  have ht := diameter_annulus S D hd hs hu
  have hh : 2*(S.card:ℝ) ≤
      (((S ×ˢ S).filter (fun z => dist z.1 z.2=D)).card:ℝ) + 4 := by exact_mod_cast hn
  exact ⟨by linarith,hn⟩

set_option maxHeartbeats 1300000 in
theorem sparse_profile (A : Finset ℝ²) (D δ : ℝ)
    (hne : A.Nonempty) (hD : 3 ≤ D) (hδ : 0 < δ)
    (hd : diam (A : Set ℝ²)=D)
    (hs : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → 1 ≤ dist i j)
    (hm : ∀ B : Finset ℝ², B.card=A.card →
      (∀ i ∈ B, ∀ j ∈ B, i ≠ j → 1 ≤ dist i j) → D ≤ diam (B : Set ℝ²))
    (ht : ¬∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, dist p q=1 ∧ dist q r=1 ∧ dist p r=1)
    (hn : 5000000 ≤ A.card)
    (hl : Real.sqrt (A.card:ℝ)-1 ≤ D)
    (hu : D ≤ Real.sqrt (2*Real.sqrt 3/Real.pi*(A.card:ℝ))+3)
    (hc : ((A ×ˢ A).filter fun z => dist z.1 z.2=1).card < 3*A.card) :
    ∃ B S : Finset ℝ², B.card=A.card ∧ diam (B : Set ℝ²)=D ∧
      (∀ p ∈ A, ∃ q ∈ B, dist p q<δ) ∧
      (∀ i ∈ B, ∀ j ∈ B, i ≠ j → 1 ≤ dist i j) ∧
      (¬∃ p ∈ B, ∃ q ∈ B, ∃ r ∈ B, dist p q=1 ∧ dist q r=1 ∧ dist p r=1) ∧
      ((B ×ˢ B).filter (fun z => dist z.1 z.2=1)).card < 3*B.card ∧
      S ⊆ B ∧ diam (S : Set ℝ²)=D ∧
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
          (dist (f i) (f j)=1 ↔ dist i j=1) ∧ (dist (f i) (f j)=D ↔ dist i j=D)) ∧
      (B.card:ℝ) < 4*((B \ S).card:ℝ) + 8*D + 4 ∧
      249*B.card < 1000*(B \ S).card ∧
      (109:ℝ)/100*(Real.sqrt (2*Real.sqrt 3/Real.pi*(S.card:ℝ))+3) < D ∧
      (((∀ p ∈ S, ∃ q ∈ S, dist p q=D) ∧ (S.card:ℝ) ≤ 4*D+2 ∧
        2*S.card ≤ ((S ×ˢ S).filter (fun z => dist z.1 z.2=D)).card+4 ∧
        (∀ p ∈ S, (S.filter fun q => dist p q=1).card=2 ∧
          ∀ q ∈ S, dist p q=1 → ∃ n : ℝ², ⟪q-p,n⟫_ℝ = 0 ∧ n ≠ 0 ∧
            ∀ z ∈ S, z ≠ p → z ≠ q → 0 < ⟪z-p,n⟫_ℝ)) ∨
       (∃ p ∈ S, (∀ q ∈ S, dist p q ≠ D) ∧
          ∀ u : ℝ², u ≠ 0 → ∃ q ∈ S, dist p q=1 ∧ 0 < ⟪q-p,u⟫_ℝ)) := by
  have hd' : 1 < D := by linarith
  obtain ⟨B,S,hcard,hD',hnear,hsep,htri,hunit,_,hSB,hDS,_,hconn,hlock,hstar,hcount,hother,hfree⟩ :=
    regular_core A D δ hne hd' hδ hd hs hm ht
  have hmax (i) (hi : i ∈ B) (j) (hj : j ∈ B) : dist i j ≤ D :=
    (dist_le_diam_of_mem B.finite_toSet.isBounded hi hj).trans_eq hD'
  have hu' : ((B ×ˢ B).filter (fun z => dist z.1 z.2=1)).card < 3*B.card :=
    by rw [hcard]; exact lt_of_le_of_lt hunit hc
  have hb := sparse_count B S D hd' hSB hsep hmax hu' hcount
  have hq := quarter_lower B.card (B \ S).card D (by rwa [hcard]) (by rwa [hcard]) hb
  have hsum := Finset.card_sdiff_add_card_eq_card hSB
  have hgap := inefficient_core A.card S.card D hn (by omega) hl
  refine ⟨B,S,hcard,hD',hnear,hsep,htri,hu',hSB,hDS,hconn,hlock,hstar,hcount,hother,hfree,
    hb,hq,hgap,?_⟩
  have hblock := is_blocked S D hd' hlock hstar
  by_cases hall : ∀ p ∈ S, ∃ q ∈ S, dist p q=D
  · have hs' (i) (hi : i ∈ S) (j) (hj : j ∈ S) := hsep _ (hSB hi) _ (hSB hj)
    have hmax' (i) (hi : i ∈ S) (j) (hj : j ∈ S) := hmax _ (hSB hi) _ (hSB hj)
    have hpoly := pinned_polygon S D hD hs' hmax' hall hblock
    obtain ⟨h₁,h₂⟩ := count_polygon S D hd' hs' hmax' (fun p hp => (hpoly p hp).1) hcount
    exact .inl ⟨hall,h₁,h₂,hpoly⟩
  · push Not at hall
    obtain ⟨p,hp,hn⟩ := hall
    refine .inr ⟨p,hp,hn,?_⟩
    intro w hw
    exact (hblock p hp w hw).resolve_right (by rintro ⟨q,hq,h,_⟩; exact hn q hq h)

-- Every point of the rigid set is a diameter endpoint. Its contact
-- graph is connected and 2-regular. Each edge is a strict hull side.
def H1 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop, ∀ (B S : Finset ℝ²) (D : ℝ),
    B.card=n → diam (B : Set ℝ²)=D → 3 ≤ D →
    Real.sqrt (n:ℝ)-1 ≤ D → D ≤ Real.sqrt (2*Real.sqrt 3/Real.pi*(n:ℝ))+3 →
    (∀ i ∈ B, ∀ j ∈ B, i ≠ j → 1 ≤ dist i j) →
    (¬∃ p ∈ B, ∃ q ∈ B, ∃ r ∈ B, dist p q=1 ∧ dist q r=1 ∧ dist p r=1) →
    ((B ×ˢ B).filter (fun z => dist z.1 z.2=1)).card < 3*B.card →
    S ⊆ B → diam (S : Set ℝ²)=D →
    (∀ p ∈ S, ∀ q ∈ S,
      Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ dist x y=1) p q) →
    (∀ v : ℝ² → ℝ²,
      (∀ p ∈ S, ∀ q ∈ S, dist p q=1 → 0 ≤ ⟪p-q,v p-v q⟫_ℝ) →
      (∀ p ∈ S, ∀ q ∈ S, dist p q=D → ⟪p-q,v p-v q⟫_ℝ ≤ 0) →
      ∃ (t : ℝ) (u : ℝ²), ∀ p ∈ S, v p=u+t • (WithLp.toLp 2 ![-p 1,p 0] : ℝ²)) →
    (∀ p : ℝ², ∃ x ∈ S, ∃ y ∈ S, dist x y=D ∧ x ≠ p ∧ y ≠ p) →
    (4*S.card ≤ ((S ×ˢ S).filter (fun z => dist z.1 z.2=1)).card+
      ((S ×ˢ S).filter (fun z => dist z.1 z.2=D)).card + 4) →
    (∀ p ∈ B, p ∉ S → ∀ q ∈ B, p ≠ q → 1 < dist p q ∧ dist p q < D) →
    (B.card:ℝ) < 4*((B \ S).card:ℝ)+8*D+4 →
    249*B.card < 1000*(B \ S).card →
    (109:ℝ)/100*(Real.sqrt (2*Real.sqrt 3/Real.pi*(S.card:ℝ))+3) < D →
    (∀ p ∈ S, ∃ q ∈ S, dist p q=D) → (S.card:ℝ) ≤ 4*D+2 →
    2*S.card ≤ ((S ×ˢ S).filter (fun z => dist z.1 z.2=D)).card+4 →
    (∀ p ∈ S, (S.filter fun q => dist p q=1).card=2 ∧
      ∀ q ∈ S, dist p q=1 → ∃ n : ℝ², ⟪q-p,n⟫_ℝ = 0 ∧ n ≠ 0 ∧
        ∀ z ∈ S, z ≠ p → z ≠ q → 0 < ⟪z-p,n⟫_ℝ) →
    ∃ T : Finset ℝ², T.card=n ∧ (∀ p ∈ T, ∀ q ∈ T, p ≠ q → 1 ≤ dist p q) ∧
      diam (T : Set ℝ²) < D

-- Some point of the rigid set is strictly surrounded by unit
-- neighbours and is not an endpoint of any diameter.
def H2 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop, ∀ (B S : Finset ℝ²) (D : ℝ),
    B.card=n → diam (B : Set ℝ²)=D → 3 ≤ D →
    Real.sqrt (n:ℝ)-1 ≤ D → D ≤ Real.sqrt (2*Real.sqrt 3/Real.pi*(n:ℝ))+3 →
    (∀ i ∈ B, ∀ j ∈ B, i ≠ j → 1 ≤ dist i j) →
    (¬∃ p ∈ B, ∃ q ∈ B, ∃ r ∈ B, dist p q=1 ∧ dist q r=1 ∧ dist p r=1) →
    ((B ×ˢ B).filter (fun z => dist z.1 z.2=1)).card < 3*B.card →
    S ⊆ B → diam (S : Set ℝ²)=D →
    (∀ p ∈ S, ∀ q ∈ S,
      Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ dist x y=1) p q) →
    (∀ v : ℝ² → ℝ²,
      (∀ p ∈ S, ∀ q ∈ S, dist p q=1 → 0 ≤ ⟪p-q,v p-v q⟫_ℝ) →
      (∀ p ∈ S, ∀ q ∈ S, dist p q=D → ⟪p-q,v p-v q⟫_ℝ ≤ 0) →
      ∃ (t : ℝ) (u : ℝ²), ∀ p ∈ S, v p=u+t • (WithLp.toLp 2 ![-p 1,p 0] : ℝ²)) →
    (∀ p : ℝ², ∃ x ∈ S, ∃ y ∈ S, dist x y=D ∧ x ≠ p ∧ y ≠ p) →
    (4*S.card ≤ ((S ×ˢ S).filter (fun z => dist z.1 z.2=1)).card+
      ((S ×ˢ S).filter (fun z => dist z.1 z.2=D)).card + 4) →
    (∀ p ∈ B, p ∉ S → ∀ q ∈ B, p ≠ q → 1 < dist p q ∧ dist p q < D) →
    (B.card:ℝ) < 4*((B \ S).card:ℝ)+8*D+4 →
    249*B.card < 1000*(B \ S).card →
    (109:ℝ)/100*(Real.sqrt (2*Real.sqrt 3/Real.pi*(S.card:ℝ))+3) < D →
    (∃ p ∈ S, (∀ q ∈ S, dist p q ≠ D) ∧
       ∀ u : ℝ², u ≠ 0 → ∃ q ∈ S, dist p q=1 ∧ 0 < ⟪q-p,u⟫_ℝ) →
    ∃ T : Finset ℝ², T.card=n ∧ (∀ p ∈ T, ∀ q ∈ T, p ≠ q → 1 ≤ dist p q) ∧
      diam (T : Set ℝ²) < D

theorem main : H1 → H2 → OMA.R_Erdos99_erdos_99_R3.H2 := by
  intro h₁ h₂
  filter_upwards [h₁,h₂,Filter.eventually_ge_atTop (5000000:ℕ)] with n hp hi hn
  intro A hcard hsep hunit hlo hu _ _ _ _ _ _ _ htri hcount
  by_contra hno
  let D := diam (A : Set ℝ²)
  have hD : 3 ≤ D := by
    have hh : (5000000:ℝ) ≤ n := by exact_mod_cast hn
    dsimp only [D]
    nlinarith [Real.sqrt_nonneg (n:ℝ),Real.sq_sqrt (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have hne : A.Nonempty := by obtain ⟨p,hp,_⟩ := hunit; exact ⟨p,hp⟩
  have hm (B : Finset ℝ²) (hc : B.card=A.card)
      (hs : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → 1 ≤ dist i j) :
      D ≤ diam (B : Set ℝ²) :=
    le_of_not_gt (fun h => hno ⟨B,hc.trans hcard,hs,h⟩)
  obtain ⟨B,S,hcard',hd,_,hs,ht,hc,hsub,hΔ,hcon,hjam,hstar,htot,hother,_,hl,hq,hgap,hcases⟩ :=
    sparse_profile A D 1 hne hD zero_lt_one rfl hsep hm htri
      (by rwa [hcard]) (by rwa [hcard]) (by rwa [hcard]) (by rwa [hcard])
  apply hno
  rcases hcases with ⟨hall,hsize,hfar,hpoly⟩|hint
  · exact hp B S D (hcard'.trans hcard) hd hD hlo hu hs ht hc hsub hΔ hcon hjam hstar htot
      hother hl hq hgap hall hsize hfar hpoly
  · exact hi B S D (hcard'.trans hcard) hd hD hlo hu hs ht hc hsub hΔ hcon hjam hstar htot
      hother hl hq hgap hint

end OMA.R_Erdos99_erdos_99_R3_H2_R3
