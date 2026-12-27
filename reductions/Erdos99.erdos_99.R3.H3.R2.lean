import OMAReductions.R_Erdos99_erdos_99_R3

-- Reduction Erdos99.erdos_99.R3.H3.R2 of step Erdos99.erdos_99.R3.H3
-- Credit: @vovakirdan

/-!
# A rigid stressed block with disjoint diameter pairs

Credit: @vovakirdan
Source: https://www.erdosproblems.com/99
Source: https://zenodo.org/records/22768362
Source: https://pi.math.cornell.edu/~connelly/rigidity.chapter.16.pdf
Credit: @Stratkoss for earlier reductions, the two cap lemmas and the disk volume computation.
Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos99.erdos_99.R3.lean

Related prior work found after the independent derivation of this file:
@rautej1 proved positivity for a matching of diameters via a cumulative
force polygon and used angular multipliers in the matching case, following
a reduction by @ddanila. The argument here allows shared endpoints by
ordering the oriented chords, with one terminal slot per incidence.
Source: https://github.com/lefttosolve2/open-math-agents/pull/276160
Source: https://github.com/lefttosolve2/open-math-agents/pull/276512
Source: https://github.com/lefttosolve2/open-math-agents/pull/266215

The main unconditional theorem is necessary_profile. For a putative
large triangle-free minimizer, it gives a common equilibrium, two
stressed diameters on four different vertices and a block that moves
rigidly under all bar flexes. The stressed vertices move rigidly even
under the one-sided velocity inequalities. Local edge counts apply to
every subset of the block meeting the stressed set and leaving two pins.

Main steps in the proof
* planar_stress compares the contact energy with the diameter energy
  using consecutive terminal dipoles and a convex reciprocal polygon.
* curvature_stress uses a quadratic motion and strict separation.
  Finite supports and positivity yield a single equilibrium valid for
  all velocities. Minimality of its support forces one angular velocity.
* not_a_star uses the distance to the centre, then sliding a straight
  unit chain with a transverse perturbation. An area comparison with
  the intersection of three disks excludes a diameter triangle.
* A rank argument removes one equation from equilibrium. One velocity
  witnesses all vertices outside the maximal bar-rigid block at once.

Full bar rigidity and an exterior which can move are left as separate
cases. The triangle conjecture itself is still open.
-/

namespace OMA.R_Erdos99_erdos_99_R3_H3_R2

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

-- A second-order strict inequality along an edge is enough, even when
-- its first derivative vanishes. The sign handles both kinds of constraint.
theorem edge_variation {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (x u v : V) (s : ℝ)
    (hu : 0 ≤ s * ⟪x,u⟫_ℝ)
    (hv : 0 < s * (2*⟪x,v⟫_ℝ + ‖u‖^2)) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < s * (‖x + t • (u + t • v)‖^2 - ‖x‖^2) := by
  let c (t : ℝ) := s * (2*⟪x,v⟫_ℝ + ‖u + t • v‖^2)
  have hc : Continuous c := by unfold c; fun_prop
  have hp : 0 < c 0 := by simpa [c] using hv
  have hg : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < c t :=
    (hc.continuousAt.eventually (lt_mem_nhds hp)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hg,self_mem_nhdsWithin] with t ht ht'
  have ht0 : 0 < t := ht'
  have h₁ := mul_nonneg (show 0 ≤ 2*t by positivity) hu
  have h₂ := mul_pos (sq_pos_of_pos ht0) ht
  change 0 < t^2 * (s * (2*⟪x,v⟫_ℝ + ‖u+t • v‖^2)) at h₂
  rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    inner_smul_right, inner_add_right, inner_smul_right]
  linarith only [h₁,h₂]

-- A single time works because the set of pairs is finite.
-- The compactness and image argument follows @Stratkoss's first-order
-- no_contracting_velocity and exists_dist_eq_diam in the parent reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos99.erdos_99.R3.lean
theorem bending_competitor {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (A : Finset V) (hA : A.Nonempty)
    (hs : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (v w : V → V)
    (hu : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 →
      0 ≤ ⟪p-q,v p-v q⟫_ℝ ∧ 0 < 2*⟪p-q,w p-w q⟫_ℝ + ‖v p-v q‖^2)
    (hd : ∀ p ∈ A, ∀ q ∈ A, dist p q = diam (A : Set V) →
      ⟪p-q,v p-v q⟫_ℝ ≤ 0 ∧ 2*⟪p-q,w p-w q⟫_ℝ + ‖v p-v q‖^2 < 0) :
    ∃ B : Finset V, B.card=A.card ∧
      (∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q) ∧
      diam (B : Set V) < diam (A : Set V) := by
  classical
  let g (t : ℝ) (p : V) := p + t • (v p + t • w p)
  have hsq (t : ℝ) (p q : V) :
      dist (g t p) (g t q) = ‖(p-q)+t • ((v p-v q)+t • (w p-w q))‖ := by
    rw [dist_eq_norm]
    unfold g
    simp only [smul_sub,smul_add]
    congr 1
    abel
  have hlim (p q : V) :
      Tendsto (fun t => dist (g t p) (g t q)) (𝓝[>] (0:ℝ)) (𝓝 (dist p q)) := by
    have hc : Continuous (fun t => dist (g t p) (g t q)) := by unfold g; fun_prop
    simpa [g] using (hc.continuousAt (x:=(0:ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  have hboth (p) (hp : p ∈ A) (q) (hq : q ∈ A) :
      ∀ᶠ t in 𝓝[>] (0:ℝ), (p ≠ q → 1 ≤ dist (g t p) (g t q)) ∧
        dist (g t p) (g t q) < diam (A : Set V) := by
    have hl : ∀ᶠ t in 𝓝[>] (0:ℝ), p ≠ q → 1 ≤ dist (g t p) (g t q) := by
      by_cases he : p=q
      · exact Eventually.of_forall fun _ h => (h he).elim
      rcases (hs p hp q hq he).eq_or_lt with h|h
      · obtain ⟨ha,hb⟩ := hu p hp q hq h.symm
        have hvar := edge_variation (p-q) (v p-v q) (w p-w q) 1
          (by simpa using ha) (by simpa using hb)
        filter_upwards [hvar] with t ht _
        rw [← hsq,← dist_eq_norm,← h] at ht
        nlinarith [dist_nonneg (x:=g t p) (y:=g t q)]
      · filter_upwards [(hlim p q).eventually (Ioi_mem_nhds h)] with t ht _
        exact le_of_lt (show 1 < dist (g t p) (g t q) from ht)
    have hr : ∀ᶠ t in 𝓝[>] (0:ℝ), dist (g t p) (g t q) < diam (A : Set V) := by
      have h := dist_le_diam_of_mem A.finite_toSet.isBounded hp hq
      rcases h.eq_or_lt with h|h
      · obtain ⟨ha,hb⟩ := hd p hp q hq h
        have hvar := edge_variation (p-q) (v p-v q) (w p-w q) (-1)
          (by linarith) (by linarith)
        filter_upwards [hvar] with t ht
        rw [← hsq,← dist_eq_norm] at ht
        rw [← h]
        nlinarith [dist_nonneg (x:=p) (y:=q)]
      · exact (hlim p q).eventually (Iio_mem_nhds h)
    exact hl.and hr
  have hh : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ p ∈ A, ∀ q ∈ A,
      (p ≠ q → 1 ≤ dist (g t p) (g t q)) ∧
        dist (g t p) (g t q) < diam (A : Set V) :=
    (Finset.eventually_all A).mpr fun p hp => (Finset.eventually_all A).mpr (hboth p hp)
  obtain ⟨t,ht⟩ := hh.exists
  let B := A.image (g t)
  have hinj : Set.InjOn (g t) A := by
    intro p hp q hq he
    by_contra hn
    have := (ht p hp q hq).1 hn
    rw [he,dist_self] at this
    norm_num at this
  refine ⟨B,Finset.card_image_iff.mpr hinj,?_,?_⟩
  · intro p hp q hq hn
    obtain ⟨p,hpA,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨q,hqA,rfl⟩ := Finset.mem_image.mp hq
    exact (ht p hpA q hqA).1 (fun h => hn (congrArg (g t) h))
  · have hb : B.Nonempty := hA.image _
    obtain ⟨z,hz,hmax⟩ := Finset.exists_max_image (B ×ˢ B)
      (fun z : V × V => dist z.1 z.2) (hb.product hb)
    have hm : diam (B : Set V) ≤ dist z.1 z.2 :=
      diam_le_of_forall_dist_le dist_nonneg
        (fun p hp q hq => hmax (p,q) (Finset.mem_product.mpr ⟨hp,hq⟩))
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hz
    obtain ⟨p,hp,he⟩ := Finset.mem_image.mp h₁
    obtain ⟨q,hq,hf⟩ := Finset.mem_image.mp h₂
    exact lt_of_le_of_lt hm (by rw [← he,← hf]; exact (ht p hp q hq).2)

-- A strict improvement is impossible only if some equilibrium stress
-- has nonpositive energy on the proposed infinitesimal motion.
theorem curvature_stress {ι V : Type} [Fintype ι] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (A : Finset V) (hA : A.Nonempty)
    (hs : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (hmin : ¬ ∃ B : Finset V, B.card=A.card ∧
      (∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q) ∧ diam (B : Set V) < diam (A : Set V))
    (p q : ι → V) (s : ι → ℝ)
    (hunit : ∀ x ∈ A, ∀ y ∈ A, dist x y = 1 → ∃ i, (p i=x ∧ q i=y ∨ p i=y ∧ q i=x) ∧ s i=1)
    (hdiam : ∀ x ∈ A, ∀ y ∈ A, dist x y = diam (A : Set V) → ∃ i, (p i=x ∧ q i=y ∨ p i=y ∧ q i=x) ∧ s i= -1)
    (v : V → V) (hv : ∀ i, 0 ≤ s i * ⟪p i-q i,v (p i)-v (q i)⟫_ℝ) :
    ∃ μ : ι → ℝ, (∀ i, 0 ≤ μ i) ∧ 0 < ∑ i, μ i ∧
      (∀ w : V → V, ∑ i, μ i * s i * ⟪p i-q i,w (p i)-w (q i)⟫_ℝ = 0) ∧
      (∑ i, μ i * s i * ‖v (p i)-v (q i)‖^2) ≤ 0 := by
  let F : (V → V) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun w i => s i * (2*⟪p i-q i,w (p i)-w (q i)⟫_ℝ)
      map_add' := by
        intro u w
        ext i
        simp only [Pi.add_apply,add_sub_add_comm,inner_add_right]
        ring
      map_smul' := by
        intro c w
        ext i
        simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, ← smul_sub,inner_smul_right]
        ring }
  let r := fun i => s i * ‖v (p i)-v (q i)‖^2
  have hn : ¬ ∃ w, ∀ i, 0 < F w i + r i := by
    rintro ⟨w,hw⟩
    have hg (i) : 0 < s i * (2*⟪p i-q i,w (p i)-w (q i)⟫_ℝ + ‖v (p i)-v (q i)‖^2) := by
      rw [mul_add]
      exact hw i
    apply hmin
    apply bending_competitor A hA hs v w
    · intro x hx y hy he
      obtain ⟨i,hxy,hi⟩ := hunit x hx y hy he
      have hh := hv i
      have ht := hg i
      rw [hi,one_mul] at hh ht
      rcases hxy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨hh,ht⟩
      · rw [← neg_sub (p i) (q i), ← neg_sub (v (p i)) (v (q i)),
          ← neg_sub (w (p i)) (w (q i)), norm_neg, inner_neg_left, inner_neg_right,
          inner_neg_left, inner_neg_right, neg_neg, neg_neg]
        exact ⟨hh,ht⟩
    · intro x hx y hy he
      obtain ⟨i,hxy,hi⟩ := hdiam x hx y hy he
      have hh := hv i
      have ht := hg i
      rw [hi,neg_one_mul] at hh ht
      rcases hxy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨by linarith,by linarith⟩
      · rw [← neg_sub (p i) (q i), ← neg_sub (v (p i)) (v (q i)),
          ← neg_sub (w (p i)) (w (q i)), norm_neg, inner_neg_left, inner_neg_right,
          inner_neg_left, inner_neg_right, neg_neg, neg_neg]
        exact ⟨by linarith,by linarith⟩
  obtain ⟨μ,hp,hpos,heq,hcost⟩ := strict_alternative F r hn
  refine ⟨μ,hp,hpos,?_,?_⟩
  · intro w
    have hh := heq w
    have hid : (∑ i, μ i * F w i) =
        2 * ∑ i, μ i * s i * ⟪p i-q i,w (p i)-w (q i)⟫_ℝ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      change μ i * (s i * (2*⟪p i-q i,w (p i)-w (q i)⟫_ℝ)) = _
      ring
    linarith
  · simpa only [r, mul_assoc] using hcost

-- A cone covered by finitely many linear kernels lies in one of them.
-- Repetition along the integer ray v+n w avoids topological assumptions.
theorem one_kernel {ι V : Type} [Fintype ι] [AddCommGroup V] [Module ℝ V]
    (P : V → Prop) (hzero : P 0)
    (hadd : ∀ v w, P v → P w → ∀ n : ℕ, P (v + (n:ℝ) • w))
    (Q : ι → V → Prop)
    (hlin : ∀ i v w (m n : ℕ), m ≠ n → Q i (v+(m:ℝ) • w) →
      Q i (v+(n:ℝ) • w) → Q i v ∧ Q i w)
    (hc : ∀ v, P v → ∃ i, Q i v) :
    ∃ i, ∀ v, P v → Q i v := by
  classical
  let S := fun v => Finset.univ.filter (fun i => Q i v)
  let A := {n : ℕ | ∃ v, P v ∧ (S v).card = n}
  obtain ⟨v,hv,hmin⟩ := (show ∃ v, P v ∧ (S v).card=sInf A from
    Nat.sInf_mem (show A.Nonempty from ⟨_,0,hzero,rfl⟩))
  obtain ⟨i,hi⟩ := hc v hv
  refine ⟨i,fun w hw => ?_⟩
  let f (n : ℕ) := S (v+(n:ℝ) • w)
  obtain ⟨m,n,hmn,he⟩ := Finite.exists_ne_map_eq_of_infinite f
  have hide (j) (hj : j ∈ f m) : Q j v ∧ Q j w :=
    hlin _ _ _ _ _ hmn (Finset.mem_filter.mp hj).2
      (Finset.mem_filter.mp (show j ∈ f n from he ▸ hj)).2
  have hsub : f m ⊆ S v := fun j hj =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hide j hj).1⟩
  have hle : (S v).card ≤ (f m).card := by
    rw [hmin]
    exact Nat.sInf_le (show (f m).card ∈ A from ⟨_,hadd v w hv hw m,rfl⟩)
  have heq := Finset.eq_of_subset_of_card_le hsub hle
  exact (hide i (heq.symm ▸ (show i ∈ S v from
    Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩))).2

-- Within the nonnegative solutions of linear equations, a weight
-- supported on the support of another is bounded by a multiple of it.
theorem stress_domination {ι : Type} [Fintype ι] {μ ν : ι → ℝ}
    (hm : ∀ i, 0 ≤ μ i) (hn : ∀ i, 0 ≤ ν i)
    (hs : ∀ i, ν i = 0 → μ i = 0) : ∃ c : ℝ, 0 ≤ c ∧ ∀ i, μ i ≤ c*ν i := by
  classical
  let c := ∑ i, μ i / ν i
  have h (i) : 0 ≤ μ i / ν i := div_nonneg (hm i) (hn i)
  refine ⟨c,Finset.sum_nonneg (fun i _ => h i),?_⟩
  intro i
  rcases (hn i).eq_or_lt with he|hp
  · rw [hs i he.symm,← he,mul_zero]
  · exact (div_le_iff₀ hp).mp (Finset.single_le_sum (f:=fun i => μ i / ν i)
      (fun j _ => h j) (Finset.mem_univ i))

theorem zero_on_support {ι : Type} [Fintype ι]
    (G : (ι → ℝ) → Prop) (hg : ∀ μ, G μ → ∀ i, 0 ≤ μ i)
    (hsub : ∀ μ ν, G μ → G ν → ∀ c : ℝ, 0 ≤ c → (∀ i, μ i ≤ c*ν i) →
      G (fun i => c*ν i-μ i)) (q : ι → ℝ)
    (hpos : ∀ μ, G μ → 0 ≤ ∑ i, μ i * q i)
    {μ ν : ι → ℝ} (hm : G μ) (hn : G ν)
    (hs : ∀ i, ν i = 0 → μ i = 0) (hz : ∑ i, ν i * q i = 0) :
    ∑ i, μ i * q i = 0 := by
  obtain ⟨c,hc,hle⟩ := stress_domination (hg _ hm) (hg _ hn) hs
  have h := hpos _ (hsub μ ν hm hn c hc hle)
  simp only [sub_mul,mul_assoc,Finset.sum_sub_distrib,← Finset.mul_sum,hz,mul_zero] at h
  exact le_antisymm (by linarith) (hpos _ hm)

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

-- A different equilibrium stress for each velocity can be replaced
-- by one common stress when all the equilibrium energies are nonnegative.
theorem common_stress {ι V : Type} [Fintype ι] [AddCommGroup V] [Module ℝ V]
    (P : V → Prop) (hzero : P 0)
    (hadd : ∀ v w, P v → P w → ∀ n : ℕ, P (v + (n:ℝ) • w))
    (G : (ι → ℝ) → Prop) (hg : ∀ μ, G μ → ∀ i, 0 ≤ μ i)
    (hsub : ∀ μ ν, G μ → G ν → ∀ c : ℝ, 0 ≤ c → (∀ i, μ i ≤ c*ν i) →
      G (fun i => c*ν i-μ i))
    (B : V → V → ι → ℝ)
    (hlin : ∀ z v w (t : ℝ) i, B z (v+t • w) i = B z v i + t * B z w i)
    (hexp : ∀ z v (t : ℝ) i, B (z+t • v) (z+t • v) i =
        B z z i + (2*t)*B z v i + t^2*B v v i)
    (hpos : ∀ μ, G μ → ∀ z, 0 ≤ ∑ i, μ i * B z z i)
    (hc : ∀ v, P v → ∃ μ, G μ ∧ 0 < ∑ i, μ i ∧ (∑ i, μ i * B v v i) ≤ 0) :
    ∃ μ, G μ ∧ 0 < ∑ i, μ i ∧ ∀ v, P v → ∀ z, ∑ i, μ i * B z v i = 0 := by
  classical
  let supp := fun μ : ι → ℝ => Finset.univ.filter (fun i => μ i ≠ 0)
  let Q := fun S v => ∃ μ, G μ ∧ 0 < ∑ i, μ i ∧ supp μ = S ∧
    (∑ i, μ i * B v v i) = 0
  have hh (S v μ) (hm : G μ) (hs : supp μ = S) (hv : Q S v) :
      ∀ z, ∑ i, μ i * B z v i = 0 := by
    obtain ⟨ν,hν,_,he,hz⟩ := hv
    have hsupp (i) (hi : ν i = 0) : μ i = 0 := by
      by_contra hn
      have ha : i ∈ supp μ := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩
      rw [hs,← he] at ha
      exact (Finset.mem_filter.mp ha).2 hi
    have hq := zero_on_support G hg hsub (B v v) (fun u hu => hpos u hu v) hm hν hsupp hz
    exact polar_zero B hexp μ (hpos μ hm) hq
  have hlines (S : Finset ι) (v w : V) (m n : ℕ) (hne : m ≠ n)
      (hm : Q S (v+(m:ℝ) • w)) (hn : Q S (v+(n:ℝ) • w)) :
      Q S v ∧ Q S w := by
    obtain ⟨μ,hμ,hp,hs,hq⟩ := hm
    have hmaster (k : ℕ) (hk : Q S (v+(k:ℝ) • w)) (z) :
        (∑ i, μ i * B z v i) + (k:ℝ) * (∑ i, μ i * B z w i) = 0 := by
      rw [Finset.mul_sum,← Finset.sum_add_distrib]
      refine Eq.trans ?_ (hh S _ μ hμ hs hk z)
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hlin]
      ring
    have he (z) : (∑ i, μ i * B z v i) = 0 ∧ (∑ i, μ i * B z w i) = 0 := by
      have h₁ := hmaster m ⟨μ,hμ,hp,hs,hq⟩ z
      have h₂ := hmaster n hn z
      have hu : (m:ℝ)-(n:ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
      have hw : (∑ i, μ i * B z w i) = 0 := by
        apply (mul_eq_zero.mp (show ((m:ℝ)-n) * (∑ i, μ i * B z w i) = 0 by
          linarith only [h₁,h₂])).resolve_left hu
      rw [hw,mul_zero,add_zero] at h₁
      exact ⟨h₁,hw⟩
    exact ⟨⟨μ,hμ,hp,hs,(he v).1⟩,⟨μ,hμ,hp,hs,(he w).2⟩⟩
  have cover (v) (hv : P v) : ∃ S, Q S v := by
    obtain ⟨μ,hm,hp,hq⟩ := hc v hv
    exact ⟨supp μ,μ,hm,hp,rfl,le_antisymm hq (hpos μ hm v)⟩
  obtain ⟨S,hS⟩ := one_kernel P hzero hadd Q hlines cover
  obtain ⟨μ,hm,hp,hs,_⟩ := hS 0 hzero
  exact ⟨μ,hm,hp,fun v hv => hh S v μ hm hs (hS v hv)⟩

theorem stress_freezing {ι V : Type} [Fintype ι] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (A : Finset V) (hA : A.Nonempty)
    (hs : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (hmin : ¬ ∃ B : Finset V, B.card=A.card ∧
      (∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q) ∧ diam (B : Set V) < diam (A : Set V))
    (p q : ι → V) (s : ι → ℝ)
    (hunit : ∀ x ∈ A, ∀ y ∈ A, dist x y = 1 → ∃ i, (p i=x ∧ q i=y ∨ p i=y ∧ q i=x) ∧ s i=1)
    (hdiam : ∀ x ∈ A, ∀ y ∈ A, dist x y = diam (A : Set V) → ∃ i, (p i=x ∧ q i=y ∨ p i=y ∧ q i=x) ∧ s i= -1)
    (hpsd : ∀ μ : ι → ℝ, (∀ i, 0 ≤ μ i) →
      (∀ w : V → V, ∑ i, μ i * s i * ⟪p i-q i,w (p i)-w (q i)⟫_ℝ = 0) →
      ∀ v : V → V, 0 ≤ ∑ i, μ i * s i * ‖v (p i)-v (q i)‖^2) :
    ∃ μ : ι → ℝ, (∀ i, 0 ≤ μ i) ∧ 0 < ∑ i, μ i ∧
      (∀ w : V → V, ∑ i, μ i * s i * ⟪p i-q i,w (p i)-w (q i)⟫_ℝ = 0) ∧
      ∀ v : V → V, (∀ i, 0 ≤ s i * ⟪p i-q i,v (p i)-v (q i)⟫_ℝ) →
        ∀ w : V → V, ∑ i, μ i * s i * ⟪w (p i)-w (q i),v (p i)-v (q i)⟫_ℝ = 0 := by
  let d (v : V → V) (i : ι) := v (p i)-v (q i)
  let P (v : V → V) := ∀ i, 0 ≤ s i * ⟪p i-q i,d v i⟫_ℝ
  let G (μ : ι → ℝ) := (∀ i, 0 ≤ μ i) ∧
    ∀ w : V → V, ∑ i, μ i * s i * ⟪p i-q i,d w i⟫_ℝ = 0
  let B (z v : V → V) (i : ι) := s i * ⟪d z i,d v i⟫_ℝ
  have hadd (v w : V → V) (t : ℝ) (i : ι) : d (v+t • w) i = d v i + t • d w i := by
    simp only [d,Pi.add_apply,Pi.smul_apply,smul_sub]
    abel
  have hz : P 0 := by simp [P,d]
  have hc (v w) (hv : P v) (hw : P w) (k : ℕ) : P (v+(k:ℝ) • w) := by
    intro i
    rw [hadd,inner_add_right,inner_smul_right,mul_add,mul_left_comm (s i)]
    exact add_nonneg (hv i) (mul_nonneg (by positivity) (hw i))
  have hg (μ ν) (hm : G μ) (hn : G ν) (c : ℝ) (_ : 0 ≤ c)
      (hle : ∀ i, μ i ≤ c*ν i) : G (fun i => c*ν i-μ i) := by
    refine ⟨fun i => sub_nonneg.mpr (hle i),fun w => ?_⟩
    have h₁ := hm.2 w
    have h₂ := hn.2 w
    simp only [mul_assoc] at h₁ h₂
    simp only [sub_mul,mul_assoc,Finset.sum_sub_distrib,← Finset.mul_sum,h₁,h₂,mul_zero,sub_zero]
  have hlin (z v w) (t : ℝ) (i) : B z (v+t • w) i = B z v i + t * B z w i := by
    dsimp only [B]
    rw [hadd,inner_add_right,inner_smul_right]
    ring
  have hexp (z v) (t : ℝ) (i) : B (z+t • v) (z+t • v) i =
        B z z i + (2*t)*B z v i + t^2*B v v i := by
    dsimp only [B]
    rw [hadd,inner_add_left,inner_add_right,inner_add_right,
      inner_smul_right,real_inner_smul_left,real_inner_smul_left,inner_smul_right,
      real_inner_comm (d v i) (d z i)]
    ring
  have hp (μ) (hm : G μ) (v) : 0 ≤ ∑ i, μ i * B v v i := by
    simpa only [B,d,real_inner_self_eq_norm_sq,mul_assoc] using hpsd μ hm.1 hm.2 v
  have hn (v) (hv : P v) : ∃ μ, G μ ∧ 0 < ∑ i, μ i ∧
      (∑ i, μ i * B v v i) ≤ 0 := by
    obtain ⟨μ,hm,hpos,heq,hcost⟩ := curvature_stress A hA hs hmin p q s hunit hdiam v hv
    exact ⟨μ,⟨hm,heq⟩,hpos,by simpa only [B,d,real_inner_self_eq_norm_sq,mul_assoc] using hcost⟩
  obtain ⟨μ,hm,hpos,hall⟩ := common_stress P hz hc G (fun _ h => h.1) hg B hlin hexp hp hn
  refine ⟨μ,hm.1,hpos,hm.2,fun v hv w => ?_⟩
  simpa only [B,d,mul_assoc] using hall v hv w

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

theorem minimal_positive {I : Type} [Fintype I] (G : (I → ℝ) → Prop)
    (u : I → ℝ) (hu : G u) (hp : 0 < ∑ i,u i) :
    ∃ μ, G μ ∧ 0 < ∑ i, μ i ∧ (∀ i, u i=0 → μ i=0) ∧
       ∀ ν, G ν → 0 < ∑ i, ν i → (∀ i, μ i=0 → ν i=0) → ∀ i, ν i=0 → μ i=0 := by
  classical
  let S := fun v : I → ℝ => Finset.univ.filter fun i => v i ≠ 0
  let B := {n : ℕ | ∃ v, G v ∧ 0 < ∑ i, v i ∧ (∀ i, u i=0 → v i=0) ∧ (S v).card=n}
  have hB : B.Nonempty := ⟨_,u,hu,hp,fun _ h => h,rfl⟩
  obtain ⟨μ,hm,hq,hs,hh⟩ := (show ∃ v, G v ∧ 0 < ∑ i, v i ∧
    (∀ i, u i=0 → v i=0) ∧ (S v).card=sInf B from Nat.sInf_mem hB)
  refine ⟨μ,hm,hq,hs,?_⟩
  intro ν hn hpos he i hi
  have hle : (S μ).card ≤ (S ν).card := by
    rw [hh]
    exact Nat.sInf_le (show (S ν).card ∈ B from ⟨ν,hn,hpos,fun j h => he j (hs j h),rfl⟩)
  have hsub : S ν ⊆ S μ := fun j hj => Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,mt (he j) (Finset.mem_filter.mp hj).2⟩
  by_contra ht
  have hmem : i ∈ S μ := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩
  rw [← Finset.eq_of_subset_of_card_le hsub hle] at hmem
  exact (Finset.mem_filter.mp hmem).2 hi

theorem minimal_freezing {I V : Type} [Fintype I] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (A : Finset V) (hA : A.Nonempty)
    (hs : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (hmin : ¬ ∃ B : Finset V, B.card=A.card ∧
      (∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q) ∧ diam (B : Set V) < diam (A : Set V))
    (p q : I → V) (s : I → ℝ)
    (hunit : ∀ x ∈ A, ∀ y ∈ A, dist x y = 1 → ∃ i, (p i=x ∧ q i=y ∨ p i=y ∧ q i=x) ∧ s i=1)
    (hdiam : ∀ x ∈ A, ∀ y ∈ A, dist x y = diam (A : Set V) → ∃ i, (p i=x ∧ q i=y ∨ p i=y ∧ q i=x) ∧ s i= -1)
    (hpsd : ∀ μ : I → ℝ, (∀ i, 0 ≤ μ i) →
      (∀ w : V → V, ∑ i, μ i * s i * ⟪p i-q i,w (p i)-w (q i)⟫_ℝ = 0) →
      ∀ v : V → V, 0 ≤ ∑ i, μ i * s i * ‖v (p i)-v (q i)‖^2) :
    ∃ μ : I → ℝ, (∀ i, 0 ≤ μ i) ∧ 0 < ∑ i, μ i ∧
      (∀ w : V → V, ∑ i, μ i * s i * ⟪p i-q i,w (p i)-w (q i)⟫_ℝ = 0) ∧
      (∀ ν : I → ℝ, (∀ i, 0 ≤ ν i) →
        (∀ w : V → V, ∑ i, ν i * s i * ⟪p i-q i,w (p i)-w (q i)⟫_ℝ = 0) →
        0 < ∑ i, ν i → (∀ i, μ i=0 → ν i=0) → ∀ i, ν i=0 → μ i=0) ∧
      ∀ v : V → V, (∀ i, 0 ≤ s i * ⟪p i-q i,v (p i)-v (q i)⟫_ℝ) →
        ∀ w : V → V, ∑ i, μ i * s i * ⟪w (p i)-w (q i),v (p i)-v (q i)⟫_ℝ = 0 := by
  classical
  let G (μ : I → ℝ) := (∀ i, 0 ≤ μ i) ∧
    ∀ w : V → V, ∑ i, μ i * s i * ⟪p i-q i,w (p i)-w (q i)⟫_ℝ = 0
  obtain ⟨u,hn,hp,he,hall⟩ := stress_freezing A hA hs hmin p q s hunit hdiam hpsd
  obtain ⟨μ,hm,hpos,hsub,hsmall⟩ := minimal_positive G u ⟨hn,he⟩ hp
  refine ⟨μ,hm.1,hpos,hm.2,fun ν hν hν' => hsmall ν ⟨hν,hν'⟩,?_⟩
  intro v hv w
  let d (z : V → V) (i : I) := z (p i)-z (q i)
  let B (z v : V → V) (i : I) := s i * ⟪d z i,d v i⟫_ℝ
  have hplus (ν) (hh : G ν) (z) : 0 ≤ ∑ i, ν i * B z z i := by
    simpa only [B,d,real_inner_self_eq_norm_sq,mul_assoc] using hpsd ν hh.1 hh.2 z
  have hg (x y) (hx : G x) (hy : G y) (c : ℝ) (_ : 0 ≤ c)
      (hle : ∀ i, x i ≤ c*y i) : G (fun i => c*y i-x i) := by
    refine ⟨fun i => sub_nonneg.mpr (hle i),fun z => ?_⟩
    have h₁ := hx.2 z
    have h₂ := hy.2 z
    simp only [mul_assoc] at h₁ h₂
    simp only [sub_mul,mul_assoc,Finset.sum_sub_distrib,← Finset.mul_sum,h₁,h₂,mul_zero,sub_zero]
  have hu : ∑ i, u i*B v v i = 0 := by
    simpa only [B,d,mul_assoc] using hall v hv v
  have hz := zero_on_support G (fun _ h => h.1) hg (B v v)
    (fun z hz => hplus z hz v) hm ⟨hn,he⟩ hsub hu
  have hexp (z t : V → V) (a : ℝ) (i) : B (z+a • t) (z+a • t) i =
        B z z i + (2*a)*B z t i + a^2*B t t i := by
    have hd : d (z+a • t) i=d z i+a • d t i := by
      simp only [d,Pi.add_apply,Pi.smul_apply,smul_sub]
      abel
    dsimp only [B]
    rw [hd,inner_add_left,inner_add_right,inner_add_right,
      inner_smul_right,real_inner_smul_left,real_inner_smul_left,inner_smul_right,
      real_inner_comm (d t i) (d z i)]
    ring
  simpa only [B,d,mul_assoc] using polar_zero B hexp μ (hplus μ hm) hz w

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

set_option maxHeartbeats 1500000 in
theorem rigid_support (A : Finset ℝ²) (hne : A.Nonempty)
    (hs : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → 1 ≤ dist i j)
    (hD : 1 < diam (A : Set ℝ²))
    (hmin : ¬ ∃ B : Finset ℝ², B.card=A.card ∧
      (∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q) ∧ diam (B : Set ℝ²) < diam (A : Set ℝ²)) :
    ∃ (E : Finset (ℝ² × ℝ²)) (g : ℝ² × ℝ² → ℝ),
      E.Nonempty ∧ E ⊆ A ×ˢ A ∧
      (∀ e ∈ E, (e.2,e.1) ∉ E) ∧
      (∀ e ∈ E, (0 < g e ∧ dist e.1 e.2=1) ∨ (g e < 0 ∧ dist e.1 e.2=diam (A : Set ℝ²))) ∧
      (∀ w : ℝ² → ℝ², ∑ e ∈ E, g e * ⟪e.1-e.2,w e.1-w e.2⟫_ℝ = 0) ∧
      (∀ w : ℝ² → ℝ², 0 ≤ ∑ e ∈ E, g e * ‖w e.1-w e.2‖^2) ∧
      (∀ v : ℝ² → ℝ²,
        (∀ p ∈ A, ∀ q ∈ A, dist p q=1 → 0 ≤ ⟪p-q,v p-v q⟫_ℝ) →
        (∀ p ∈ A, ∀ q ∈ A, dist p q=diam (A : Set ℝ²) → ⟪p-q,v p-v q⟫_ℝ ≤ 0) →
        (∀ w : ℝ² → ℝ², ∑ e ∈ E, g e * ⟪w e.1-w e.2,v e.1-v e.2⟫_ℝ = 0) ∧
        ∃ (t : ℝ) (u : ℝ²), ∀ e ∈ E,
          v e.1 = u + t • (WithLp.toLp 2 ![-e.1 1,e.1 0] : ℝ²) ∧
          v e.2 = u + t • (WithLp.toLp 2 ![-e.2 1,e.2 0] : ℝ²)) := by
  classical
  obtain ⟨X,Y,r,u,v,hr,hd,hx,hu,hv⟩ := general_coordinates A
  let D := diam (A : Set ℝ²)
  let T := (A ×ˢ A).filter fun z =>
    X z.2 < X z.1 ∧ (dist z.1 z.2=1 ∨ dist z.1 z.2=D)
  let p := fun i : T => i.val.1
  let q := fun i : T => i.val.2
  let s := fun i : T => if dist (p i) (q i)=1 then (1:ℝ) else -1
  have hm (i : T) : p i ∈ A ∧ q i ∈ A ∧ X (q i)<X (p i) ∧
      (s i=1 ∧ dist (p i) (q i)=1 ∨ s i= -1 ∧ dist (p i) (q i)=diam (A : Set ℝ²)) := by
    obtain ⟨h,h₁,h₂⟩ := Finset.mem_filter.mp i.property
    obtain ⟨hp,hq⟩ := Finset.mem_product.mp h
    refine ⟨hp,hq,h₁,?_⟩
    rcases h₂ with he|he
    · exact Or.inl ⟨if_pos he,he⟩
    · exact Or.inr ⟨if_neg (fun ht => hD.ne' (he.symm.trans ht)),he⟩
  have huniq (i j : T) (h : p i=p j) (h' : q i=q j) : i=j :=
    Subtype.ext (Prod.ext h h')
  have hor (x) (ha : x ∈ A) (y) (hb : y ∈ A) (hg : dist x y=1 ∨ dist x y=D) :
      ∃ i : T, (p i=x ∧ q i=y ∨ p i=y ∧ q i=x) ∧ dist (p i) (q i)=dist x y := by
    rcases lt_trichotomy (X x) (X y) with h|h|h
    · exact ⟨⟨(y,x),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb,ha⟩,h,
        by change dist y x=1 ∨ dist y x=D; rwa [dist_comm]⟩⟩,.inr ⟨rfl,rfl⟩,dist_comm _ _⟩
    · have he := hx x ha y hb h
      rw [he,dist_self] at hg
      unfold D at hg
      rcases hg with h|h <;> linarith
    · exact ⟨⟨(x,y),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha,hb⟩,h,hg⟩⟩,
        .inl ⟨rfl,rfl⟩,rfl⟩
  have hunit (x) (ha : x ∈ A) (y) (hb : y ∈ A) (h : dist x y=1) :
      ∃ i, (p i=x ∧ q i=y ∨ p i=y ∧ q i=x) ∧ s i=1 := by
    obtain ⟨i,he,hf⟩ := hor x ha y hb (.inl h)
    exact ⟨i,he,if_pos (hf.trans h)⟩
  have hdiam (x) (ha : x ∈ A) (y) (hb : y ∈ A) (h : dist x y=diam (A : Set ℝ²)) :
      ∃ i, (p i=x ∧ q i=y ∨ p i=y ∧ q i=x) ∧ s i= -1 := by
    obtain ⟨i,he,hf⟩ := hor x ha y hb (.inr h)
    exact ⟨i,he,if_neg (fun ht => hD.ne' ((hf.trans h).symm.trans ht))⟩
  have hpos := packing_stress_energy A hs X Y r hr hd ⟨u,hu⟩ ⟨v,hv⟩ p q s hm huniq
  obtain ⟨μ,hμ,hplus,heq,hminμ,hall⟩ := minimal_freezing A hne hs hmin p q s hunit hdiam hpos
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
  refine ⟨E,g,?_,?_,?_,?_,?_,?_,?_⟩
  · obtain ⟨i,hi⟩ : ∃ i, 0 < μ i := by
      by_contra! h
      exact hplus.not_ge (Finset.sum_nonpos (fun j _ => h j))
    refine ⟨i.val,Finset.mem_filter.mpr ⟨i.property,?_⟩⟩
    rw [he]
    exact mul_ne_zero hi.ne' (by unfold s; split <;> norm_num)
  · intro z hz
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1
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
  · intro z hz hz'
    have hsign (i) : 0 ≤ s i * ⟪p i-q i,z (p i)-z (q i)⟫_ℝ := by
      obtain ⟨hp,hq,_,h⟩ := hm i
      rcases h with ⟨h,h'⟩|⟨h,h'⟩
      · rw [h,one_mul]
        exact hz _ hp _ hq h'
      · rw [h,neg_one_mul]
        exact neg_nonneg.mpr (hz' _ hp _ hq h')
    refine ⟨?_,?_⟩
    · intro w
      rw [hsum (fun a b => ⟪w a-w b,z a-z b⟫_ℝ)]
      exact hall z hsign w
    · have hpq (i) : p i ≠ q i := fun h => (hm i).2.2.1.ne (congrArg X h.symm)
      have hsn (i) : s i ≠ 0 := by unfold s; split <;> norm_num
      obtain ⟨t,W,hW⟩ := rigid_stress p q s μ hpq hsn hμ hplus heq hminμ z hsign (hall z hsign)
      refine ⟨t,W,?_⟩
      intro e he'
      obtain ⟨het,hg⟩ := Finset.mem_filter.mp he'
      let i : T := ⟨e,het⟩
      have hh : g e=μ i*s i := he i
      have hμi : 0 < μ i := lt_of_le_of_ne (hμ i) (fun h => hg (by rw [hh,← h,zero_mul]))
      exact hW i hμi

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

open Set MeasureTheory Real
open scoped ENNReal

-- Credit: @Stratkoss. The canonical cap and its isometric transport
-- are reused below. The sector integral uses the same polar coordinates.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos99.erdos_99.R3.H3.R1.lean#L272-L554 (via LTS Wiki)
lemma canonical_cap_volume_le :
    volume {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 < 1 / 3 ∧ (1 : ℝ) / 2 ≤ w.1} ≤
      ENNReal.ofReal (Real.pi / 18 - Real.sqrt 3 / 12) := by
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let V0 : Set (ℝ × ℝ) := {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 < 1 / 3 ∧ (1 : ℝ) / 2 ≤ w.1}
  have hV0_meas : MeasurableSet V0 :=
    (isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const).measurableSet.inter
      (isClosed_le continuous_const continuous_fst).measurableSet
  let f : ℝ × ℝ → ℝ≥0∞ := V0.indicator 1
  have hf_meas : Measurable f := measurable_const.indicator hV0_meas
  let g : ℝ × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal p.1 * f (polarCoord.symm p)
  have hg_meas : Measurable g :=
    (ENNReal.measurable_ofReal.comp measurable_fst).mul (hf_meas.comp continuous_polarCoord_symm.measurable)
  have hvol_polar : volume V0 = ∫⁻ θ in Ioo (-Real.pi) Real.pi, ∫⁻ r in Ioi (0 : ℝ), g (r, θ) := by
    rw [← lintegral_indicator_one hV0_meas]
    change ∫⁻ q, f q = _
    rw [← lintegral_comp_polarCoord_symm f, polarCoord_target]
    simp_rw [smul_eq_mul]
    exact setLIntegral_prod_symm g hg_meas.aemeasurable
  let I : ℝ → ℝ≥0∞ := fun θ => ∫⁻ r in Ioi (0 : ℝ), g (r, θ)
  have hI_zero_outside : ∀ θ ∈ Ioo (-Real.pi) Real.pi, θ ∉ Ioo (-Real.pi / 6) (Real.pi / 6) → I θ = 0 := by
    intro θ hθ hnot
    dsimp only [I]
    have hzero : ∀ r ∈ Ioi (0 : ℝ), g (r, θ) = 0 := by
      intro r hr
      dsimp only [g, f]
      by_cases hmem : polarCoord.symm (r, θ) ∈ V0
      · exfalso
        obtain ⟨hr_sq, hcos_ge⟩ := hmem
        simp only [polarCoord_symm_apply] at hr_sq hcos_ge
        have hcs : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
          calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
              = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
            _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
        rw [hcs] at hr_sq
        have hr_lt : r < 1 / Real.sqrt 3 := by
          have h13 : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by rw [div_pow, one_pow, hs3_sq]
          rw [← h13] at hr_sq
          exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hr_sq
        have hcos_gt : Real.sqrt 3 / 2 < Real.cos θ := by
          have hr_pos : 0 < r := hr
          have h1 : 1 / 2 < (1 / Real.sqrt 3) * Real.cos θ := by
            have hcos_pos : 0 < Real.cos θ := by nlinarith
            nlinarith
          have hm := mul_lt_mul_of_pos_left h1 hs3_pos
          have hc : Real.sqrt 3 * ((1 / Real.sqrt 3) * Real.cos θ) = Real.cos θ := by
            field_simp [hs3_pos.ne']
          linarith
        have habs : |θ| < Real.pi / 6 := by
          by_contra hge; push Not at hge
          have hpi : |θ| ≤ Real.pi := abs_le.mpr ⟨hθ.1.le, hθ.2.le⟩
          have hc_le : Real.cos |θ| ≤ Real.cos (Real.pi / 6) :=
            Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hpi hge
          rw [Real.cos_abs, Real.cos_pi_div_six] at hc_le
          linarith
        have hbounds := abs_lt.mp habs
        exact hnot ⟨by linarith [hbounds.1], hbounds.2⟩
      · rw [Set.indicator_of_notMem hmem, mul_zero]
    rw [setLIntegral_congr_fun measurableSet_Ioi hzero, lintegral_zero]
  have h_restrict : ∫⁻ θ in Ioo (-Real.pi) Real.pi, I θ =
      ∫⁻ θ in Ioo (-Real.pi / 6) (Real.pi / 6), I θ := by
    have hsub_set : Ioo (-Real.pi / 6) (Real.pi / 6) ⊆ Ioo (-Real.pi) Real.pi := by
      intro θ hθ; exact ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
    rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
    congr 1; ext θ
    by_cases h1 : θ ∈ Ioo (-Real.pi / 6) (Real.pi / 6)
    · simp [h1, hsub_set h1]
    · by_cases h2 : θ ∈ Ioo (-Real.pi) Real.pi
      · simp [h1, h2, hI_zero_outside θ h2 h1]
      · simp [h1, h2]
  have hI_le : ∀ θ ∈ Ioo (-Real.pi / 6) (Real.pi / 6),
      I θ ≤ ENNReal.ofReal (1 / 6 - 1 / (8 * Real.cos θ ^ 2)) := by
    intro θ hθ
    have habs : |θ| < Real.pi / 6 := abs_lt.mpr ⟨by linarith [hθ.1], hθ.2⟩
    have hcos_gt : Real.sqrt 3 / 2 < Real.cos θ := by
      rw [← Real.cos_abs, ← Real.cos_pi_div_six]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg θ) (by linarith [Real.pi_pos]) habs
    have hcos_pos : 0 < Real.cos θ := by linarith
    let a : ℝ := 1 / (2 * Real.cos θ)
    let b : ℝ := 1 / Real.sqrt 3
    have ha_pos : 0 < a := by positivity
    have hab_le : a ≤ b := by
      dsimp only [a, b]
      rw [one_div_le_one_div (by positivity) hs3_pos]
      linarith
    have hmono : ∀ r ∈ Ioi (0 : ℝ),
        g (r, θ) ≤ (Icc a b).indicator (fun r => ENNReal.ofReal r) r := by
      intro r hr
      dsimp only [g, f]
      by_cases hm : polarCoord.symm (r, θ) ∈ V0
      · have ⟨hr_sq, hcos_ge⟩ := hm
        simp only [polarCoord_symm_apply] at hr_sq hcos_ge
        have hcs : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
          calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
              = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
            _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
        rw [hcs] at hr_sq
        have hrb : r ≤ b := by
          have h13 : b ^ 2 = 1 / 3 := by dsimp only [b]; rw [div_pow, one_pow, hs3_sq]
          rw [← h13] at hr_sq
          exact (lt_of_pow_lt_pow_left₀ 2 (by positivity) hr_sq).le
        have hra : a ≤ r := by
          dsimp only [a]
          rw [div_le_iff₀ (by positivity)]
          linarith
        have hrab : r ∈ Icc a b := ⟨hra, hrb⟩
        rw [Set.indicator_of_mem hm, Pi.one_apply, mul_one, Set.indicator_of_mem hrab]
      · rw [Set.indicator_of_notMem hm, mul_zero]
        exact bot_le
    have hsub_ab : Icc a b ⊆ Ioi (0 : ℝ) := fun r hr => lt_of_lt_of_le ha_pos hr.1
    calc I θ
        ≤ ∫⁻ r in Ioi (0 : ℝ), (Icc a b).indicator (fun r => ENNReal.ofReal r) r :=
          setLIntegral_mono' measurableSet_Ioi hmono
      _ = ∫⁻ r in Icc a b, ENNReal.ofReal r := by
          rw [setLIntegral_indicator measurableSet_Icc, Set.inter_eq_left.mpr hsub_ab]
      _ = ∫⁻ r in Ioc a b, ENNReal.ofReal r := by
          rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
      _ = ENNReal.ofReal (∫ r in Ioc a b, r) := by
          rw [← ofReal_integral_eq_lintegral_ofReal]
          · exact (continuous_id.intervalIntegrable a b).1
          · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
            exact (lt_trans ha_pos hr.1).le
      _ = ENNReal.ofReal (1 / 6 - 1 / (8 * Real.cos θ ^ 2)) := by
          rw [← intervalIntegral.integral_of_le hab_le, integral_id]
          congr 1
          have hb2 : b ^ 2 = 1 / 3 := by dsimp only [b]; rw [div_pow, one_pow, hs3_sq]
          have ha2 : a ^ 2 = 1 / (4 * Real.cos θ ^ 2) := by dsimp only [a]; ring
          rw [hb2, ha2]; ring
  let hfun : ℝ → ℝ := fun θ => 1 / 6 - 1 / (8 * Real.cos θ ^ 2)
  let F : ℝ → ℝ := fun θ => θ / 6 - Real.tan θ / 8
  have hcos_nz : ∀ θ ∈ uIcc (-Real.pi / 6) (Real.pi / 6), Real.cos θ ≠ 0 := by
    intro θ hθ
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
    have habs : |θ| ≤ Real.pi / 6 := abs_le.mpr ⟨by linarith [hθ.1], hθ.2⟩
    have hc_ge : Real.cos (Real.pi / 6) ≤ Real.cos |θ| :=
      Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ) (by linarith [Real.pi_pos]) habs
    rw [Real.cos_abs, Real.cos_pi_div_six] at hc_ge
    linarith
  have hderiv : ∀ θ ∈ uIcc (-Real.pi / 6) (Real.pi / 6), HasDerivAt F (hfun θ) θ := by
    intro θ hθ
    have hd1 : HasDerivAt (fun x : ℝ => x / 6) (1 / 6) θ := by
      simpa using (hasDerivAt_id θ).div_const (6 : ℝ)
    have hd2 : HasDerivAt (fun x : ℝ => Real.tan x / 8) ((1 / Real.cos θ ^ 2) / 8) θ :=
      (Real.hasDerivAt_tan (hcos_nz θ hθ)).div_const (8 : ℝ)
    have h_eq : hfun θ = 1 / 6 - (1 / Real.cos θ ^ 2) / 8 := by
      dsimp only [hfun]; ring
    rw [h_eq]
    exact hd1.sub hd2
  have hint : IntervalIntegrable hfun volume (-Real.pi / 6) (Real.pi / 6) := by
    refine ContinuousOn.intervalIntegrable ?_
    dsimp only [hfun]
    exact continuousOn_const.sub (continuousOn_const.div
      (continuousOn_const.mul (Real.continuous_cos.continuousOn.pow 2))
      (fun x hx => mul_ne_zero (by norm_num) (pow_ne_zero 2 (hcos_nz x hx))))
  have hnonneg_h : ∀ θ ∈ Ioc (-Real.pi / 6) (Real.pi / 6), 0 ≤ hfun θ := by
    intro θ hθ
    have habs : |θ| ≤ Real.pi / 6 := abs_le.mpr ⟨by linarith [hθ.1.le], hθ.2⟩
    have hc_ge : Real.cos (Real.pi / 6) ≤ Real.cos |θ| :=
      Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ) (by linarith [Real.pi_pos]) habs
    rw [Real.cos_abs, Real.cos_pi_div_six] at hc_ge
    have hc2 : 3 / 4 ≤ Real.cos θ ^ 2 := by
      have hsq := sq_le_sq' (by linarith) hc_ge
      have : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by nlinarith [hs3_sq]
      linarith
    dsimp only [hfun]
    have hdiv : 1 / (8 * Real.cos θ ^ 2) ≤ 1 / (8 * (3 / 4 : ℝ)) :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have htan6 : Real.tan (Real.pi / 6) = 1 / Real.sqrt 3 := by
    rw [Real.tan_eq_sin_div_cos, Real.sin_pi_div_six, Real.cos_pi_div_six]
    field_simp [hs3_pos.ne']
  have htan_neg6 : Real.tan (-Real.pi / 6) = -(1 / Real.sqrt 3) := by
    rw [show (-Real.pi / 6 : ℝ) = -(Real.pi / 6) by ring, Real.tan_neg, htan6]
  calc volume V0
      = ∫⁻ θ in Ioo (-Real.pi) Real.pi, I θ := hvol_polar
    _ = ∫⁻ θ in Ioo (-Real.pi / 6) (Real.pi / 6), I θ := h_restrict
    _ ≤ ∫⁻ θ in Ioo (-Real.pi / 6) (Real.pi / 6), ENNReal.ofReal (hfun θ) :=
        setLIntegral_mono' measurableSet_Ioo hI_le
    _ = ∫⁻ θ in Ioc (-Real.pi / 6) (Real.pi / 6), ENNReal.ofReal (hfun θ) := by
        rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    _ = ENNReal.ofReal (∫ θ in Ioc (-Real.pi / 6) (Real.pi / 6), hfun θ) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hint.1]
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
        exact hnonneg_h θ hθ
    _ = ENNReal.ofReal (Real.pi / 18 - Real.sqrt 3 / 12) := by
        rw [← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
          intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
        congr 1
        dsimp only [F]
        rw [htan6, htan_neg6]
        field_simp [hs3_pos.ne']
        nlinarith [hs3_sq]

lemma single_neighbor_cap_volume_le {p q : ℝ²} (hd : 1 ≤ dist p q) :
    volume (Metric.ball p (1 / Real.sqrt 3) ∩ {x : ℝ² | dist x q ≤ dist x p}) ≤
      ENNReal.ofReal (Real.pi / 18 - Real.sqrt 3 / 12) := by
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let d : ℝ := dist p q
  have hd_pos : 0 < d := lt_of_lt_of_le zero_lt_one hd
  let u : ℝ² := d⁻¹ • (q - p)
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le), ← dist_eq_norm, dist_comm,
      inv_mul_cancel₀ hd_pos.ne']
  have hu_sq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hu_norm
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  let rotInvLin : ℝ² →ₗ[ℝ] ℝ² :=
    { toFun := fun z => WithLp.toLp 2 ![u 0 * z 0 + u 1 * z 1, -u 1 * z 0 + u 0 * z 1]
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x => by ext i; fin_cases i <;> simp <;> ring }
  let rotLin : ℝ² →ₗ[ℝ] ℝ² :=
    { toFun := fun y => WithLp.toLp 2 ![u 0 * y 0 - u 1 * y 1, u 1 * y 0 + u 0 * y 1]
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x => by ext i; fin_cases i <;> simp <;> ring }
  let rotInv : ℝ² ≃ₗᵢ[ℝ] ℝ² :=
    { rotInvLin with
      invFun := rotLin
      left_inv := fun z => by
        ext i; fin_cases i <;> simp [rotInvLin, rotLin]
        · linear_combination z 0 * hu_sq
        · linear_combination z 1 * hu_sq
      right_inv := fun y => by
        ext i; fin_cases i <;> simp [rotInvLin, rotLin]
        · linear_combination y 0 * hu_sq
        · linear_combination y 1 * hu_sq
      norm_map' := fun z => by
        change ‖rotInvLin z‖ = ‖z‖
        have hsq : ‖rotInvLin z‖ ^ 2 = ‖z‖ ^ 2 := by
          rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
            Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
            Fin.sum_univ_two, Fin.sum_univ_two]
          simp only [rotInvLin, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
            Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
          linear_combination (z 0 ^ 2 + z 1 ^ 2) * hu_sq
        nlinarith [norm_nonneg (rotInvLin z), norm_nonneg z] }
  let fromEuc : ℝ² → ℝ × ℝ :=
    MeasurableEquiv.finTwoArrow ∘ WithLp.ofLp ∘ rotInv ∘ (fun x : ℝ² => x - p)
  have hmp : MeasurePreserving fromEuc volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp
      ((PiLp.volume_preserving_ofLp (Fin 2)).comp
        (rotInv.measurePreserving.comp (measurePreserving_sub_right volume p)))
  let V0 : Set (ℝ × ℝ) := {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 < 1 / 3 ∧ (1 : ℝ) / 2 ≤ w.1}
  have hV0_meas : MeasurableSet V0 :=
    (isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const).measurableSet.inter
      (isClosed_le continuous_const continuous_fst).measurableSet
  have hsub : Metric.ball p (1 / Real.sqrt 3) ∩ {x : ℝ² | dist x q ≤ dist x p} ⊆ fromEuc ⁻¹' V0 := by
    intro x ⟨hxb, hxd⟩
    change fromEuc x ∈ V0
    have hnorm_lt : ‖x - p‖ < 1 / Real.sqrt 3 := by simpa [Metric.mem_ball, dist_eq_norm] using hxb
    have hrot_norm : ‖rotInv (x - p)‖ = ‖x - p‖ := rotInv.norm_map (x - p)
    have hw_sq : (fromEuc x).1 ^ 2 + (fromEuc x).2 ^ 2 < 1 / 3 := by
      have h1 : (fromEuc x).1 ^ 2 + (fromEuc x).2 ^ 2 = ‖rotInv (x - p)‖ ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
        simp [fromEuc, Real.norm_eq_abs, sq_abs]
      have h13 : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by rw [div_pow, one_pow, hs3_sq]
      rw [h1, hrot_norm]
      nlinarith [norm_nonneg (x - p)]
    have hw1_ge : (1 : ℝ) / 2 ≤ (fromEuc x).1 := by
      have hdsq : dist x q ^ 2 ≤ dist x p ^ 2 :=
        sq_le_sq' (by linarith [dist_nonneg (x := x) (y := q), dist_nonneg (x := x) (y := p)]) hxd
      have hsplit : x - q = (x - p) - (q - p) := by abel
      rw [dist_eq_norm, dist_eq_norm, hsplit, norm_sub_sq_real] at hdsq
      have hqp_sq : ‖q - p‖ ^ 2 = d ^ 2 := by rw [← dist_eq_norm, dist_comm]
      have hinner_ge : d ^ 2 ≤ 2 * ⟪x - p, q - p⟫_ℝ := by linarith
      have hqp_eq : q - p = d • u := by
        dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hd_pos.ne', one_smul]
      rw [hqp_eq, inner_smul_right] at hinner_ge
      have hdot_ge : d / 2 ≤ ⟪x - p, u⟫_ℝ := by nlinarith
      have hhalf : (1 : ℝ) / 2 ≤ ⟪x - p, u⟫_ℝ := by linarith
      have h_w1 : (fromEuc x).1 = ⟪x - p, u⟫_ℝ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [fromEuc, rotInv, rotInvLin, dotProduct, Fin.sum_univ_two, mul_comm]
      linarith
    exact ⟨hw_sq, hw1_ge⟩
  calc volume (Metric.ball p (1 / Real.sqrt 3) ∩ {x : ℝ² | dist x q ≤ dist x p})
      ≤ volume (fromEuc ⁻¹' V0) := measure_mono hsub
    _ = volume V0 := hmp.measure_preimage hV0_meas.nullMeasurableSet
    _ ≤ ENNReal.ofReal (Real.pi / 18 - Real.sqrt 3 / 12) := canonical_cap_volume_le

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

theorem narrow_sector (θ : ℝ) (hθ : θ ∈ Ioo (-Real.pi) Real.pi)
    (h : Real.sqrt 3 * |Real.sin θ| < Real.cos θ) :
    θ ∈ Ioo (-Real.pi/6) (Real.pi/6) := by
  have hp : 0 ≤ Real.sqrt 3 * |Real.sin θ| := by positivity
  have hs := pow_lt_pow_left₀ h hp (by decide : (2:ℕ) ≠ 0)
  rw [mul_pow,sq_abs,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)] at hs
  have ht : Real.sqrt 3/2 < Real.cos θ := by
    have hh := Real.sin_sq_add_cos_sq θ
    nlinarith [Real.sqrt_nonneg 3,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have he : |θ| < Real.pi/6 := by
    by_contra! h
    have hm : |θ| ≤ Real.pi := abs_le.mpr ⟨hθ.1.le,hθ.2.le⟩
    have := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hm h
    rw [Real.cos_abs,Real.cos_pi_div_six] at this
    exact ht.not_ge this
  exact ⟨by linarith [(abs_lt.mp he).1],(abs_lt.mp he).2⟩

set_option maxHeartbeats 1300000 in
theorem sector_volume :
    volume {w : ℝ × ℝ | w.1^2+w.2^2 < 1/3 ∧ Real.sqrt 3 * |w.2| < w.1} ≤
      ENNReal.ofReal (Real.pi/18) := by
  let V0 : Set (ℝ × ℝ) := {w | w.1^2+w.2^2 < 1/3 ∧ Real.sqrt 3 * |w.2| < w.1}
  have hV0_meas : MeasurableSet V0 :=
    (isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const).measurableSet.inter
      (isOpen_lt (continuous_const.mul continuous_snd.abs) continuous_fst).measurableSet
  let f : ℝ × ℝ → ℝ≥0∞ := V0.indicator 1
  have hf_meas : Measurable f := measurable_const.indicator hV0_meas
  let g : ℝ × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal p.1 * f (polarCoord.symm p)
  have hg_meas : Measurable g :=
    (ENNReal.measurable_ofReal.comp measurable_fst).mul (hf_meas.comp continuous_polarCoord_symm.measurable)
  have hvol_polar : volume V0 = ∫⁻ θ in Ioo (-Real.pi) Real.pi, ∫⁻ r in Ioi (0 : ℝ), g (r, θ) := by
    rw [← lintegral_indicator_one hV0_meas]
    change ∫⁻ q, f q = _
    rw [← lintegral_comp_polarCoord_symm f, polarCoord_target]
    simp_rw [smul_eq_mul]
    exact setLIntegral_prod_symm g hg_meas.aemeasurable
  let I : ℝ → ℝ≥0∞ := fun θ => ∫⁻ r in Ioi (0 : ℝ), g (r, θ)
  have hI_zero_outside : ∀ θ ∈ Ioo (-Real.pi) Real.pi, θ ∉ Ioo (-Real.pi / 6) (Real.pi / 6) → I θ = 0 := by
    intro θ hθ hnot
    dsimp only [I]
    have hzero : ∀ r ∈ Ioi (0 : ℝ), g (r, θ) = 0 := by
      intro r hr
      have hp : (0:ℝ) < r := hr
      dsimp only [g,f]
      by_cases hm : polarCoord.symm (r,θ) ∈ V0
      · exfalso
        have h := hm.2
        simp only [polarCoord_symm_apply,abs_mul,abs_of_pos hp] at h
        exact hnot (narrow_sector θ hθ (lt_of_mul_lt_mul_left (by linarith only [h]) hp.le))
      · rw [Set.indicator_of_notMem hm,mul_zero]
    rw [setLIntegral_congr_fun measurableSet_Ioi hzero, lintegral_zero]
  have h_restrict : ∫⁻ θ in Ioo (-Real.pi) Real.pi, I θ =
      ∫⁻ θ in Ioo (-Real.pi / 6) (Real.pi / 6), I θ := by
    have hsub_set : Ioo (-Real.pi / 6) (Real.pi / 6) ⊆ Ioo (-Real.pi) Real.pi := by
      intro θ hθ; exact ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
    rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
    congr 1; ext θ
    by_cases h1 : θ ∈ Ioo (-Real.pi / 6) (Real.pi / 6)
    · simp [h1, hsub_set h1]
    · by_cases h2 : θ ∈ Ioo (-Real.pi) Real.pi
      · simp [h1, h2, hI_zero_outside θ h2 h1]
      · simp [h1, h2]
  have hrad (θ : ℝ) : I θ ≤ ENNReal.ofReal (1/6) := by
    let b := 1/Real.sqrt 3
    have hb : 0 < b := by unfold b; positivity
    have hs : b^2=(1:ℝ)/3 := by unfold b; rw [div_pow,one_pow,Real.sq_sqrt (by norm_num)]
    have hmono : ∀ r ∈ Ioi (0 : ℝ),
        g (r,θ) ≤ (Ioc 0 b).indicator (fun r => ENNReal.ofReal r) r := by
      intro r hr
      dsimp only [g,f]
      by_cases hm : polarCoord.symm (r,θ) ∈ V0
      · have ht := hm.1
        simp only [polarCoord_symm_apply] at ht
        have he : (r*Real.cos θ)^2+(r*Real.sin θ)^2=r^2 := by
          rw [mul_pow,mul_pow,← mul_add,Real.cos_sq_add_sin_sq,mul_one]
        rw [he,← hs] at ht
        have hmem : r ∈ Ioc 0 b := ⟨hr,(lt_of_pow_lt_pow_left₀ 2 hb.le ht).le⟩
        rw [Set.indicator_of_mem hm,Pi.one_apply,mul_one,Set.indicator_of_mem hmem]
      · rw [Set.indicator_of_notMem hm,mul_zero]
        exact bot_le
    calc I θ
      _ ≤ ∫⁻ r in Ioi (0:ℝ), (Ioc 0 b).indicator (fun r => ENNReal.ofReal r) r :=
        setLIntegral_mono' measurableSet_Ioi hmono
      _ = ∫⁻ r in Ioc (0:ℝ) b, ENNReal.ofReal r := by
        rw [setLIntegral_indicator measurableSet_Ioc,
          Set.inter_eq_left.mpr (show Ioc (0:ℝ) b ⊆ Ioi 0 from fun _ h => h.1)]
      _ = ENNReal.ofReal (∫ r in Ioc (0:ℝ) b, r) := by
        rw [← ofReal_integral_eq_lintegral_ofReal]
        · exact (continuous_id.intervalIntegrable (0:ℝ) b).1
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
          exact hr.1.le
      _ = ENNReal.ofReal (1/6) := by
        rw [← intervalIntegral.integral_of_le hb.le, integral_id]
        congr 1
        rw [hs]
        ring
  calc volume V0
    _ = ∫⁻ θ in Ioo (-Real.pi) Real.pi,I θ := hvol_polar
    _ = ∫⁻ θ in Ioo (-Real.pi/6) (Real.pi/6), I θ := h_restrict
    _ ≤ ∫⁻ _θ in Ioo (-Real.pi/6) (Real.pi/6), ENNReal.ofReal (1/6) :=
      lintegral_mono hrad
    _ = ENNReal.ofReal (Real.pi/18) := by
      rw [setLIntegral_const,Real.volume_Ioo,← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      ring

theorem sector_transport :
    volume (Metric.ball (0:ℝ²) (1/Real.sqrt 3) ∩
        {p : ℝ² | Real.sqrt 3*|p 1| < p 0}) ≤ ENNReal.ofReal (Real.pi/18) := by
  let V : Set (ℝ × ℝ) := {w | w.1^2+w.2^2 < 1/3 ∧ Real.sqrt 3*|w.2| < w.1}
  have hm : MeasurableSet V :=
    (isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const).measurableSet.inter
      (isOpen_lt (continuous_const.mul continuous_snd.abs) continuous_fst).measurableSet
  let f (z : ℝ²) := (z 0,z 1)
  have he : MeasurePreserving f volume volume := (volume_preserving_finTwoArrow ℝ).comp
      (PiLp.volume_preserving_ofLp (Fin 2))
  refine le_trans (measure_mono (t:=f ⁻¹' V) ?_) ?_
  · intro z hz
    obtain ⟨hb,hk⟩ := hz
    have hh := pow_lt_pow_left₀ (Metric.mem_ball.mp hb) dist_nonneg (by decide : (2:ℕ) ≠ 0)
    rw [plane_sq,div_pow,one_pow,Real.sq_sqrt (by norm_num)] at hh
    simp only [PiLp.zero_apply,sub_zero] at hh
    exact ⟨hh,hk⟩
  · rw [he.measure_preimage hm.nullMeasurableSet]
    exact sector_volume

theorem three_disks_volume (B C : ℝ²) (hb₀ : B 0=1/2) (hc₀ : C 0=1/2)
    (hb₁ : B 1= -(Real.sqrt 3/6)) (hc₁ : C 1=Real.sqrt 3/6) :
    volume ((Metric.ball (0:ℝ²) (1/Real.sqrt 3) ∩ Metric.ball B (1/Real.sqrt 3)) ∩
      Metric.ball C (1/Real.sqrt 3)) ≤ ENNReal.ofReal ((Real.pi-Real.sqrt 3)/6) := by
  let r := 1/Real.sqrt 3
  let s := Real.sqrt 3
  let U : ℝ² := WithLp.toLp 2 ![0,s/3]
  let V : ℝ² := WithLp.toLp 2 ![0,-(s/3)]
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hU₀ : U 0=0 := rfl
  have hV₀ : V 0=0 := rfl
  have hU₁ : U 1=Real.sqrt 3/3 := rfl
  have hV₁ : V 1= -(Real.sqrt 3/3) := rfl
  have hbu : 1 ≤ dist B U := by
    have hh := plane_sq B U
    rw [hb₀,hb₁,hU₀,hU₁] at hh
    nlinarith [dist_nonneg (x:=B) (y:=U)]
  have hcv : 1 ≤ dist C V := by
    have hh := plane_sq C V
    rw [hc₀,hc₁,hV₀,hV₁] at hh
    nlinarith [dist_nonneg (x:=C) (y:=V)]
  let W := Metric.ball (0:ℝ²) r ∩ {p : ℝ² | Real.sqrt 3*|p 1| < p 0}
  let P := Metric.ball B r ∩ {p : ℝ² | dist p U ≤ dist p B}
  let Q := Metric.ball C r ∩ {p : ℝ² | dist p V ≤ dist p C}
  have hsub : (Metric.ball (0:ℝ²) r ∩ Metric.ball B r) ∩ Metric.ball C r ⊆ W ∪ (P ∪ Q) := by
    rintro z ⟨⟨hz,hb⟩,hc⟩
    by_cases h : Real.sqrt 3*|z 1| < z 0
    · exact .inl ⟨hz,h⟩
    right
    rcases le_total 0 (z 1) with ht|ht
    · rw [abs_of_nonneg ht] at h
      refine .inl ⟨hb,?_⟩
      change dist z U ≤ dist z B
      have hh := plane_sq z U
      have hf := plane_sq z B
      rw [hU₀,hU₁] at hh
      rw [hb₀,hb₁] at hf
      nlinarith [dist_nonneg (x:=z) (y:=B)]
    · rw [abs_of_nonpos ht] at h
      refine .inr ⟨hc,?_⟩
      change dist z V ≤ dist z C
      have hh := plane_sq z V
      have hf := plane_sq z C
      rw [hV₀,hV₁] at hh
      rw [hc₀,hc₁] at hf
      nlinarith [dist_nonneg (x:=z) (y:=C)]
  have hg : 0 ≤ Real.pi/18-Real.sqrt 3/12 := by
    nlinarith [Real.pi_gt_d2,Real.sqrt_nonneg 3]
  calc
    _ ≤ volume (W ∪ (P ∪ Q)) := measure_mono hsub
    _ ≤ volume W + (volume P + volume Q) :=
      (measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))
    _ ≤ ENNReal.ofReal (Real.pi/18) + (ENNReal.ofReal (Real.pi/18-Real.sqrt 3/12) +
          ENNReal.ofReal (Real.pi/18-Real.sqrt 3/12)) :=
      add_le_add sector_transport (add_le_add (single_neighbor_cap_volume_le hbu)
        (single_neighbor_cap_volume_le hcv))
    _ = _ := by
      rw [← ENNReal.ofReal_add hg hg,← ENNReal.ofReal_add (by positivity) (add_nonneg hg hg)]
      congr 1
      ring

theorem triangle_frame {a b c : ℝ²} {D : ℝ} (hD : 0 < D)
    (hab : dist a b=D) (hac : dist a c=D) (hbc : dist b c=D) :
    ∃ X Y : ℝ² → ℝ, X b=0 ∧ X c=D ∧ X a=D/2 ∧ Y b=0 ∧ Y c=0 ∧
      Y a=Real.sqrt 3*D/2 ∧ ∀ p q, dist p q^2=(X p-X q)^2+(Y p-Y q)^2 := by
  obtain ⟨X,Y,_,_,hxb,hxc,hyb,hyc,_,_,_,hd⟩ := axis_coordinates b c D hbc hD
  have hh := hd a b
  have hg := hd a c
  rw [hxb,hyb,hab] at hh
  rw [hxc,hyc,hac] at hg
  have hxa : X a=D/2 := by
    apply mul_left_cancel₀ hD.ne'
    linarith only [hh,hg]
  have hya : |Y a|=Real.sqrt 3*D/2 := by
    have hu : (Y a)^2=(Real.sqrt 3*D/2)^2 := by
      rw [hxa] at hh
      rw [div_pow,mul_pow,Real.sq_sqrt (by norm_num)]
      linarith
    have hpos : 0 < Real.sqrt 3*D/2 := by positivity
    rw [← Real.sqrt_sq_eq_abs,hu,Real.sqrt_sq hpos.le]
  rcases le_total 0 (Y a) with h|h
  · rw [abs_of_nonneg h] at hya
    exact ⟨X,Y,hxb,hxc,hxa,hyb,hyc,hya,hd⟩
  · rw [abs_of_nonpos h] at hya
    refine ⟨X,fun z => -Y z,hxb,hxc,hxa,by simp [hyb],by simp [hyc],hya,?_⟩
    intro p q
    rw [hd]; ring

set_option maxHeartbeats 1300000 in
theorem normalize_triangle {a b c : ℝ²} {D : ℝ} (hD : 0 < D)
    (hab : dist a b=D) (hac : dist a c=D) (hbc : dist b c=D)
    (B C : ℝ²) (hb₀ : B 0=1/2) (hc₀ : C 0=1/2)
    (hb₁ : B 1= -(Real.sqrt 3/6)) (hc₁ : C 1=Real.sqrt 3/6)
    (t : ℝ) (ht : 0 < t) (htd : t*(D+3)=1/Real.sqrt 3) :
    ∃ F : ℝ² → ℝ², (∀ p q, dist (F p) (F q)=t*dist p q) ∧
      dist (F a) 0 ≤ 2*t ∧ dist (F b) B ≤ 2*t ∧ dist (F c) C ≤ 2*t := by
  obtain ⟨X,Y,hxb,hxc,hxa,hyb,hyc,hya,hd⟩ := triangle_frame hD hab hac hbc
  let F (p) : ℝ² := WithLp.toLp 2
    ![t*(Real.sqrt 3*(D/2+1)-Y p),t*(X p-D/2)]
  have fx (p) : F p 0 = t*(Real.sqrt 3*(D/2+1)-Y p) := rfl
  have fy (p) : F p 1 = t*(X p-D/2) := rfl
  have hh (p q) : dist (F p) (F q)=t*dist p q := by
    have he : dist (F p) (F q)^2=(t*dist p q)^2 := by
      rw [plane_sq,fx,fx,fy,fy,mul_pow,hd]
      ring
    exact (sq_eq_sq₀ dist_nonneg (mul_nonneg ht.le dist_nonneg)).mp he
  have hs : Real.sqrt 3^2=3 := Real.sq_sqrt (by norm_num)
  have hu : t*D + 3*t=Real.sqrt 3/3 := by
    have he : (1:ℝ)/Real.sqrt 3=Real.sqrt 3/3 := by
      apply (div_eq_div_iff (by positivity) (by positivity)).mpr
      nlinarith
    linarith only [he,htd]
  have hv : t*Real.sqrt 3*D+3*t*Real.sqrt 3=1 := by
    linarith only [hs,congrArg (fun z => z*Real.sqrt 3) hu]
  have ht' (p q : ℝ²) (h : dist p q^2=3*t^2) : dist p q ≤ 2*t := by nlinarith
  refine ⟨F,hh,ht' _ _ ?_,ht' _ _ ?_,ht' _ _ ?_⟩
  · rw [plane_sq,fx,fy,hxa,hya,PiLp.zero_apply,PiLp.zero_apply]
    linear_combination t^2 * hs
  · have h₁ : F b 0-B 0= -(t*Real.sqrt 3/2) := by
      rw [fx,hyb,hb₀]; linarith only [hv]
    have h₂ : F b 1-B 1=3*t/2 := by rw [fy,hxb,hb₁]; linarith only [hu]
    rw [plane_sq,h₁,h₂]
    linear_combination t^2/4 * hs
  · have h₁ : F c 0-C 0= -(t*Real.sqrt 3/2) := by
      rw [fx,hyc,hc₀]; linarith only [hv]
    have h₂ : F c 1-C 1= -(3*t/2) := by rw [fy,hxc,hc₁]; linarith only [hu]
    rw [plane_sq,h₁,h₂]
    linear_combination t^2/4 * hs

-- The disjoint-ball argument adapts the planar volume computation
-- from @Stratkoss in the parent reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos99.erdos_99.R3.lean#L680-L729
set_option maxHeartbeats 1600000 in
theorem diameter_triangle_area (A : Finset ℝ²) (D : ℝ) (hD : 0 < D)
    (hs : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → 1 ≤ dist i j)
    (hd : ∀ i ∈ A, ∀ j ∈ A, dist i j ≤ D)
    (a b c : ℝ²) (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (hab : dist a b=D) (hac : dist a c=D) (hbc : dist b c=D) :
    Real.pi*(A.card:ℝ) ≤ 2*(Real.pi-Real.sqrt 3)*(D+3)^2 := by
  classical
  let B : ℝ² := WithLp.toLp 2 ![(1:ℝ)/2,-(Real.sqrt 3/6)]
  let C : ℝ² := WithLp.toLp 2 ![(1:ℝ)/2,Real.sqrt 3/6]
  let t := (1/Real.sqrt 3)/(D+3)
  have ht : 0 < t := by unfold t; positivity
  have he : t*(D+3)=1/Real.sqrt 3 := div_mul_cancel₀ _ (by positivity)
  obtain ⟨F,hF,hfa,hfb,hfc⟩ :=
    normalize_triangle hD hab hac hbc B C rfl rfl rfl rfl t ht he
  let K (p) := Metric.ball (F p) (t/2)
  have hdis : (A : Set ℝ²).PairwiseDisjoint K := by
    intro p hp q hq hne
    apply Metric.ball_disjoint_ball
    rw [hF]
    linarith only [mul_le_mul_of_nonneg_left (hs _ hp _ hq hne) ht.le]
  have hvol : volume (⋃ p ∈ A, K p) =
      ENNReal.ofReal ((A.card:ℝ)*(Real.pi*(t/2)^2)) := by
    rw [MeasureTheory.measure_biUnion_finset hdis (fun _ _ => measurableSet_ball)]
    simp only [K,planar_ball_volume (by positivity : 0 ≤ t/2), Finset.sum_const,
      nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hsub : (⋃ p ∈ A, K p) ⊆
      ((Metric.ball (0:ℝ²) (1/Real.sqrt 3) ∩ Metric.ball B (1/Real.sqrt 3)) ∩
        Metric.ball C (1/Real.sqrt 3)) := by
    intro z hz
    obtain ⟨p,hp,hz⟩ := Set.mem_iUnion₂.mp hz
    have hh : dist z (F p)<t/2 := Metric.mem_ball.mp hz
    have hu (q : ℝ²) (hq : q ∈ A) (u) (hm : dist (F q) u ≤ 2*t) :
        z ∈ Metric.ball u (1/Real.sqrt 3) := by
      have hv := dist_triangle z (F p) u
      have hw := dist_triangle (F p) (F q) u
      rw [hF] at hw
      apply Metric.mem_ball.mpr
      linarith only [ht,he,hh,hm,hv,hw,mul_le_mul_of_nonneg_left (hd _ hp _ hq) ht.le]
    exact ⟨⟨hu a ha _ hfa,hu b hb _ hfb⟩,hu c hc _ hfc⟩
  have hh := (measure_mono hsub).trans (three_disks_volume B C rfl rfl rfl rfl)
  rw [hvol] at hh
  have hs₃ : Real.sqrt 3^2=3 := Real.sq_sqrt (by norm_num)
  have hn : 0 ≤ (Real.pi-Real.sqrt 3)/6 := by nlinarith [Real.pi_gt_d2]
  have hm := (ENNReal.ofReal_le_ofReal_iff hn).mp hh
  have ht2 : t^2*(D+3)^2=1/3 := by
    rw [← mul_pow,he,div_pow,one_pow,hs₃]
  have hi := mul_le_mul_of_nonneg_right hm (sq_nonneg (D+3))
  have hr : (A.card:ℝ)*(Real.pi*(t/2)^2)*(D+3)^2 = Real.pi*A.card/12 := by
    linear_combination (A.card:ℝ)*Real.pi/4 * ht2
  rw [hr] at hi
  linarith only [hi]

theorem area_separation (n D : ℝ) (hn : 4000000 ≤ n) (hp : 0 < D)
    (hu : D ≤ Real.sqrt (2*Real.sqrt 3/Real.pi*n)+3) :
    2*(Real.pi-Real.sqrt 3)*(D+3)^2 < Real.pi*n := by
  have hs₃ : Real.sqrt 3^2=3 := Real.sq_sqrt (by norm_num)
  have hlo : (1.732:ℝ) < Real.sqrt 3 := by nlinarith [Real.sqrt_nonneg 3]
  have hhi : Real.sqrt 3 < (1.733:ℝ) := by nlinarith
  have hpi := Real.pi_gt_d2
  have hpi' := Real.pi_lt_d4
  have ht : 2*Real.sqrt 3/Real.pi ≤ (1.051:ℝ)^2 := by
    apply (div_le_iff₀ Real.pi_pos).mpr
    linarith
  have h₀ : 0 ≤ n := by linarith
  have h₁ := Real.sq_sqrt h₀
  have h₂ : 2000 ≤ Real.sqrt n := by nlinarith [Real.sqrt_nonneg n]
  have h₃ : Real.sqrt (2*Real.sqrt 3/Real.pi*n) ≤ 1.051*Real.sqrt n := by
    apply Real.sqrt_le_iff.mpr
    rw [mul_pow,h₁]
    exact ⟨by positivity,mul_le_mul_of_nonneg_right ht h₀⟩
  have h₄ : D+3 ≤ 1.054*Real.sqrt n := by linarith
  have h₅ := pow_le_pow_left₀ (by linarith : 0 ≤ D+3) h₄ 2
  rw [mul_pow,h₁] at h₅
  have h₆ : 2*(Real.pi-Real.sqrt 3)*(1.054:ℝ)^2 < Real.pi := by linarith
  calc
    _ ≤ 2*(Real.pi-Real.sqrt 3)*(1.054^2*n) := mul_le_mul_of_nonneg_left h₅ (by linarith)
    _ = 2*(Real.pi-Real.sqrt 3)*(1.054:ℝ)^2*n := by ring
    _ < _ := mul_lt_mul_of_pos_right h₆ (by linarith)

theorem no_diameter_triangle (A : Finset ℝ²) (hn : 4000000 ≤ A.card)
    (D : ℝ) (hD : 0 < D) (hs : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → 1 ≤ dist i j)
    (hd : ∀ i ∈ A, ∀ j ∈ A, dist i j ≤ D)
    (hu : D ≤ Real.sqrt (2*Real.sqrt 3/Real.pi*(A.card:ℝ))+3) :
    ¬ ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, dist a b=D ∧ dist a c=D ∧ dist b c=D := by
  rintro ⟨a,ha,b,hb,c,hc,hab,hac,hbc⟩
  exact (area_separation _ D (by exact_mod_cast hn) hD hu).not_ge
    (diameter_triangle_area A D hD hs hd a b c ha hb hc hab hac hbc)

theorem two_disjoint_pairs {V : Type} [MetricSpace V] (A : Finset V) (E : Finset (V × V))
    (g : V × V → ℝ) (D : ℝ)
    (hsub : E ⊆ A ×ˢ A) (hn : E.Nonempty)
    (he : ∀ e ∈ E, g e < 0 → dist e.1 e.2=D)
    (ht : ¬∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, dist a b=D ∧ dist a c=D ∧ dist b c=D)
    (h : ∀ a : V, ∃ e ∈ E, g e < 0 ∧ e.1 ≠ a ∧ e.2 ≠ a) :
    ∃ e ∈ E, ∃ f ∈ E, g e<0 ∧ g f<0 ∧
      e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2 := by
  obtain ⟨z,_⟩ := hn
  obtain ⟨e,he',hh,_,_⟩ := h z.1
  obtain ⟨f,hf,hg,h₁,h₂⟩ := h e.1
  obtain ⟨t,ht',hg',h₃,h₄⟩ := h e.2
  by_contra hno
  have meet (i) (hi : i ∈ E) (hv : g i<0) (j) (hj : j ∈ E) (hw : g j<0) :
      i.1=j.1 ∨ i.1=j.2 ∨ i.2=j.1 ∨ i.2=j.2 := by
    by_contra! hne
    exact hno ⟨i,hi,j,hj,hv,hw,hne⟩
  have ha := meet e he' hh f hf hg
  have hb := meet e he' hh t ht' hg'
  have hc := meet f hf hg t ht' hg'
  have he₁ := Finset.mem_product.mp (hsub he')
  have hf₁ := Finset.mem_product.mp (hsub hf)
  apply ht
  refine ⟨e.1,he₁.1,e.2,he₁.2,?_⟩
  have hd := he t ht' hg'
  have hu := he f hf hg
  by_cases h5 : e.2=f.1
  · refine ⟨f.2,hf₁.2,he e he' hh,?_,by rwa [h5]⟩
    grind [dist_comm]
  · have h6 : e.2=f.2 := by grind
    refine ⟨f.1,hf₁.1,he e he' hh,?_,by rwa [h6,dist_comm]⟩
    grind [dist_comm]

theorem common_diameters (A : Finset ℝ²) (hne : A.Nonempty)
    (hs : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → 1 ≤ dist i j)
    (hD : 1 < diam (A : Set ℝ²))
    (hmin : ¬ ∃ B : Finset ℝ², B.card=A.card ∧
      (∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q) ∧ diam (B : Set ℝ²) < diam (A : Set ℝ²))
    (hn : 4000000 ≤ A.card)
    (hu : diam (A : Set ℝ²) ≤ Real.sqrt (2*Real.sqrt 3/Real.pi*(A.card:ℝ))+3)
    (htri : ¬ ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, dist p q=1 ∧ dist q r=1 ∧ dist p r=1) :
    ∃ (E : Finset (ℝ² × ℝ²)) (g : ℝ² × ℝ² → ℝ) (S : Finset ℝ²),
      S ⊆ A ∧ (∀ p, p ∈ S ↔ ∃ e ∈ E, e.1=p ∨ e.2=p) ∧
      E ⊆ A ×ˢ A ∧ (∀ e ∈ E, (e.2,e.1) ∉ E) ∧
      (∀ e ∈ E, (0 < g e ∧ dist e.1 e.2=1) ∨ (g e < 0 ∧ dist e.1 e.2=diam (A : Set ℝ²))) ∧
      (∀ w : ℝ² → ℝ², ∑ e ∈ E, g e * ⟪e.1-e.2,w e.1-w e.2⟫_ℝ = 0) ∧
      (∀ w : ℝ² → ℝ², 0 ≤ ∑ e ∈ E, g e * ‖w e.1-w e.2‖^2) ∧
      (∀ v : ℝ² → ℝ²,
        (∀ p ∈ A, ∀ q ∈ A, dist p q=1 → 0 ≤ ⟪p-q,v p-v q⟫_ℝ) →
        (∀ p ∈ A, ∀ q ∈ A, dist p q=diam (A : Set ℝ²) → ⟪p-q,v p-v q⟫_ℝ ≤ 0) →
        ∃ (t : ℝ) (u : ℝ²), ∀ p ∈ S, v p = u + t • (WithLp.toLp 2 ![-p 1,p 0] : ℝ²)) ∧
      (∃ e ∈ E, ∃ f ∈ E, g e<0 ∧ g f<0 ∧
        e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2) := by
  classical
  obtain ⟨E,g,hE,hsub,hrev,hg,he,hp,hlock⟩ := rigid_support A hne hs hD hmin
  let S := E.image Prod.fst ∪ E.image Prod.snd
  have hv (p) : p ∈ S ↔ ∃ e ∈ E, e.1=p ∨ e.2=p := by
    simp only [S,Finset.mem_union,Finset.mem_image]
    constructor
    · rintro (⟨z,hz,h⟩|⟨z,hz,h⟩)
      · exact ⟨z,hz,.inl h⟩
      · exact ⟨z,hz,.inr h⟩
    · rintro ⟨z,hz,h|h⟩
      · exact .inl ⟨z,hz,h⟩
      · exact .inr ⟨z,hz,h⟩
  have ha : S ⊆ A := by
    intro p hp
    obtain ⟨e,hm,h|h⟩ := (hv _).mp hp
    · exact h ▸ (Finset.mem_product.mp (hsub hm)).1
    · exact h ▸ (Finset.mem_product.mp (hsub hm)).2
  have ht := no_diameter_triangle A hn _ (lt_trans zero_lt_one hD) hs
    (fun p hp q hq => dist_le_diam_of_mem A.finite_toSet.isBounded hp hq) hu
  have hns := not_a_star A S hs htri hD ha E g hE hv hrev hg he hp (by
    intro v h₁ h₂
    obtain ⟨t,u,h⟩ := (hlock v h₁ h₂).2
    exact rotation_locks E S hv v t u h)
  have hlong (e) (hm : e ∈ E) (hn : g e < 0) : dist e.1 e.2=diam (A : Set ℝ²) :=
    ((hg e hm).resolve_left (fun h => h.1.not_ge hn.le)).2
  refine ⟨E,g,S,ha,hv,hsub,hrev,hg,he,hp,?_,two_disjoint_pairs A E g _ hsub hE hlong ht hns⟩
  intro v h₁ h₂
  obtain ⟨t,u,h⟩ := (hlock v h₁ h₂).2
  refine ⟨t,u,?_⟩
  intro p hp
  obtain ⟨e,hm,rfl|rfl⟩ := (hv _).mp hp
  · exact (h _ hm).1
  · exact (h _ hm).2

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
        e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2) :
    4*S.card ≤ ((A ×ˢ A).filter fun z =>
      (dist z.1 z.2=1 ∨ dist z.1 z.2=D) ∧ (z.1 ∈ S ∨ z.2 ∈ S)).card+4 := by
  classical
  obtain ⟨e,he',f,hf,hg,_,h₁,_,h₃,_⟩ := hpair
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
theorem maximal_cluster (A S : Finset ℝ²) (D : ℝ)
    (hs : S ⊆ A)
    (hlock : ∀ v : ℝ² → ℝ²,
      (∀ p ∈ A, ∀ q ∈ A, dist p q=1 → 0 ≤ ⟪p-q,v p-v q⟫_ℝ) →
      (∀ p ∈ A, ∀ q ∈ A, dist p q=D → ⟪p-q,v p-v q⟫_ℝ ≤ 0) →
      ∃ (t : ℝ) (u : ℝ²), ∀ p ∈ S, v p=u+t • (WithLp.toLp 2 ![-p 1,p 0] : ℝ²)) :
    ∃ B : Finset ℝ², S ⊆ B ∧ B ⊆ A ∧
      (∀ v : ℝ² → ℝ²,
        (∀ p ∈ A, ∀ q ∈ A, dist p q=1 ∨ dist p q=D → ⟪p-q,v p-v q⟫_ℝ = 0) →
        ∃ (t : ℝ) (u : ℝ²), ∀ p ∈ B, v p=u+t • (WithLp.toLp 2 ![-p 1,p 0] : ℝ²)) ∧
      ∃ v : ℝ² → ℝ²,
        (∀ p ∈ A, ∀ q ∈ A, dist p q=1 ∨ dist p q=D → ⟪p-q,v p-v q⟫_ℝ = 0) ∧
        ∀ p ∈ A, v p=0 ↔ p ∈ B := by
  classical
  let bar (v : ℝ² → ℝ²) := ∀ p ∈ A, ∀ q ∈ A,
    dist p q=1 ∨ dist p q=D → ⟪p-q,v p-v q⟫_ℝ = 0
  let P (v : ℝ² → ℝ²) := bar v ∧ ∀ p ∈ S, v p=0
  let B := A.filter (fun p => ∀ v, P v → v p=0)
  have hB (p) (hp : p ∈ A) : p ∈ B ↔ ∀ v, P v → v p=0 :=
    (Finset.mem_filter.trans (and_iff_right hp))
  have hsB : S ⊆ B := fun p hp => (hB p (hs hp)).mpr (fun v hv => hv.2 p hp)
  have hBA : B ⊆ A := Finset.filter_subset _ _
  refine ⟨B,hsB,hBA,?_,?_⟩
  · intro v hv
    obtain ⟨t,u,hu⟩ := hlock v (fun p hp q hq h => (hv _ hp _ hq (.inl h)).ge)
      (fun p hp q hq h => (hv _ hp _ hq (.inr h)).le)
    obtain ⟨J,hJ,hsub,_,horth,_⟩ := quarter_turn
    let w (p) := v p-(u+t • J p)
    have hw : P w := by
      constructor
      · intro p hp q hq h
        have he : w p-w q=v p-v q-t • J (p-q) := by
          unfold w
          rw [← hsub,smul_sub]
          abel
        rw [he,inner_sub_right,inner_smul_right,horth,hv p hp q hq h,mul_zero,sub_zero]
      · intro p hp
        dsimp only [w]
        rw [hJ,hu _ hp,sub_self]
    refine ⟨t,u,fun p hp => ?_⟩
    rw [← hJ]
    exact sub_eq_zero.mp ((hB p (hBA hp)).mp hp w hw)
  · let Q (p : A) (v : ℝ² → ℝ²) := p.val ∉ B ∧ v p.val=0
    have hz : P 0 := by simp [P,bar]
    have ha (v w) (hv : P v) (hw : P w) (n : ℕ) : P (v+(n:ℝ) • w) := by
      constructor
      · intro p hp q hq h
        simp only [Pi.add_apply,Pi.smul_apply,add_sub_add_comm,← smul_sub,
          inner_add_right,inner_smul_right,hv.1 p hp q hq h,hw.1 p hp q hq h,mul_zero,add_zero]
      · intro p hp
        simp [hv.2 _ hp,hw.2 _ hp]
    have hl (p : A) (v w) (m n : ℕ) (hne : m ≠ n)
        (h₁ : Q p (v+(m:ℝ) • w)) (h₂ : Q p (v+(n:ℝ) • w)) : Q p v ∧ Q p w := by
      have he : (m:ℝ) • w p.val = (n:ℝ) • w p.val :=
        add_left_cancel (show v p.val+(m:ℝ) • w p.val=v p.val+(n:ℝ) • w p.val
          from h₁.2.trans h₂.2.symm)
      have hh : (m:ℝ)-(n:ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
      have hw := (smul_eq_zero.mp (show ((m:ℝ)-n) • w p.val = 0 by rw [sub_smul,he,sub_self])).resolve_left hh
      have hv : v p.val+(m:ℝ) • w p.val = 0 := h₁.2
      rw [hw,smul_zero,add_zero] at hv
      exact ⟨⟨h₁.1,hv⟩,h₁.1,hw⟩
    by_contra hn
    have cover (v) (hv : P v) : ∃ p, Q p v := by
      by_contra hh
      apply hn
      refine ⟨v,hv.1,?_⟩
      intro p hp
      exact ⟨fun h => Classical.byContradiction (fun h' => hh ⟨⟨p,hp⟩,h',h⟩),
        fun h => (hB p hp).mp h _ hv⟩
    obtain ⟨p,hh⟩ := one_kernel P hz ha Q hl cover
    exact (hh 0 hz).1 ((hB _ p.property).mpr (fun v hv => (hh v hv).2))

theorem two_slots {V : Type} (T : Finset V) (x : V → ℝ) (D : ℝ) (hd : 1 < D)
    (hu : ∀ p ∈ T, |x p|=1 ∨ |x p|=D)
    (hs : ∀ p ∈ T, ∀ q ∈ T, |x p-x q| ≤ D)
    (hi : Set.InjOn x T) : T.card ≤ 2 := by
  classical
  have bound (a b : ℝ) (h : ∀ p ∈ T, x p=a ∨ x p=b) : T.card ≤ 2 := by
    have hh : T.card ≤ ({a,b}:Finset ℝ).card :=
      Finset.card_le_card_of_injOn x (by
        intro p hp
        simpa only [Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] using h p hp) hi
    by_cases he : a=b
    · simp [he] at hh
      omega
    · simpa [he] using hh
  have hh (p) (hp : p ∈ T) : x p=1 ∨ x p= -1 ∨ x p=D ∨ x p= -D := by
    rcases hu _ hp with h|h <;> rcases le_total 0 (x p) with hl|hl
    · rw [abs_of_nonneg hl] at h; exact Or.inl h
    · rw [abs_of_nonpos hl] at h; right; left; linarith
    · rw [abs_of_nonneg hl] at h; exact Or.inr (Or.inr (Or.inl h))
    · rw [abs_of_nonpos hl] at h; right; right; right; linarith
  by_cases hx : ∃ p ∈ T, |x p|=D
  · obtain ⟨p,hp,he⟩ := hx
    rcases le_total 0 (x p) with h|h
    · rw [abs_of_nonneg h] at he
      apply bound 1 D
      intro q hq
      have hd' := (abs_le.mp (hs p hp q hq)).2
      have := hh q hq
      grind
    · rw [abs_of_nonpos h] at he
      apply bound (-1) (-D)
      intro q hq
      have hd' := (abs_le.mp (hs p hp q hq)).1
      have := hh q hq
      grind
  · push Not at hx
    apply bound 1 (-1)
    intro q hq
    have h := (hu q hq).resolve_right (hx q hq)
    rcases le_total 0 (x q) with hl|hl
    · exact .inl ((abs_of_nonneg hl).symm.trans h)
    · rw [abs_of_nonpos hl] at h; right; linarith

theorem boundary_fan (A B : Finset ℝ²) (D : ℝ) (hD : 1 < D)
    (hdiam : ∀ p ∈ A, ∀ q ∈ A, dist p q ≤ D) (hs : B ⊆ A)
    (v : ℝ² → ℝ²) (hv : ∀ p ∈ A, ∀ q ∈ A, dist p q=1 ∨ dist p q=D →
      ⟪p-q,v p-v q⟫_ℝ = 0)
    (hz : ∀ p ∈ A, v p=0 ↔ p ∈ B) :
    ∀ p ∈ A, p ∉ B →
      (B.filter fun q => dist p q=1 ∨ dist p q=D).card ≤ 2 := by
  classical
  obtain ⟨J,_,_,_,_,hturn⟩ := quarter_turn
  intro p hp hpb
  let T := B.filter fun q => dist p q=1 ∨ dist p q=D
  have hn : v p ≠ 0 := mt (hz p hp).mp hpb
  have hx (q) (hq : q ∈ T) : ∃ t : ℝ, p-q=t • J (v p) := by
    obtain ⟨h,h'⟩ := Finset.mem_filter.mp hq
    have he := hv _ hp _ (hs h) h'
    rw [(hz q (hs h)).mpr h,sub_zero] at he
    exact hturn _ _ hn ((real_inner_comm _ _).trans he)
  choose! t ht using hx
  let x (q) := t q*‖J (v p)‖
  have hdist (q) (hq : q ∈ T) (r) (hr : r ∈ T) : dist q r=|x q-x r| := by
    have he : r-q=(t q-t r) • J (v p) := by
      rw [sub_smul,← ht _ hq,← ht _ hr]
      abel
    rw [dist_comm,dist_eq_norm,he,norm_smul,Real.norm_eq_abs]
    simp only [x,← sub_mul,abs_mul,abs_of_nonneg (norm_nonneg _)]
  apply two_slots T x D hD
  · intro q hq
    have h : dist p q=|x q| := by
      rw [dist_eq_norm,ht _ hq,norm_smul,Real.norm_eq_abs]
      simp only [x,abs_mul,abs_of_nonneg (norm_nonneg _)]
    rw [← h]
    exact (Finset.mem_filter.mp hq).2
  · intro q hq r hr
    rw [← hdist _ hq _ hr]
    exact hdiam _ (hs (Finset.mem_filter.mp hq).1) _ (hs (Finset.mem_filter.mp hr).1)
  · intro q hq r hr he
    apply dist_eq_zero.mp
    rw [hdist _ hq _ hr,he,sub_self,abs_zero]

set_option maxHeartbeats 1300000 in
theorem necessary_profile (A : Finset ℝ²) (hne : A.Nonempty)
    (hs : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → 1 ≤ dist i j)
    (hD : 1 < diam (A : Set ℝ²))
    (hmin : ¬ ∃ B : Finset ℝ², B.card=A.card ∧
      (∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q) ∧ diam (B : Set ℝ²) < diam (A : Set ℝ²))
    (hn : 4000000 ≤ A.card)
    (hu : diam (A : Set ℝ²) ≤ Real.sqrt (2*Real.sqrt 3/Real.pi*(A.card:ℝ))+3)
    (htri : ¬ ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, dist p q=1 ∧ dist q r=1 ∧ dist p r=1) :
    let D := diam (A : Set ℝ²)
    ∃ (E : Finset (ℝ² × ℝ²)) (g : ℝ² × ℝ² → ℝ) (S B : Finset ℝ²),
      S ⊆ B ∧ B ⊆ A ∧ (∀ p, p ∈ S ↔ ∃ e ∈ E, e.1=p ∨ e.2=p) ∧
      E ⊆ A ×ˢ A ∧ (∀ e ∈ E, (e.2,e.1) ∉ E) ∧
      (∀ e ∈ E, (0 < g e ∧ dist e.1 e.2=1) ∨ (g e < 0 ∧ dist e.1 e.2=D)) ∧
      (∀ w : ℝ² → ℝ², ∑ e ∈ E, g e * ⟪e.1-e.2,w e.1-w e.2⟫_ℝ = 0) ∧
      (∀ w : ℝ² → ℝ², 0 ≤ ∑ e ∈ E, g e * ‖w e.1-w e.2‖^2) ∧
      (∀ v : ℝ² → ℝ²,
        (∀ p ∈ A, ∀ q ∈ A, dist p q=1 → 0 ≤ ⟪p-q,v p-v q⟫_ℝ) →
        (∀ p ∈ A, ∀ q ∈ A, dist p q=D → ⟪p-q,v p-v q⟫_ℝ ≤ 0) →
        ∃ (t : ℝ) (u : ℝ²), ∀ p ∈ S, v p = u + t • (WithLp.toLp 2 ![-p 1,p 0] : ℝ²)) ∧
      (∃ e ∈ E, ∃ f ∈ E, g e<0 ∧ g f<0 ∧
        e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2) ∧
      (∀ v : ℝ² → ℝ²,
        (∀ p ∈ A, ∀ q ∈ A, dist p q=1 ∨ dist p q=D → ⟪p-q,v p-v q⟫_ℝ = 0) →
        ∃ (t : ℝ) (u : ℝ²), ∀ p ∈ B, v p=u+t • (WithLp.toLp 2 ![-p 1,p 0] : ℝ²)) ∧
      (∃ v : ℝ² → ℝ², (∀ p ∈ A, ∀ q ∈ A, dist p q=1 ∨ dist p q=D → ⟪p-q,v p-v q⟫_ℝ = 0) ∧
        ∀ p ∈ A, v p=0 ↔ p ∈ B) ∧
      (∀ p ∈ A, p ∉ B → (B.filter fun q => dist p q=1 ∨ dist p q=D).card ≤ 2) ∧
      (4*B.card ≤ ((A ×ˢ A).filter fun z =>
        (dist z.1 z.2=1 ∨ dist z.1 z.2=D) ∧ (z.1 ∈ B ∨ z.2 ∈ B)).card+4) ∧
      (∀ W : Finset ℝ², W ⊆ B → (∃ p ∈ W, p ∈ S) →
        (∃ x ∈ B, ∃ y ∈ B, x ≠ y ∧ x ∉ W ∧ y ∉ W) →
        4*W.card+2 ≤ ((A ×ˢ A).filter fun z =>
          (dist z.1 z.2=1 ∨ dist z.1 z.2=D) ∧ (z.1 ∈ W ∨ z.2 ∈ W)).card) := by
  classical
  let D := diam (A : Set ℝ²)
  obtain ⟨E,g,S,hS,hv,he,hrev,hg,heq,hp,hlock,hpair⟩ :=
    common_diameters A hne hs hD hmin hn hu htri
  obtain ⟨B,hSB,hBA,hbar,z,hz,hz'⟩ := maximal_cluster A S D hS hlock
  have hh (e) (hm : e ∈ E) : e.1 ∈ B ∧ e.2 ∈ B :=
    ⟨hSB ((hv _).mpr ⟨e,hm,.inl rfl⟩),hSB ((hv _).mpr ⟨e,hm,.inr rfl⟩)⟩
  have hfix (v : ℝ² → ℝ²)
      (h₁ : ∀ p ∈ A, ∀ q ∈ A, dist p q=1 → ⟪p-q,v p-v q⟫_ℝ = 0)
      (h₂ : ∀ p ∈ A, ∀ q ∈ A, dist p q=D → ⟪p-q,v p-v q⟫_ℝ = 0) :=
    fixed_bar_pair B v (hbar v fun p hp q hq h => h.elim (h₁ _ hp _ hq) (h₂ _ hp _ hq))
  refine ⟨E,g,S,B,hSB,hBA,hv,he,hrev,hg,heq,hp,hlock,hpair,hbar,⟨z,hz,hz'⟩,
    boundary_fan A B D hD (fun p hp q hq => dist_le_diam_of_mem A.finite_toSet.isBounded hp hq)
      hBA z hz hz',support_count A B D hD E g hh he hrev hg heq hfix hpair,?_⟩
  rintro W hw ⟨p,hpw,hps⟩ hxy
  exact pinned_count A B D hD E g he hrev hg heq hfix W hw ⟨p,hpw,(hv p).mp hps⟩ hxy


-- Full bar rigidity. All active edges are treated as bars. The
-- configuration has at least 2n−2 unordered active pairs.
def H1 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop, ∀ A : Finset ℝ², A.card=n →
    let D := diam (A : Set ℝ²)
    (∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) →
    Real.sqrt (n:ℝ)-1 ≤ D →
    D ≤ Real.sqrt (2*Real.sqrt 3/Real.pi*(n:ℝ))+3 →
    (¬ ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, dist p q=1 ∧ dist q r=1 ∧ dist p r=1) →
    3*n ≤ ((A ×ˢ A).filter (fun z => dist z.1 z.2=1)).card →
    ((A ×ˢ A).filter (fun z => dist z.1 z.2=1)).card ≤ 4*n-8 →
    4*n ≤ ((A ×ˢ A).filter (fun z => dist z.1 z.2=1 ∨ dist z.1 z.2=D)).card+4 →
    (∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, ∃ s ∈ A, dist p q=D ∧ dist r s=D ∧
        p ≠ r ∧ p ≠ s ∧ q ≠ r ∧ q ≠ s) →
    (∀ v : ℝ² → ℝ²,
      (∀ p ∈ A, ∀ q ∈ A, dist p q=1 ∨ dist p q=D → ⟪p-q,v p-v q⟫_ℝ = 0) →
      ∃ (t : ℝ) (u : ℝ²), ∀ p ∈ A, v p=u+t • (WithLp.toLp 2 ![-p 1,p 0] : ℝ²)) →
    ∃ B : Finset ℝ², B.card=n ∧ (∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q) ∧
      diam (B : Set ℝ²) < D

-- A proper block B moving rigidly with the stressed set S.
-- One bar flex moves every exterior point while fixing B.
def H2 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop, ∀ A : Finset ℝ², A.card=n →
    let D := diam (A : Set ℝ²)
    (∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) →
    Real.sqrt (n:ℝ)-1 ≤ D →
    D ≤ Real.sqrt (2*Real.sqrt 3/Real.pi*(n:ℝ))+3 →
    (¬ ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, dist p q=1 ∧ dist q r=1 ∧ dist p r=1) →
    3*n ≤ ((A ×ˢ A).filter (fun z => dist z.1 z.2=1)).card →
    ((A ×ˢ A).filter (fun z => dist z.1 z.2=1)).card ≤ 4*n-8 →
    ∀ (E : Finset (ℝ² × ℝ²)) (g : ℝ² × ℝ² → ℝ) (S B : Finset ℝ²),
      S ⊆ B → B ⊂ A → (∀ p, p ∈ S ↔ ∃ e ∈ E, e.1=p ∨ e.2=p) →
      E ⊆ A ×ˢ A → (∀ e ∈ E, (e.2,e.1) ∉ E) →
      (∀ e ∈ E, (0 < g e ∧ dist e.1 e.2=1) ∨ (g e < 0 ∧ dist e.1 e.2=D)) →
      (∀ w : ℝ² → ℝ², ∑ e ∈ E, g e * ⟪e.1-e.2,w e.1-w e.2⟫_ℝ = 0) →
      (∀ w : ℝ² → ℝ², 0 ≤ ∑ e ∈ E, g e * ‖w e.1-w e.2‖^2) →
      (∀ v : ℝ² → ℝ²,
        (∀ p ∈ A, ∀ q ∈ A, dist p q=1 → 0 ≤ ⟪p-q,v p-v q⟫_ℝ) →
        (∀ p ∈ A, ∀ q ∈ A, dist p q=D → ⟪p-q,v p-v q⟫_ℝ ≤ 0) →
        ∃ (t : ℝ) (u : ℝ²), ∀ p ∈ S, v p = u + t • (WithLp.toLp 2 ![-p 1,p 0] : ℝ²)) →
      (∃ e ∈ E, ∃ f ∈ E, g e<0 ∧ g f<0 ∧
        e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2) →
      (∀ v : ℝ² → ℝ²,
        (∀ p ∈ A, ∀ q ∈ A, dist p q=1 ∨ dist p q=D → ⟪p-q,v p-v q⟫_ℝ = 0) →
        ∃ (t : ℝ) (u : ℝ²), ∀ p ∈ B, v p=u+t • (WithLp.toLp 2 ![-p 1,p 0] : ℝ²)) →
      (∃ v : ℝ² → ℝ², (∀ p ∈ A, ∀ q ∈ A, dist p q=1 ∨ dist p q=D → ⟪p-q,v p-v q⟫_ℝ = 0) ∧
        ∀ p ∈ A, v p=0 ↔ p ∈ B) →
      (∀ p ∈ A, p ∉ B → (B.filter fun q => dist p q=1 ∨ dist p q=D).card ≤ 2) →
      (4*B.card ≤ ((A ×ˢ A).filter fun z =>
        (dist z.1 z.2=1 ∨ dist z.1 z.2=D) ∧ (z.1 ∈ B ∨ z.2 ∈ B)).card+4) →
      (∀ W : Finset ℝ², W ⊆ B → (∃ p ∈ W, p ∈ S) →
        (∃ x ∈ B, ∃ y ∈ B, x ≠ y ∧ x ∉ W ∧ y ∉ W) →
        4*W.card+2 ≤ ((A ×ˢ A).filter fun z =>
          (dist z.1 z.2=1 ∨ dist z.1 z.2=D) ∧ (z.1 ∈ W ∨ z.2 ∈ W)).card) →
      ∃ T : Finset ℝ², T.card=n ∧ (∀ p ∈ T, ∀ q ∈ T, p ≠ q → 1 ≤ dist p q) ∧
        diam (T : Set ℝ²) < D

theorem main : H1 → H2 → OMA.R_Erdos99_erdos_99_R3.H3 := by
  intro h₁ h₂
  filter_upwards [h₁,h₂,Filter.eventually_ge_atTop (4000000:ℕ)] with n hfull hproper hn
  intro A hcard hsep hunit hlo hu _ _ _ _ _ _ _ htri hmin hmax
  by_contra hno
  have hn' : 4000000 ≤ A.card := by rwa [hcard]
  have hD : 1 < diam (A : Set ℝ²) := by
    have hh : (4000000:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [Real.sqrt_nonneg (n:ℝ),Real.sq_sqrt (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have hne : A.Nonempty := by obtain ⟨p,hp,_⟩ := hunit; exact ⟨p,hp⟩
  have hop : ¬ ∃ B : Finset ℝ², B.card=A.card ∧
      (∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q) ∧ diam (B : Set ℝ²) < diam (A : Set ℝ²) := by
    rwa [hcard]
  obtain ⟨E,g,S,B,hSB,hBA,hv,he,hrev,hg,heq,hpos,hlock,hpair,hbar,hflex,hfan,hcount,hpin⟩ :=
    necessary_profile A hne hsep hD hop hn' (by rwa [hcard]) htri
  apply hno
  by_cases h : B=A
  · subst B
    apply hfull A hcard hsep hlo hu htri hmin hmax _ _ hbar
    · rw [← hcard]
      exact hcount.trans (Nat.add_le_add_right
        (Finset.card_le_card fun z hz => Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hz).1,(Finset.mem_filter.mp hz).2.1⟩) 4)
    · obtain ⟨e,he',f,hf,ha,hb,hc⟩ := hpair
      obtain ⟨hp,hq⟩ := Finset.mem_product.mp (he he')
      obtain ⟨hr,hs⟩ := Finset.mem_product.mp (he hf)
      exact ⟨e.1,hp,e.2,hq,f.1,hr,f.2,hs,((hg e he').resolve_left
        (fun h => h.1.not_ge ha.le)).2,((hg f hf).resolve_left (fun h => h.1.not_ge hb.le)).2,hc⟩
  · exact hproper A hcard hsep hlo hu htri hmin hmax E g S B hSB
      (Finset.ssubset_iff_subset_ne.mpr ⟨hBA,h⟩) hv he hrev hg heq hpos hlock hpair
      hbar hflex hfan hcount hpin

end OMA.R_Erdos99_erdos_99_R3_H3_R2
