import OMAStatements.S_minimum_dilation_triangulation_complexity

namespace OMA.S_minimum_dilation_triangulation_complexity

variable {P : Finset QPoint} {E : ↥P → ↥P → Prop} {x y z : ↥P} {r s : ℝ}

private lemma euclid_sq (a b : QPoint) : euclid a b ^ 2 = (sqDist a b : ℝ) := by
  have h : 0 ≤ sqDist a b := add_nonneg (sq_nonneg _) (sq_nonneg _)
  exact Real.sq_sqrt (by exact_mod_cast h)

private lemma euclid_pos (hxy : x ≠ y) : 0 < euclid x y := by
  have h : 0 < sqDist x y := by
    by_cases h₁ : x.val.1 = y.val.1
    · have h₂ : x.val.2 ≠ y.val.2 := fun e => hxy (Subtype.ext (Prod.ext h₁ e))
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr h₂))
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr h₁)) (sq_nonneg _)
  exact Real.sqrt_pos.mpr (by exact_mod_cast h)

private lemma euclid_symm (a b : QPoint) : euclid a b = euclid b a := by
  unfold euclid sqDist
  rw [sub_sq_comm a.1 b.1, sub_sq_comm a.2 b.2]

private lemma singleEdge (h : E x y) : Walk E x y (euclid x y) := by
  simpa only [add_zero] using Walk.cons h (Walk.nil y)

private lemma splitWalk (hxy : x ≠ y) (w : Walk E x y r) :
    ∃ z : ↥P, ∃ s : ℝ, E x z ∧ Walk E z y s ∧ r = euclid x z + s := by
  cases w with
  | nil => exact (hxy rfl).elim
  | cons edge tail => exact ⟨_, _, edge, tail, rfl⟩

private lemma joinWalk (w : Walk E x y r) (u : Walk E y z s) : Walk E x z (r + s) := by
  induction w with
  | nil => simpa only [zero_add] using u
  | cons edge _ ih =>
    rw [add_assoc]
    exact Walk.cons edge (ih u)

private lemma reverseWalk (hp : PlaneGraph E) (w : Walk E x y r) : Walk E y x r := by
  induction w with
  | nil => exact Walk.nil _
  | @cons a b c l edge _ ih =>
    rw [euclid_symm a b, add_comm]
    exact joinWalk ih (singleEdge (hp.1 _ _ edge).2)

/-- 在有限集上可按任意实值函数作严格下降归纳。 -/
private lemma valueInduction {A : Type} [Fintype A] (f : A → ℝ) (p : A → Prop)
    (step : ∀ a, (∀ b, f b < f a → p b) → p a) : ∀ a, p a := by
  classical
  intro a
  by_contra ha
  let bad := Finset.univ.filter (fun b => ¬ p b)
  have he : bad.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
  obtain ⟨b, hb, hmin⟩ := bad.exists_min_image f he
  apply (Finset.mem_filter.mp hb).2
  apply step
  intro c hc
  by_contra h
  exact hc.not_ge (hmin c (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))

private noncomputable def δ (E : ↥P → ↥P → Prop) (x y : ↥P) : ℝ :=
  sInf {l : ℝ | Walk E x y l}

private lemma walk_nonneg (w : Walk E x y r) : 0 ≤ r := by
  induction w with
  | nil => exact le_rfl
  | cons _ _ ih => exact add_nonneg (Real.sqrt_nonneg _) ih

private lemma lower (w : Walk E x y r) : δ E x y ≤ r :=
  csInf_le (s := {l : ℝ | Walk E x y l}) ⟨0, fun _ h => walk_nonneg h⟩ w

/-- 第一步只有有限种选择。对后缀长度取下确界后再取最小值。 -/
private lemma firstStep (hxy : x ≠ y) (reach : ∃ l, Walk E x y l) :
    ∃ z : ↥P, E x z ∧ euclid x z + δ E z y ≤ δ E x y := by
  classical
  let nbr := Finset.univ.filter (E x)
  obtain ⟨a, _, hxa, _, _⟩ := splitWalk hxy reach.choose_spec
  have hne : nbr.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxa⟩⟩
  obtain ⟨z, hz, hmin⟩ := nbr.exists_min_image (fun b => euclid x b + δ E b y) hne
  refine ⟨z, (Finset.mem_filter.mp hz).2, le_csInf reach ?_⟩
  intro l hl
  obtain ⟨b, s, hxb, ws, rfl⟩ := splitWalk hxy (show Walk E x y l from hl)
  exact (hmin b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxb⟩)).trans
    (add_le_add le_rfl (lower ws))

private lemma diag_zero (E : ↥P → ↥P → Prop) (x : ↥P) : δ E x x = 0 := by
  apply le_antisymm (lower (Walk.nil x))
  exact le_csInf (s := {l : ℝ | Walk E x x l}) ⟨0, Walk.nil x⟩ (fun _ w => walk_nonneg w)

/-- 正边长保证最优第一步使下确界严格下降，因此可以取到最短路。 -/
private lemma attained (hp : PlaneGraph E) (conn : ∀ a b, ∃ l, Walk E a b l)
    (x y : ↥P) : Walk E x y (δ E x y) := by
  refine valueInduction (fun a => δ E a y) (fun a => Walk E a y (δ E a y)) ?_ x
  intro a ih
  by_cases h : a = y
  · subst a
    rw [diag_zero]
    exact Walk.nil _
  obtain ⟨b, hab, hstep⟩ := firstStep h (conn a y)
  have hpos := euclid_pos (hp.1 _ _ hab).1
  have hlt : δ E b y < δ E a y := (lt_add_of_pos_left _ hpos).trans_le hstep
  have w := Walk.cons hab (ih b hlt)
  rw [le_antisymm (lower w) hstep]
  exact w

private lemma shortestMetric (hp : PlaneGraph E) (conn : ∀ a b, ∃ l, Walk E a b l) :
    MetricTable (δ E) := by
  refine ⟨diag_zero E, ?_, ?_, ?_⟩
  · intro a b hab
    obtain ⟨z, s, haz, w, heq⟩ := splitWalk hab (attained hp conn a b)
    rw [heq]
    exact add_pos_of_pos_of_nonneg (euclid_pos (hp.1 _ _ haz).1) (walk_nonneg w)
  · intro a b
    exact le_antisymm (lower (reverseWalk hp (attained hp conn b a)))
      (lower (reverseWalk hp (attained hp conn a b)))
  · intro a b c
    exact lower (joinWalk (attained hp conn a c) (attained hp conn c b))

private lemma forced (hp : PlaneGraph E) (conn : ∀ a b, ∃ l, Walk E a b l)
    (h : essential (δ E) x y) : E x y ∧ δ E x y = euclid x y := by
  obtain ⟨z, hxz, hstep⟩ := firstStep h.1 (conn x y)
  have he : z = y := by
    by_contra hzy
    have hlt := h.2 z (hp.1 _ _ hxz).1.symm hzy
    exact hlt.not_ge ((add_le_add (lower (singleEdge hxz)) le_rfl).trans hstep)
  subst z
  rw [diag_zero, add_zero] at hstep
  exact ⟨hxz, le_antisymm (lower (singleEdge hxz)) hstep⟩

private lemma essential_plane {d : ↥P → ↥P → ℝ} (hd : MetricTable d)
    (hp : PlaneGraph E) (sub : essential d ≤ E) : PlaneGraph (essential d) := by
  refine ⟨?_, fun a b c h => hp.2.1 a b c (sub a b h),
    fun a b c e h k => hp.2.2 a b c e (sub a b h) (sub c e k)⟩
  intro a b h
  refine ⟨h.1, h.1.symm, ?_⟩
  intro c hcb hca
  rw [hd.symm b a, hd.symm b c, hd.symm c a, add_comm]
  exact h.2 c hca hcb

/-- 非必需的点对可以精确分解为两个更短的点对。
按表中数值归纳可知，仅用必需边就能实现每一项。 -/
private lemma realize {d : ↥P → ↥P → ℝ} (hd : MetricTable d)
    (he : ∀ a b : ↥P, essential d a b → d a b ^ 2 = (sqDist a b : ℝ))
    (sub : essential d ≤ E) (x y : ↥P) : Walk E x y (d x y) := by
  refine valueInduction (A := ↥P × ↥P) (fun q => d q.1 q.2)
    (fun q => Walk E q.1 q.2 (d q.1 q.2)) ?_ (x, y)
  rintro ⟨a, b⟩ ih
  change Walk E a b (d a b)
  by_cases hab : a = b
  · subst b
    rw [hd.diag]
    exact Walk.nil _
  by_cases h : essential d a b
  · have heq : d a b = euclid a b :=
      (sq_eq_sq₀ (hd.pos a b hab).le (euclid_pos hab).le).mp
        ((he a b h).trans (euclid_sq a b).symm)
    rw [heq]
    exact singleEdge (sub a b h)
  have split : ∃ c, c ≠ a ∧ c ≠ b ∧ d a c + d c b ≤ d a b := by
    by_contra! hstrict
    exact h ⟨hab, hstrict⟩
  obtain ⟨c, hca, hcb, hsum⟩ := split
  have hac : d a c < d a b := (lt_add_of_pos_right _ (hd.pos c b hcb)).trans_le hsum
  have hbc : d c b < d a b := (lt_add_of_pos_left _ (hd.pos a c hca.symm)).trans_le hsum
  rw [le_antisymm (hd.tri a b c) hsum]
  exact joinWalk (ih (a, c) hac) (ih (c, b) hbc)

private lemma stretch_iff {t : ℚ} (ht : 1 < t) {u : ℝ} (hu : 0 ≤ u) (a b : QPoint) :
    u ≤ (t : ℝ) * euclid a b ↔ u ^ 2 ≤ (t : ℝ) ^ 2 * (sqDist a b : ℝ) := by
  have ht' : 0 ≤ (t : ℝ) := by exact_mod_cast (zero_le_one.trans ht.le)
  have h : 0 ≤ (t : ℝ) * euclid a b := mul_nonneg ht' (Real.sqrt_nonneg _)
  rw [← sq_le_sq₀ hu h, mul_pow, euclid_sq]

end OMA.S_minimum_dilation_triangulation_complexity

open OMA.S_minimum_dilation_triangulation_complexity

theorem OMA.solution : type_of% @OMA.S_minimum_dilation_triangulation_complexity.main := by
  intro P t ht
  constructor
  · rintro ⟨E, hmax, routes⟩
    have hp : PlaneGraph E := hmax.1
    have conn : ∀ a b, ∃ l, Walk E a b l := by
      intro a b
      by_cases h : a = b
      · subst b
        exact ⟨0, Walk.nil _⟩
      obtain ⟨l, w, _⟩ := routes a b h
      exact ⟨l, w⟩
    have hd := shortestMetric hp conn
    have sub : essential (δ E) ≤ E := fun _ _ h => (forced hp conn h).1
    refine ⟨δ E, hd, essential_plane hd hp sub, ?_, ?_⟩
    · intro a b h
      rw [(forced hp conn h).2, euclid_sq]
    · intro a b hab
      obtain ⟨l, w, hl⟩ := routes a b hab
      exact (stretch_iff ht (hd.pos a b hab).le a b).mp ((lower w).trans hl)
  · rintro ⟨d, hd, hp, he, bound⟩
    obtain ⟨E, sub, hmax⟩ := Finite.exists_le_maximal hp
    refine ⟨E, hmax, ?_⟩
    intro a b hab
    exact ⟨d a b, realize hd he sub a b,
      (stretch_iff ht (hd.pos a b hab).le a b).mpr (bound a b hab)⟩
