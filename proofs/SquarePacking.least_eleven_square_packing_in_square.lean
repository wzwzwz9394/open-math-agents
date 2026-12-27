import FormalConjectures.Wikipedia.SquarePacking

/-!
用有理数运算生成收敛级数。第 n 项由有限网格染色判定，余项有几何上界。
-/

namespace ElevenGrid

abbrev Index := Fin 11
abbrev Frame (K : Type) := Fin 4 → K
abbrev Family (K : Type) := Index → Frame K
abbrev E := EuclideanSpace ℝ (Fin 2)

def hit {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a : Frame K) (r x y : K) : Prop :=
  |a 2 * (x - a 0) + a 3 * (y - a 1)| < r ∧
  |a 3 * (x - a 0) - a 2 * (y - a 1)| < r

def unit (a : Frame ℝ) : Prop := a 2 ^ 2 + a 3 ^ 2 = 1

def box {K : Type} [Zero K] [One K] [LE K] (x y : K) : Prop :=
  0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1

def valid (r : ℝ) (f : Family ℝ) : Prop :=
  (∀ i, unit (f i)) ∧
  ∀ x y i, hit (f i) r x y →
    box x y ∧ ∀ j, j ≠ i → ¬ hit (f j) r x y

lemma bounds {a : Frame ℝ} (h : unit a) : |a 2| ≤ 1 ∧ |a 3| ≤ 1 := by
  unfold unit at h
  constructor <;> apply abs_le.mpr <;> constructor <;> nlinarith [sq_nonneg (a 2), sq_nonneg (a 3)]

lemma close_hit {a : Frame ℝ} (h : unit a) {r x y : ℝ}
    (hx : |x - a 0| < r) (hy : y = a 1) : hit a r x y := by
  subst y
  obtain ⟨ha,hb⟩ := bounds h
  simp only [hit, sub_self, mul_zero, add_zero, sub_zero, abs_mul]
  exact ⟨lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) ha) hx,
    lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) hb) hx⟩

lemma feasible_bounds {r : ℝ} {f : Family ℝ} (h : valid r f) (hr : 0 < r) :
    r ≤ 1 ∧ ∀ i k, |f i k| ≤ 1 := by
  have hc (i : Index) : box (f i 0) (f i 1) :=
    (h.2 _ _ i (close_hit (h.1 i) (by simpa using hr) rfl)).1
  constructor
  · by_contra! hh
    have hh' : ∀ x, |x - f 0 0| < r → box x (f 0 1) := fun x hx =>
      (h.2 _ _ 0 (close_hit (h.1 0) hx rfl)).1
    have hl := (hh' (f 0 0 - r / 2) (abs_lt.mpr (by constructor <;> linarith))).1
    have hu := (hh' (f 0 0 + r / 2) (abs_lt.mpr (by constructor <;> linarith))).2.1
    linarith
  · intro i k
    obtain ⟨hl,hu,hl',hu'⟩ := hc i
    obtain ⟨ha,hb⟩ := bounds (h.1 i)
    fin_cases k
    · exact (abs_of_nonneg hl).trans_le hu
    · exact (abs_of_nonneg hl').trans_le hu'
    · exact ha
    · exact hb

lemma all_closed {X T : Type} [TopologicalSpace X] {p : X → T → Prop}
    (h : ∀ i, IsClosed {x | p x i}) : IsClosed {x | ∀ i, p x i} := by
  rw [Set.ofPred_forall]
  exact isClosed_iInter h

lemma and_closed {X : Type} [TopologicalSpace X] {p q : X → Prop}
    (hp : IsClosed {x | p x}) (hq : IsClosed {x | q x}) :
    IsClosed {x | p x ∧ q x} := hp.inter hq

lemma imp_closed {X : Type} [TopologicalSpace X] {p q : X → Prop}
    (hp : IsOpen {x | p x}) (hq : IsClosed {x | q x}) :
    IsClosed {x | p x → q x} := by
  simp_rw [imp_iff_not_or]
  exact hp.isClosed_compl.union hq

lemma const_closed {X : Type} [TopologicalSpace X] (p : Prop) :
    IsClosed {_x : X | p} := by
  by_cases hp : p <;> simp [hp]

lemma and_open {X : Type} [TopologicalSpace X] {p q : X → Prop}
    (hp : IsOpen {x | p x}) (hq : IsOpen {x | q x}) :
    IsOpen {x | p x ∧ q x} := hp.inter hq

abbrev Params := ℝ × Family ℝ

lemma valid_closed : IsClosed {z : Params | valid z.1 z.2} := by
  have ho (i : Index) (x y : ℝ) : IsOpen {z : Params | hit (z.2 i) z.1 x y} := by
    unfold hit
    apply and_open <;> apply isOpen_lt <;> fun_prop
  unfold valid
  apply and_closed
  · apply all_closed
    intro i
    unfold unit
    apply isClosed_eq <;> fun_prop
  · apply all_closed
    intro x
    apply all_closed
    intro y
    apply all_closed
    intro i
    apply imp_closed (ho i x y)
    apply and_closed (const_closed _)
    apply all_closed
    intro j
    by_cases e : j = i
    · simp [e]
    · simp only [e, ne_eq, not_false_eq_true, true_implies]
      exact (ho j x y).isClosed_compl

lemma witness : ∃ f, valid (1/22) f := by
  let f : Family ℝ := fun i => ![((i.val : ℝ) * 2 + 1)/22, 1/2, 1, 0]
  refine ⟨f, fun _ => by simp [unit, f], ?_⟩
  have eq (x y : ℝ) (i : Index) :
      hit (f i) (1/22) x y ↔
      (-(1/22) < x - ((i.val : ℝ)*2+1)/22 ∧ x - ((i.val : ℝ)*2+1)/22 < 1/22) ∧
      (-(1/22) < y - 1/2 ∧ y - 1/2 < 1/22) := by
    simp [hit, f, abs_lt]
    intros
    constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith
  intro x y i hi
  obtain ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩ := (eq x y i).mp hi
  constructor
  · have hu : (i.val : ℝ) ≤ 10 := by exact_mod_cast (show i.val ≤ 10 by omega)
    have hl : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
    unfold box
    refine ⟨?_,?_,?_,?_⟩ <;> linarith
  · intro j hji hj
    obtain ⟨⟨h5,h6⟩,_⟩ := (eq x y j).mp hj
    rcases lt_or_gt_of_ne hji with h|h
    · have : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast (show j.val + 1 ≤ i.val from h)
      linarith
    · have : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val from h)
      linarith

lemma best : ∃ r, 0 < r ∧ r ≤ 1 ∧ (∃ f, valid r f) ∧ ∀ t f, valid t f → t ≤ r := by
  let lb : Params := (0, fun _ _ => -1)
  let ub : Params := (1, fun _ _ => 1)
  let D := Set.Icc lb ub ∩ {z : Params | valid z.1 z.2}
  have mem {t : ℝ} {f : Family ℝ} (h : valid t f) (ht : 0 < t) : (t,f) ∈ D := by
    obtain ⟨h1,h2⟩ := feasible_bounds h ht
    exact ⟨⟨⟨ht.le, fun i k => (abs_le.mp (h2 i k)).1⟩,
      ⟨h1, fun i k => (abs_le.mp (h2 i k)).2⟩⟩, h⟩
  obtain ⟨g,hg⟩ := witness
  have hm := mem hg (by norm_num)
  have hd : IsCompact D := isCompact_Icc.inter_right valid_closed
  obtain ⟨⟨r,f⟩,h,hmx⟩ := hd.exists_isMaxOn ⟨_,hm⟩ continuous_fst.continuousOn
  have hr : 0 < r := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/22) (hmx hm)
  refine ⟨r, hr, (feasible_bounds h.2 hr).1, ⟨f,h.2⟩, ?_⟩
  intro t a ha
  by_cases ht : 0 < t
  · exact hmx (mem ha ht)
  · exact (le_of_not_gt ht).trans hr.le


noncomputable def pt (x y : ℝ) : E := WithLp.toLp 2 ![x,y]

lemma dst (p q : E) :
    dist p q ^ 2 = (p 0 - q 0)^2 + (p 1 - q 1)^2 := by
  simp [PiLp.dist_sq_eq_of_L2, Fin.sum_univ_two, Real.dist_eq, sq_abs]

lemma nrm (p : E) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  simpa using dst p 0

lemma inner2 (p q : E) : inner ℝ p q = p 0 * q 0 + p 1 * q 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

lemma rot_norm (a b x y : ℝ) (h : a^2 + b^2 = 1) :
    (a*x+b*y)^2 + (b*x-a*y)^2 = x^2 + y^2 := by
  linear_combination (x^2+y^2)*h

noncomputable def mid : E := pt (1/2) (1/2)

noncomputable def frame (s : ℝ) (e : E ≃ᵢ E) : Frame ℝ :=
  let u := e.toRealLinearIsometryEquiv (pt 1 0)
  ![e mid 0 / s, e mid 1 / s, u 0, u 1]

lemma frame_unit (s : ℝ) (e : E ≃ᵢ E) : unit (frame s e) := by
  let u := e.toRealLinearIsometryEquiv (pt 1 0)
  change u 0 ^ 2 + u 1 ^ 2 = 1
  rw [← nrm]
  dsimp only [u]
  rw [LinearIsometryEquiv.norm_map, nrm]
  change (1:ℝ)^2 + 0^2 = 1
  norm_num

lemma scale_hit (a : Frame ℝ) (s x y u v : ℝ) (hs : 0 < s)
    (h : |a 2 * (x*s-a 0*s) + a 3 * (y*s-a 1*s)| = |u - 1/2|)
    (k : |a 3 * (x*s-a 0*s) - a 2 * (y*s-a 1*s)| = |v - 1/2|) :
    hit a (1/(2*s)) x y ↔ (0 < u ∧ u < 1 ∧ 0 < v ∧ v < 1) := by
  have aux (z t : ℝ) (hz : |z*s| = |t - 1/2|) :
      |z| < 1/(2*s) ↔ 0 < t ∧ t < 1 := by
    rw [abs_mul, abs_of_pos hs] at hz
    rw [show 1/(2*s) = (1/2)/s by ring, lt_div_iff₀ hs, hz, abs_lt]
    constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith
  unfold hit
  rw [aux _ u (by convert h using 2; ring), aux _ v (by convert k using 2; ring),
    and_assoc]

lemma frame_hit {s : ℝ} (hs : 0 < s) (e : E ≃ᵢ E) (x y : ℝ) :
    hit (frame s e) (1/(2*s)) x y ↔
    pt (x*s) (y*s) ∈ e '' SquarePacking.UnitSquare := by
  let p := e.symm (pt (x*s) (y*s))
  let u := e.toRealLinearIsometryEquiv (pt 1 0)
  have hp : e p = pt (x*s) (y*s) := e.apply_symm_apply _
  have hh := e.toRealLinearIsometryEquiv.inner_map_map (pt 1 0) (p - mid)
  rw [map_sub, IsometryEquiv.toRealLinearIsometryEquiv_apply e p,
    IsometryEquiv.toRealLinearIsometryEquiv_apply e mid, sub_sub_sub_cancel_right, hp,
    inner2, inner2] at hh
  change u 0 * (x*s - e mid 0) + u 1 * (y*s - e mid 1) =
    1 * (p 0 - 1/2) + 0 * (p 1 - 1/2) at hh
  rw [one_mul, zero_mul, add_zero] at hh
  have h2 := rot_norm (u 0) (u 1) (x*s-e mid 0) (y*s-e mid 1) (frame_unit s e)
  have hd := congrArg (fun t : ℝ => t^2) (e.dist_eq p mid)
  rw [hp, dst, dst] at hd
  change (x*s-e mid 0)^2 + (y*s-e mid 1)^2 =
    (p 0 - 1/2)^2 + (p 1 - 1/2)^2 at hd
  rw [hh, hd, add_right_inj] at h2
  have hm : pt (x*s) (y*s) ∈ e '' SquarePacking.UnitSquare ↔ p ∈ SquarePacking.UnitSquare := by
    rw [← hp]
    exact e.injective.mem_set_image
  rw [hm]
  apply scale_hit (frame s e) s x y (p 0) (p 1) hs
  · change |u 0 * (x*s-e mid 0/s*s) + u 1 * (y*s-e mid 1/s*s)| = _
    rw [div_mul_cancel₀ _ hs.ne', div_mul_cancel₀ _ hs.ne', hh]
  · change |u 1 * (x*s-e mid 0/s*s) - u 0 * (y*s-e mid 1/s*s)| = _
    rw [div_mul_cancel₀ _ hs.ne', div_mul_cancel₀ _ hs.ne']
    exact (sq_eq_sq_iff_abs_eq_abs _ _).mp h2

lemma to_valid {s : ℝ} (p : SquarePacking.Packing 11 SquarePacking.UnitSquare
    (SquarePacking.Square s)) : 0 < s ∧ ∃ f, valid (1/(2*s)) f := by
  have hm : mid ∈ SquarePacking.UnitSquare := by
    change (0:ℝ) < 1/2 ∧ (1:ℝ)/2 < 1 ∧ (0:ℝ) < 1/2 ∧ (1:ℝ)/2 < 1
    norm_num
  have hi := p.inside 0 (Set.mem_image_of_mem _ hm)
  have hs : 0 < s := hi.1.trans hi.2.1
  refine ⟨hs, fun i => frame s (p.embeddings i), fun i => frame_unit _ _, ?_⟩
  intro x y i h
  have hi' := (frame_hit hs _ x y).mp h
  constructor
  · have ht := p.inside i hi'
    change 0 < x*s ∧ x*s < s ∧ 0 < y*s ∧ y*s < s at ht
    obtain ⟨h1,h2,h3,h4⟩ := ht
    exact ⟨le_of_mul_le_mul_right (by simpa using h1.le : 0*s ≤ x*s) hs,
      le_of_mul_le_mul_right (by simpa using h2.le : x*s ≤ 1*s) hs,
      le_of_mul_le_mul_right (by simpa using h3.le : 0*s ≤ y*s) hs,
      le_of_mul_le_mul_right (by simpa using h4.le : y*s ≤ 1*s) hs⟩
  · intro j hji hj
    exact Set.disjoint_left.mp (p.disjoint (Ne.symm hji)) hi' ((frame_hit hs _ x y).mp hj)


noncomputable def spin (a : Frame ℝ) (p : E) : E :=
  pt (a 2*p 0 + a 3*p 1) (a 3*p 0 - a 2*p 1)

lemma spin_twice (a : Frame ℝ) (h : unit a) (p : E) : spin a (spin a p) = p := by
  unfold unit at h
  ext i
  fin_cases i
  · change a 2*(a 2*p 0 + a 3*p 1) + a 3*(a 3*p 0 - a 2*p 1) = p 0
    linear_combination p 0*h
  · change a 3*(a 2*p 0 + a 3*p 1) - a 2*(a 3*p 0 - a 2*p 1) = p 1
    linear_combination p 1*h

noncomputable def turn (a : Frame ℝ) (h : unit a) : E ≃ᵢ E where
  toFun := spin a
  invFun := spin a
  left_inv := spin_twice a h
  right_inv := spin_twice a h
  isometry_toFun := by
    apply Isometry.of_dist_eq
    intro p q
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [dst, dst]
    change (a 2*p 0 + a 3*p 1 - (a 2*q 0 + a 3*q 1))^2 +
      (a 3*p 0 - a 2*p 1 - (a 3*q 0 - a 2*q 1))^2 = _
    linear_combination rot_norm (a 2) (a 3) (p 0 - q 0) (p 1 - q 1) h

noncomputable def locate (a : Frame ℝ) (h : unit a) (s : ℝ) : E ≃ᵢ E :=
  ((IsometryEquiv.addRight (-mid)).trans (turn a h)).trans
    (IsometryEquiv.addRight (pt (a 0*s) (a 1*s)))

lemma locate_hit (a : Frame ℝ) (h : unit a) {s : ℝ} (hs : 0 < s) (p : E) :
    p ∈ locate a h s '' SquarePacking.UnitSquare ↔
    hit a (1/(2*s)) (p 0/s) (p 1/s) := by
  have aux (e : E ≃ᵢ E) :
      p ∈ e '' SquarePacking.UnitSquare ↔ e.symm p ∈ SquarePacking.UnitSquare := by
    rw [← e.injective.mem_set_image (a := e.symm p), e.apply_symm_apply]
  rw [aux]
  symm
  apply scale_hit a s (p 0/s) (p 1/s) ((locate a h s).symm p 0)
    ((locate a h s).symm p 1) hs
  · rw [div_mul_cancel₀ _ hs.ne', div_mul_cancel₀ _ hs.ne']
    change _ = |a 2*(p 0 + -(a 0*s)) + a 3*(p 1 + -(a 1*s)) + -(-(1/2)) - 1/2|
    congr 1
    ring
  · rw [div_mul_cancel₀ _ hs.ne', div_mul_cancel₀ _ hs.ne']
    change _ = |a 3*(p 0 + -(a 0*s)) - a 2*(p 1 + -(a 1*s)) + -(-(1/2)) - 1/2|
    congr 1
    ring

lemma strict_box {r : ℝ} {f : Family ℝ} (h : valid r f)
    {i : Index} {x y : ℝ} (hi : hit (f i) r x y) :
    x ∈ Set.Ioo (0:ℝ) 1 ∧ y ∈ Set.Ioo (0:ℝ) 1 := by
  rw [← interior_Icc]
  constructor
  · have ho : IsOpen {z | hit (f i) r z y} := by
      unfold hit
      apply and_open <;> apply isOpen_lt <;> fun_prop
    exact interior_maximal (s := Set.Icc (0 : ℝ) 1)
      (fun z hz => ⟨(h.2 z y i hz).1.1, (h.2 z y i hz).1.2.1⟩) ho hi
  · have ho : IsOpen {z | hit (f i) r x z} := by
      unfold hit
      apply and_open <;> apply isOpen_lt <;> fun_prop
    exact interior_maximal (s := Set.Icc (0 : ℝ) 1)
      (fun z hz => (h.2 x z i hz).1.2.2) ho hi

lemma to_packing {s : ℝ} (hs : 0 < s) {f : Family ℝ} (h : valid (1/(2*s)) f) :
    Nonempty (SquarePacking.Packing 11 SquarePacking.UnitSquare (SquarePacking.Square s)) := by
  refine ⟨⟨fun i => locate (f i) (h.1 i) s, ?_, ?_⟩⟩
  · intro i j hij
    rw [Set.disjoint_left]
    intro p hi hj
    exact (h.2 _ _ i ((locate_hit _ _ hs p).mp hi)).2 j hij.symm ((locate_hit _ _ hs p).mp hj)
  · intro i p hi
    obtain ⟨⟨hx,hx'⟩,⟨hy,hy'⟩⟩ := strict_box h ((locate_hit _ _ hs p).mp hi)
    rw [lt_div_iff₀ hs, zero_mul] at hx hy
    rw [div_lt_iff₀ hs, one_mul] at hx' hy'
    exact ⟨hx,hx',hy,hy'⟩


/- 有限网格的坐标和判定只涉及有理数。每个格点至多被标记一次。 -/
abbrev Cell (m k : ℕ) := Fin (2*k*m+1)

def grid {m k : ℕ} (i : Cell m k) : ℚ := (i.val : ℚ) / m - k

abbrev Code (m : ℕ) := Family (Cell m 1)

def readQ {m : ℕ} (g : Code m) (i : Index) : Frame ℚ := fun k => grid (g i k)

def margin {K : Type} [One K] [Add K] [LE K] (d x y : K) : Prop :=
  d ≤ x ∧ x + d ≤ 1 ∧ d ≤ y ∧ y + d ≤ 1

def mark {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (f : Family K) (d t x y : K) : Prop :=
  ∀ i, hit (f i) (t - 50*d) x y →
    margin d x y ∧ ∀ j, j ≠ i → ¬ hit (f j) (t - 50*d) x y

def pass (m : ℕ) (t : ℚ) : Prop :=
  ∃ g : Code m,
    (∀ i, |readQ g i 2 ^ 2 + readQ g i 3 ^ 2 - 1| ≤ 4 * (1 / (m : ℚ))) ∧
    ∀ u v : Cell m 4, mark (readQ g) (1/m) t (grid u) (grid v)

instance passDecision (m : ℕ) (t : ℚ) : Decidable (pass m t) := by
  unfold pass mark hit margin
  infer_instance

noncomputable def readR {m : ℕ} (g : Code m) (i : Index) : Frame ℝ :=
  fun k => (readQ g i k : ℝ)

lemma pass_iff (m : ℕ) (t : ℚ) : pass m t ↔
    ∃ g : Code m,
    (∀ i, |readR g i 2 ^ 2 + readR g i 3 ^ 2 - 1| ≤ 4 * (1 / (m : ℝ))) ∧
    ∀ u v : Cell m 4, mark (readR g) (1/m) (t:ℝ) (grid u) (grid v) := by
  unfold pass mark hit margin readR
  rw [show 1/(m:ℝ) = ((1/(m:ℚ) : ℚ) : ℝ) by push_cast; rfl]
  generalize 1/(m:ℚ) = δ
  norm_cast

lemma grid_bound {m k : ℕ} (hm : 0 < (m:ℝ)) (i : Cell m k) :
    |(grid i:ℝ)| ≤ (k:ℝ) := by
  have hu : (i.val : ℝ) ≤ 2*k*m := by
    exact_mod_cast (Nat.le_of_lt_succ i.isLt)
  unfold grid
  push_cast
  rw [abs_le]
  have hl : (0:ℝ) ≤ i.val / (m:ℝ) := by positivity
  have hr : (i.val : ℝ) / m ≤ 2*k := (div_le_iff₀ hm).mpr hu
  constructor <;> linarith

lemma grid_near {m k : ℕ} (hm : 0 < (m:ℝ)) {x : ℝ} (hx : |x| ≤ (k:ℝ)) :
    ∃ i : Cell m k, |x - (grid i:ℝ)| ≤ 1/(m:ℝ) := by
  have h := abs_le.mp hx
  have h0 : 0 ≤ (x + k) * m := mul_nonneg (by linarith) hm.le
  have hl := Nat.floor_le h0
  have hu := Nat.lt_floor_add_one ((x + k) * m)
  have hi : ⌊(x + k) * m⌋₊ ≤ 2*k*m := by
    apply Nat.cast_le (α := ℝ) |>.mp
    push_cast
    exact hl.trans (mul_le_mul_of_nonneg_right (by linarith) hm.le)
  refine ⟨⟨_, Nat.lt_succ_of_le hi⟩, ?_⟩
  simp only [grid, Rat.cast_sub, Rat.cast_div, Rat.cast_natCast]
  rw [abs_le]
  generalize ⌊(x + k) * m⌋₊ = j at *
  constructor <;> field_simp <;> linarith

lemma read_bound {m : ℕ} (hm : 0 < (m:ℝ)) (g : Code m) (i : Index) (k : Fin 4) :
    |readR g i k| ≤ 1 := by simpa [readR, readQ] using grid_bound hm (g i k)

lemma perturb {d a b c e x u : ℝ}
    (hd : 0 ≤ d) (hb : |b| ≤ 1) (hc : |c| ≤ 1) (hx : |x| ≤ 4)
    (hab : |a-b| ≤ 4*d) (hce : |c-e| ≤ 4*d) (hxu : |x-u| ≤ d) :
    |b*(u-e) - a*(x-c)| ≤ 25*d := by
  rw [show b*(u-e) - a*(x-c) = (b-a)*(x-c) + b*((u-x)+(c-e)) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_sub_comm b a]
  have h1 : |x-c| ≤ 5 := (abs_sub _ _).trans (by linarith)
  have h2 : |u-x+(c-e)| ≤ 5*d := by
    apply (abs_add_le _ _).trans
    rw [abs_sub_comm u x]
    linarith
  have hp := mul_le_mul hab h1 (abs_nonneg _) (by positivity)
  have hq := mul_le_mul hb h2 (abs_nonneg _) (by norm_num)
  linarith

lemma shift {a b : Frame ℝ} {r d x y u v : ℝ}
    (hd : 0 ≤ d) (ha : ∀ k, |a k| ≤ 1) (hb : ∀ k, |b k| ≤ 1)
    (hab : ∀ k, |a k - b k| ≤ 4*d) (hx : |x| ≤ 4) (hy : |y| ≤ 4)
    (hxu : |x-u| ≤ d) (hyv : |y-v| ≤ d) (h : hit a (r-50*d) x y) : hit b r u v := by
  have h1 := perturb hd (hb 2) (ha 0) hx (hab 2) (hab 0) hxu
  have h2 := perturb hd (hb 3) (ha 1) hy (hab 3) (hab 1) hyv
  have h3 := perturb hd (hb 3) (ha 0) hx (hab 3) (hab 0) hxu
  have h4 := perturb hd (hb 2) (ha 1) hy (hab 2) (hab 1) hyv
  constructor
  · have ht := abs_lt.mp h.1
    exact abs_lt.mpr (by constructor <;> linarith only [ht, abs_le.mp h1, abs_le.mp h2])
  · have ht := abs_lt.mp h.2
    exact abs_lt.mpr (by constructor <;> linarith only [ht, abs_le.mp h3, abs_le.mp h4])

lemma almost_unit {a b : Frame ℝ} {d : ℝ} (hu : unit a)
    (hb : ∀ k, |b k| ≤ 1) (hd : 0 ≤ d) (hn : ∀ k, |a k - b k| ≤ d) :
    |b 2 ^ 2 + b 3 ^ 2 - 1| ≤ 4*d := by
  have h (k : Fin 4) (hk : |a k| ≤ 1) : |b k^2 - a k^2| ≤ 2*d := by
    rw [sq_sub_sq, abs_mul, abs_sub_comm, mul_comm]
    apply (mul_le_mul (hn k) ((abs_add_le _ _).trans (add_le_add (hb k) hk))
      (abs_nonneg _) hd).trans
    linarith
  have h2 := abs_le.mp (h 2 (bounds hu).1)
  have h3 := abs_le.mp (h 3 (bounds hu).2)
  unfold unit at hu
  exact abs_le.mpr (by constructor <;> linarith)


lemma pass_of_valid {m : ℕ} {t : ℚ} {r : ℝ} {f : Family ℝ} (hm : 0 < (m:ℝ))
    (hr : 0 < r) (h : valid r f) (ht : (t:ℝ) ≤ r) : pass m t := by
  let d : ℝ := 1/m
  have hd : 0 ≤ d := by unfold d; positivity
  have hf := (feasible_bounds h hr).2
  have near (i : Index) (k : Fin 4) : ∃ z : Cell m 1, |f i k - (grid z : ℝ)| ≤ d :=
    grid_near hm (by simpa using hf i k)
  choose g hg using near
  have hg' (i k) : |readR g i k - f i k| ≤ 4*d := by
    rw [abs_sub_comm]
    exact (hg i k).trans (by linarith)
  refine (pass_iff m t).mpr ⟨g, fun i => almost_unit (h.1 i) (read_bound hm g i) hd (hg i), ?_⟩
  intro u v
  have hu : |(grid u:ℝ)| ≤ 4 := by simpa using grid_bound hm u
  have hv : |(grid v:ℝ)| ≤ 4 := by simpa using grid_bound hm v
  have step (i : Index) (hi : hit (readR g i) ((t:ℝ)-50*d) (grid u) (grid v))
      (x y : ℝ) (hx : |(grid u:ℝ)-x| ≤ d) (hy : |(grid v:ℝ)-y| ≤ d) :
      hit (f i) r x y := by
    have H := shift hd (read_bound hm g i) (hf i) (hg' i) hu hv hx hy hi
    exact ⟨H.1.trans_le ht, H.2.trans_le ht⟩
  intro i hi
  have hs (x y : ℝ) (hx : |(grid u:ℝ)-x| ≤ d) (hy : |(grid v:ℝ)-y| ≤ d) :=
    h.2 x y i (step i hi x y hx hy)
  have ho (z : ℝ) : |z-z| ≤ d := by simpa using hd
  constructor
  · have H1 := (hs ((grid u:ℝ)-d) ((grid v:ℝ)-d)
      (by simp [abs_of_nonneg hd]) (by simp [abs_of_nonneg hd])).1
    have H2 := (hs ((grid u:ℝ)+d) ((grid v:ℝ)+d)
      (by simp [abs_of_nonneg hd]) (by simp [abs_of_nonneg hd])).1
    exact ⟨sub_nonneg.mp H1.1, H2.2.1, sub_nonneg.mp H1.2.2.1, H2.2.2.2⟩
  · intro j hji hj
    exact (hs _ _ (ho _) (ho _)).2 j hji (step j hj _ _ (ho _) (ho _))

lemma normalize {b : Frame ℝ} {d : ℝ} (hd : 0 ≤ d) (he : 4*d < 1)
    (hb : ∀ k, |b k| ≤ 1) (hn : |b 2 ^ 2 + b 3 ^ 2 - 1| ≤ 4*d) :
    ∃ a : Frame ℝ, unit a ∧ (∀ k, |a k| ≤ 1) ∧ ∀ k, |a k - b k| ≤ 4*d := by
  let q := Real.sqrt (b 2 ^ 2 + b 3 ^ 2)
  have hq : 0 < q := Real.sqrt_pos.mpr (by linarith [abs_le.mp hn])
  have hq2 : q^2 = b 2^2 + b 3^2 := Real.sq_sqrt (by positivity)
  let a : Frame ℝ := ![b 0, b 1, b 2/q, b 3/q]
  have hu : unit a := by
    change (b 2/q)^2 + (b 3/q)^2 = 1
    rw [div_pow, div_pow, ← add_div, ← hq2, div_self (by positivity)]
  have ha : ∀ k, |a k| ≤ 1 := by
    intro k
    fin_cases k
    · exact hb 0
    · exact hb 1
    · exact (bounds hu).1
    · exact (bounds hu).2
  have hh : |1-q| ≤ 4*d := by
    have ht : |(1-q)*(1+q)| ≤ 4*d := by
      rw [show (1-q)*(1+q) = -(b 2^2+b 3^2-1) by nlinarith, abs_neg]
      exact hn
    rw [abs_mul, abs_of_pos (by linarith : 0 < 1+q)] at ht
    nlinarith [abs_nonneg (1-q)]
  have hp (k : Fin 4) (hk : a k * q = b k) : |a k - b k| ≤ 4*d := by
    rw [← hk, ← mul_one_sub, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (ha k)).trans hh
  refine ⟨a,hu,ha,?_⟩
  intro k
  fin_cases k
  · change |b 0-b 0| ≤ 4*d
    simpa using mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hd
  · change |b 1-b 1| ≤ 4*d
    simpa using mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hd
  · exact hp 2 (div_mul_cancel₀ _ hq.ne')
  · exact hp 3 (div_mul_cancel₀ _ hq.ne')


lemma hit_bounds {a : Frame ℝ} {r x y : ℝ} (hu : unit a) (ha : ∀ k, |a k| ≤ 1)
    (hr : r ≤ 1) (h : hit a r x y) : |x| ≤ 4 ∧ |y| ≤ 4 := by
  have aux (u : ℝ) (h' : |u| < r) : u^2 ≤ 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg u]
  have he := rot_norm (a 2) (a 3) (x-a 0) (y-a 1) hu
  have he' : (x-a 0)^2 + (y-a 1)^2 ≤ 2 := by
    linarith only [he, aux _ h.1, aux _ h.2]
  have hx : |x-a 0| ≤ 2 := by nlinarith [sq_abs (x-a 0), sq_nonneg (y-a 1)]
  have hy : |y-a 1| ≤ 2 := by nlinarith [sq_abs (y-a 1), sq_nonneg (x-a 0)]
  constructor
  · rw [← sub_add_cancel x (a 0)]
    exact (abs_add_le _ _).trans (by linarith [ha 0])
  · rw [← sub_add_cancel y (a 1)]
    exact (abs_add_le _ _).trans (by linarith [ha 1])

lemma valid_of_pass {m : ℕ} {t : ℚ} (hm : 0 < (m:ℝ)) (he : 4*(1/(m:ℝ)) < 1)
    (ht : (t:ℝ) ≤ 1) (h : pass m t) : ∃ f, valid ((t:ℝ) - 100*(1/(m:ℝ))) f := by
  let d : ℝ := 1/m
  have hd : 0 ≤ d := by unfold d; positivity
  obtain ⟨g,hg,hc⟩ := (pass_iff m t).mp h
  choose f hf using fun i => normalize hd he (read_bound hm g i) (hg i)
  let r : ℝ := t - 100*d
  have hr : r ≤ 1 := by unfold r; linarith
  refine ⟨f,fun i => (hf i).1,?_⟩
  intro x y i hi
  obtain ⟨hx,hy⟩ := hit_bounds (hf i).1 (hf i).2.1 hr hi
  obtain ⟨u,hu⟩ := grid_near (k := 4) hm (x := x) (by simpa using hx)
  obtain ⟨v,hv⟩ := grid_near (k := 4) hm (x := y) (by simpa using hy)
  have step (j : Index) (hj : hit (f j) r x y) :
      hit (readR g j) ((t:ℝ)-50*d) (grid u) (grid v) := by
    apply shift hd (hf j).2.1 (read_bound hm g j) (hf j).2.2 hx hy hu hv
    rwa [show (t:ℝ) - 50*d - 50*d = r by unfold r; ring]
  obtain ⟨⟨h1,h2,h3,h4⟩,hh⟩ := hc u v i (step i hi)
  constructor
  · refine ⟨?_,?_,?_,?_⟩ <;> linarith only [h1,h2,h3,h4,abs_le.mp hu,abs_le.mp hv]
  · exact fun j hji hj => hh j hji (step j hj)

/- 每项是零或 (3/4)^n / 4。只需在一个有理阈值上计算一次有限判定。 -/

def mesh (n : ℕ) := 400 * 2^n

def width (n : ℕ) : ℚ := (3/4 : ℚ)^n

def increment (n : ℕ) (a : ℚ) : ℚ :=
  if a + width n / 2 ≤ 1 ∧ pass (mesh n) (a + width n / 2) then width n / 4 else 0

def partialValue : ℕ → ℚ
  | 0 => 0
  | n+1 => partialValue n + increment n (partialValue n)

def term (n : ℕ) : ℚ := increment n (partialValue n)

lemma resolution (n : ℕ) : 0 < (mesh n : ℝ) ∧ 4*(1/(mesh n:ℝ)) < 1 ∧
    100*(1/(mesh n:ℝ)) ≤ (width n:ℝ) / 4 := by
  unfold mesh width
  push_cast
  have h : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
  refine ⟨by positivity, ?_, ?_⟩
  · field_simp
    linarith
  · have hi : ((1:ℝ)/2)^n ≤ ((3:ℝ)/4)^n :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) n
    rw [div_pow, one_pow] at hi
    have h' := (div_le_iff₀ (by positivity : (0:ℝ) < 2^n)).mp hi
    field_simp
    linarith

lemma approx {r : ℝ} (hr : 0 < r) (hu : r ≤ 1) (hf : ∃ f, valid r f)
    (hmax : ∀ t f, valid t f → t ≤ r) (n : ℕ) :
    (partialValue n : ℝ) ≤ r ∧ r ≤ (partialValue n : ℝ) + (width n : ℝ) := by
  induction n with
  | zero => simpa [partialValue, width] using And.intro hr.le hu
  | succ n ih =>
    obtain ⟨hm,he,hd⟩ := resolution n
    have hw : 0 ≤ (width n:ℝ) := by unfold width; push_cast; positivity
    have hw' : (width (n+1):ℝ) = (width n:ℝ)* (3/4) := by
      unfold width
      rw [pow_succ]
      push_cast
      rfl
    let t := partialValue n + width n / 2
    have ht : (t:ℝ) = (partialValue n:ℝ) + (width n:ℝ) / 2 := by
      dsimp only [t]
      push_cast
      rfl
    rw [partialValue, Rat.cast_add, hw']
    unfold increment
    by_cases hp : t ≤ 1 ∧ pass (mesh n) t
    · rw [if_pos hp]
      have ht1 : (t:ℝ) ≤ 1 := by exact_mod_cast hp.1
      obtain ⟨g,hg⟩ := valid_of_pass hm he ht1 hp.2
      have hlo := hmax _ g hg
      push_cast
      constructor <;> linarith
    · rw [if_neg hp]
      have hhi : r < (t:ℝ) := by
        by_contra! ht'
        obtain ⟨f,hf⟩ := hf
        exact hp ⟨by exact_mod_cast ht'.trans hu, pass_of_valid hm hr hf ht'⟩
      push_cast
      constructor <;> linarith


lemma series {r : ℝ} (hr : 0 < r) (hu : r ≤ 1) (hf : ∃ f, valid r f)
    (hmax : ∀ t f, valid t f → t ≤ r) :
    HasSum (fun n => (term n : ℝ)) r := by
  have hn (n : ℕ) : 0 ≤ (term n : ℝ) := by
    unfold term increment width
    split <;> push_cast <;> positivity
  have hs (n : ℕ) : ∑ i ∈ Finset.range n, (term i : ℝ) = (partialValue n : ℝ) := by
    induction n with
    | zero => simp [partialValue]
    | succ n ih => rw [Finset.sum_range_succ, ih, partialValue, Rat.cast_add]; rfl
  rw [hasSum_iff_tendsto_nat_of_nonneg hn]
  simp_rw [hs]
  have h0 : Filter.Tendsto (fun n => (width n:ℝ)) Filter.atTop (nhds 0) := by
    unfold width
    push_cast
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hl : Filter.Tendsto (fun n => r - (width n:ℝ)) Filter.atTop (nhds r) := by
    simpa using (tendsto_const_nhds (x := r)).sub h0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
    (fun n => sub_le_iff_le_add.mpr (approx hr hu hf hmax n).2)
    (fun n => (approx hr hu hf hmax n).1)

lemma reciprocal {x : ℝ} (hx : 0 < x) : 1 / (2 * (1 / (2 * x))) = x := by
  field_simp

lemma optimum :
    IsLeast {x : ℝ | Nonempty (SquarePacking.Packing 11 SquarePacking.UnitSquare
      (SquarePacking.Square x))} (1 / (2 * ∑' n : ℕ, (term n : ℝ))) := by
  obtain ⟨r, hr, hu, hf, hmax⟩ := best
  rw [(series hr hu hf hmax).tsum_eq]
  constructor
  · obtain ⟨f,hf⟩ := hf
    apply to_packing (by positivity) (f := f)
    rwa [reciprocal hr]
  · rintro s ⟨p⟩
    obtain ⟨hs,g,hg⟩ := to_valid p
    calc
      1/(2*r) ≤ 1/(2*(1/(2*s))) := one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (hmax _ _ hg) (by norm_num))
      _ = s := reciprocal hs

end ElevenGrid

/-- 显式级数。分母中级数的第 n 项为零或 3^n / 4^(n+1)，
由有限有理运算确定。取前 N 项的误差至多为 (3/4)^N。 -/
noncomputable def OMA.answer : ℝ :=
  1 / (2 * ∑' n : ℕ, (ElevenGrid.term n : ℝ))

theorem OMA.solution : SquarePacking.least_eleven_square_packing_in_square.answer = OMA.answer → type_of% @SquarePacking.least_eleven_square_packing_in_square := by
  intro h
  rw [h]
  exact ElevenGrid.optimum
