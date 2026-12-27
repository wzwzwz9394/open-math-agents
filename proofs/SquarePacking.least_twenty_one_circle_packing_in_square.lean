import FormalConjectures.Wikipedia.SquarePacking

/-!
用整点图生成二进制级数。每轮只需两个有限图的判定，系数为 0、2 或 4。
几何部分把任意等距变换化为圆心条件，并证明取整引起的半径损失至多为 2。
-/

namespace DiscDigits

abbrev I := Fin 21
abbrev V := Fin 2 → ℝ
abbrev E := EuclideanSpace ℝ (Fin 2)
abbrev Config := I → V

noncomputable def pt (x : V) : E := WithLp.toLp 2 x

lemma d2 (p q : E) :
    dist p q ^ 2 = (p 0 - q 0)^2 + (p 1 - q 1)^2 := by
  simp [PiLp.dist_sq_eq_of_L2, Fin.sum_univ_two, Real.dist_eq, sq_abs]

def good (s r : ℝ) (f : Config) : Prop :=
  (∀ i k, r ≤ f i k ∧ f i k + r ≤ s) ∧
  ∀ i j, i ≠ j → r + r ≤ dist (pt (f i)) (pt (f j))

lemma scale {s r : ℝ} {f : Config} (h : good s r f) {a : ℝ} (ha : 0 < a) :
    good (a*s) (a*r) (fun i k => a * f i k) := by
  constructor
  · intro i k
    rw [← mul_add]
    exact ⟨mul_le_mul_of_nonneg_left (h.1 i k).1 ha.le,
      mul_le_mul_of_nonneg_left (h.1 i k).2 ha.le⟩
  · intro i j hij
    change a*r + a*r ≤ dist (a • pt (f i)) (a • pt (f j))
    rw [dist_smul₀, Real.norm_of_nonneg ha.le, ← mul_add]
    exact mul_le_mul_of_nonneg_left (h.2 i j hij) ha.le

lemma disc : SquarePacking.UnitCircle = Metric.ball (0 : E) 1 := by
  ext p
  simp only [SquarePacking.UnitCircle, SquarePacking.Circle, Set.mem_ofPred_eq,
    NNReal.coe_one, Metric.mem_ball]
  have he : dist p 0 ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by simpa using d2 p 0
  constructor <;> intro h <;> nlinarith [dist_nonneg (x := p) (y := (0:E))]

lemma inside {s : ℝ} (p : E) :
    Metric.ball p 1 ⊆ SquarePacking.Square s ↔ ∀ k, 1 ≤ p k ∧ p k + 1 ≤ s := by
  have mem (q : E) : q ∈ SquarePacking.Square s ↔ ∀ k, 0 < q k ∧ q k < s := by
    simp [SquarePacking.Square, Fin.forall_fin_two, and_assoc]
  constructor
  · intro h k
    have hp := (mem p).mp (h (Metric.mem_ball_self (by norm_num))) k
    have aux (x : ℝ) (hx : (x - p k)^2 < 1) : 0 < x ∧ x < s := by
      let q : E := pt (Function.update (fun j => p j) k x)
      have he : dist q p ^ 2 = (x - p k)^2 := by
        rw [d2]
        fin_cases k <;> simp [q, pt, Function.update]
      have hq : q ∈ Metric.ball p 1 := Metric.mem_ball.mpr (by nlinarith)
      have hi := (mem q).mp (h hq) k
      change 0 < Function.update (fun j => p j) k x k ∧
        Function.update (fun j => p j) k x k < s at hi
      simpa using hi
    constructor
    · by_contra! hh
      exact lt_irrefl _ (aux 0 (by nlinarith [hp.1])).1
    · by_contra! hh
      exact lt_irrefl _ (aux s (by nlinarith [hp.2])).2
  · intro h q hq
    apply (mem q).mpr
    intro k
    have hdist := (PiLp.dist_apply_le q p k).trans_lt (Metric.mem_ball.mp hq)
    rw [Real.dist_eq, abs_lt] at hdist
    constructor <;> linarith [h k]

lemma image_disc (e : E ≃ᵢ E) :
    e '' SquarePacking.UnitCircle = Metric.ball (e 0) 1 := by
  rw [disc, IsometryEquiv.image_ball]

lemma from_packing {s : ℝ}
    (p : SquarePacking.Packing 21 SquarePacking.UnitCircle (SquarePacking.Square s)) :
    0 < s ∧ ∃ f, good s 1 f := by
  let f : Config := fun i k => p.embeddings i 0 k
  have hb (i : I) : ∀ k, 1 ≤ f i k ∧ f i k + 1 ≤ s := by
    have h := p.inside i
    rw [image_disc] at h
    exact (inside _).mp h
  refine ⟨by linarith [hb 0 0], f, hb, ?_⟩
  intro i j hij
  have hd := p.disjoint hij
  dsimp only at hd
  rw [image_disc, image_disc,
    disjoint_ball_ball_iff (by norm_num) (by norm_num)] at hd
  exact hd

lemma to_packing {s : ℝ} {f : Config} (h : good s 1 f) :
    Nonempty (SquarePacking.Packing 21 SquarePacking.UnitCircle (SquarePacking.Square s)) := by
  refine ⟨⟨fun i => IsometryEquiv.addRight (pt (f i)), ?_, ?_⟩⟩
  · intro i j hij
    rw [image_disc, image_disc,
      disjoint_ball_ball_iff (by norm_num) (by norm_num)]
    simpa using h.2 i j hij
  · intro i
    rw [image_disc, inside]
    simpa [pt] using h.1 i

/- 从边长为 10 的正方形中的 5 × 5 方阵取前 21 个点。 -/
lemma witness : ∃ f, good 1 (1/10) f := by
  let f : Config := fun i => ![2 * ((i.val % 5 : ℕ) : ℝ) + 1,
    2 * ((i.val / 5 : ℕ) : ℝ) + 1]
  have h : good 10 1 f := by
    constructor
    · intro i k
      have hx : ((i.val % 5 : ℕ) : ℝ) ≤ 4 := by exact_mod_cast (show i.val % 5 ≤ 4 by omega)
      have hy : ((i.val / 5 : ℕ) : ℝ) ≤ 4 := by exact_mod_cast (show i.val / 5 ≤ 4 by omega)
      fin_cases k <;> simp [f] <;> linarith
    · intro i j hij
      have hne : i.val ≠ j.val := fun e => hij (Fin.ext e)
      have he : i.val % 5 ≠ j.val % 5 ∨ i.val / 5 ≠ j.val / 5 := by omega
      have aux {a b : ℕ} (hab : a ≠ b) :
          (1:ℝ) + 1 ≤ |(2 * (a:ℝ) + 1) - (2 * (b:ℝ) + 1)| := by
        rcases lt_or_gt_of_ne hab with h | h
        · have h' : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast h
          linarith [neg_le_abs ((2 * (a:ℝ) + 1) - (2 * (b:ℝ) + 1))]
        · have h' : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast h
          linarith [le_abs_self ((2 * (a:ℝ) + 1) - (2 * (b:ℝ) + 1))]
      have hcoord (k : Fin 2) := PiLp.dist_apply_le (pt (f i)) (pt (f j)) k
      simp only [Real.dist_eq] at hcoord
      rcases he with he | he
      · exact (aux he).trans (hcoord 0)
      · exact (aux he).trans (hcoord 1)
  have hh := scale h (show (0:ℝ) < 1/10 by norm_num)
  norm_num at hh
  exact ⟨_, hh⟩

abbrev Params := ℝ × Config

lemma all_closed {X T : Type} [TopologicalSpace X] {p : X → T → Prop}
    (h : ∀ i, IsClosed {x | p x i}) : IsClosed {x | ∀ i, p x i} := by
  rw [Set.ofPred_forall]
  exact isClosed_iInter h

lemma and_closed {X : Type} [TopologicalSpace X] {p q : X → Prop}
    (hp : IsClosed {x | p x}) (hq : IsClosed {x | q x}) :
    IsClosed {x | p x ∧ q x} := hp.inter hq

lemma good_closed : IsClosed {z : Params | good 1 z.1 z.2} := by
  unfold good
  apply and_closed
  · apply all_closed
    intro i
    apply all_closed
    intro k
    apply and_closed <;> apply isClosed_le <;> fun_prop
  · apply all_closed
    intro i
    apply all_closed
    intro j
    by_cases e : i = j
    · simp [e]
    simp only [e, ne_eq, not_false_eq_true, true_implies]
    unfold pt
    apply isClosed_le <;> fun_prop

def Best (r : ℝ) : Prop :=
  1/10 ≤ r ∧ r ≤ 1/2 ∧ (∃ f, good 1 r f) ∧ ∀ t f, good 1 t f → t ≤ r

lemma exists_best : ∃ r, Best r := by
  let D := Set.Icc (0 : Params) ((1/2 : ℝ), fun _ _ => (1 : ℝ)) ∩
    {z : Params | good 1 z.1 z.2}
  have mem {t : ℝ} {f : Config} (h : good 1 t f) (ht : 0 ≤ t) : (t,f) ∈ D := by
    have hu : t ≤ 1/2 := by linarith [h.1 0 0]
    exact ⟨⟨⟨ht, fun i k => ht.trans (h.1 i k).1⟩,
      ⟨hu, fun i k => show f i k ≤ 1 by linarith [h.1 i k]⟩⟩, h⟩
  obtain ⟨g,hg⟩ := witness
  have hm := mem hg (by norm_num)
  have hd : IsCompact D := isCompact_Icc.inter_right good_closed
  obtain ⟨⟨r,f⟩,h,hmx⟩ := hd.exists_isMaxOn ⟨_,hm⟩ continuous_fst.continuousOn
  have hr : 1/10 ≤ r := hmx hm
  refine ⟨r, hr, h.1.2.1, ⟨f,h.2⟩, ?_⟩
  intro t a ha
  by_cases ht : 0 ≤ t
  · exact hmx (mem ha ht)
  · linarith

/- 整点图的顶点在 [0,m]² 中，边由整数平方差之和判定。 -/
abbrev Label (m : ℕ) := I → Fin 2 → Fin (m+1)

def test (m a : ℕ) : Prop :=
  ∃ g : Label m, (∀ i k, a ≤ (g i k).val ∧ (g i k).val + a ≤ m) ∧
    ∀ i j, i ≠ j → ((a:ℤ) + a)^2 ≤
      (((g i 0).val:ℤ) - (g j 0).val)^2 + (((g i 1).val:ℤ) - (g j 1).val)^2

instance testDecidable (m a : ℕ) : Decidable (test m a) := by
  unfold test
  infer_instance

noncomputable def readGrid {m : ℕ} (g : Label m) : Config :=
  fun i k => (g i k).val

lemma test_iff (m a : ℕ) : test m a ↔ ∃ g : Label m, good m a (readGrid g) := by
  have sep (p q : E) : (a:ℝ) + a ≤ dist p q ↔
      ((a:ℝ) + a)^2 ≤ (p 0 - q 0)^2 + (p 1 - q 1)^2 := by
    rw [← d2, sq_le_sq₀ (by positivity) dist_nonneg]
  unfold test good
  simp_rw [sep]
  change _ ↔ ∃ g : Label m, (∀ i k, (a:ℝ) ≤ (g i k).val ∧
    ((g i k).val:ℝ) + a ≤ m) ∧ ∀ i j, i ≠ j → ((a:ℝ) + a)^2 ≤
      (((g i 0).val:ℝ) - (g j 0).val)^2 + (((g i 1).val:ℝ) - (g j 1).val)^2
  norm_cast

lemma round_down {m a : ℕ} {t : ℝ} {f : Config}
    (h : good m t f) (ha : (a:ℝ) + 2 ≤ t) : test m a := by
  have ht : 0 ≤ t := by linarith [Nat.cast_nonneg (α := ℝ) a]
  have hlo (i : I) (k : Fin 2) := Nat.floor_le (ht.trans (h.1 i k).1)
  have hhi (i : I) (k : Fin 2) := Nat.lt_floor_add_one (f i k)
  have hi (i : I) (k : Fin 2) : ⌊f i k⌋₊ ≤ m := by
    apply Nat.cast_le (α := ℝ) |>.mp
    linarith [hlo i k, h.1 i k]
  let g : Label m := fun i k => ⟨_, Nat.lt_succ_of_le (hi i k)⟩
  have err (i : I) (k : Fin 2) :
      (f i k - readGrid g i k)^2 ≤ 1 := by
    change (f i k - (⌊f i k⌋₊:ℝ))^2 ≤ 1
    nlinarith [hlo i k, hhi i k]
  have close (i : I) : dist (pt (f i)) (pt (readGrid g i)) ≤ 2 := by
    have hh : dist (pt (f i)) (pt (readGrid g i)) ^ 2 ≤ 2 := by
      rw [d2]
      exact (add_le_add (err i 0) (err i 1)).trans (by norm_num)
    nlinarith
  apply (test_iff m a).mpr
  refine ⟨g, ?_, ?_⟩
  · intro i k
    change (a:ℝ) ≤ (⌊f i k⌋₊:ℝ) ∧ (⌊f i k⌋₊:ℝ) + a ≤ m
    constructor <;> linarith [h.1 i k, hlo i k, hhi i k]
  · intro i j hij
    have hj := close j
    rw [dist_comm] at hj
    linarith only [ha, close i, hj, h.2 i j hij,
      dist_triangle4 (pt (f i)) (pt (readGrid g i)) (pt (readGrid g j)) (pt (f j))]

lemma yes {r : ℝ} (h : Best r) {m a : ℕ} (hm : 0 < (m:ℝ)) (ht : test m a) :
    (a:ℝ) ≤ (m:ℝ)*r := by
  obtain ⟨g,hg⟩ := (test_iff m a).mp ht
  have hs := scale hg (inv_pos.mpr hm)
  rw [inv_mul_cancel₀ hm.ne'] at hs
  exact (inv_mul_le_iff₀ hm).mp (h.2.2.2 _ _ hs)

lemma no {r : ℝ} (h : Best r) {m a : ℕ} (hm : 0 < (m:ℝ)) (ht : ¬test m a) :
    (m:ℝ)*r < (a:ℝ) + 2 := by
  obtain ⟨f,hf⟩ := h.2.2.1
  have hs := scale hf hm
  rw [mul_one] at hs
  exact lt_of_not_ge fun hh => ht (round_down hs hh)

/- 每次将网格加密一倍，先试较大的增量。 -/
def mesh (n : ℕ) : ℕ := 10 * 2^n

def digit (n b : ℕ) : ℕ :=
  if test (mesh (n+1)) (2*b+4) then 4 else
  if test (mesh (n+1)) (2*b+2) then 2 else 0

def prefixNum : ℕ → ℕ
  | 0 => 1
  | n+1 => 2 * prefixNum n + digit n (prefixNum n)

lemma mesh_pos (n : ℕ) : 0 < (mesh n : ℝ) := by
  unfold mesh
  positivity

lemma mesh_next (n : ℕ) : (mesh (n+1):ℝ) = 2 * (mesh n:ℝ) := by
  unfold mesh
  push_cast
  rw [pow_succ]
  ring

lemma bounds {r : ℝ} (h : Best r) (n : ℕ) :
    (prefixNum n:ℝ) ≤ (mesh n:ℝ) * r ∧ (mesh n:ℝ) * r ≤ (prefixNum n:ℝ) + 4 := by
  induction n with
  | zero =>
    norm_num [prefixNum, mesh]
    constructor <;> linarith [h.1, h.2.1]
  | succ n ih =>
    have he : (mesh (n+1):ℝ) * r = 2 * ((mesh n:ℝ) * r) := by rw [mesh_next, mul_assoc]
    rw [prefixNum]
    unfold digit
    have hm := mesh_pos (n+1)
    split
    next hp =>
      have hu := yes h hm hp
      push_cast at hu ⊢
      constructor <;> linarith
    next hp =>
      have hu := no h hm hp
      push_cast at hu
      split
      next hq =>
        have hl := yes h hm hq
        push_cast at hl ⊢
        constructor <;> linarith
      next hq =>
        have hl := no h hm hq
        push_cast at hl ⊢
        constructor <;> linarith

noncomputable def term (n : ℕ) : ℝ := (digit n (prefixNum n) : ℝ) / mesh (n+1)

lemma partial_sum (n : ℕ) :
    (1:ℝ)/10 + ∑ i ∈ Finset.range n, term i = (prefixNum n:ℝ) / mesh n := by
  induction n with
  | zero => norm_num [prefixNum, mesh]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih, term, prefixNum, mesh_next]
    push_cast
    have hm := mesh_pos n
    field_simp

lemma error_bound {r : ℝ} (h : Best r) (n : ℕ) :
    r - 1/10 - 4/(mesh n:ℝ) ≤ ∑ i ∈ Finset.range n, term i ∧
    ∑ i ∈ Finset.range n, term i ≤ r - 1/10 := by
  obtain ⟨hl,hu⟩ := bounds h n
  have hm := mesh_pos n
  have hlo : (prefixNum n:ℝ) / mesh n ≤ r :=
    (div_le_iff₀ hm).mpr (by linarith)
  have hhi : r ≤ ((prefixNum n:ℝ) + 4) / mesh n :=
    (le_div_iff₀ hm).mpr (by linarith)
  rw [add_div] at hhi
  constructor <;> linarith [partial_sum n]

lemma sum_value {r : ℝ} (h : Best r) : 1/10 + ∑' n : ℕ, term n = r := by
  have hn (n : ℕ) : 0 ≤ term n := by unfold term; positivity
  have h0 : Filter.Tendsto (fun n => 4/(mesh n:ℝ)) Filter.atTop (nhds 0) := by
    have hp : Filter.Tendsto (fun n : ℕ => ((1:ℝ)/2)^n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have he (n : ℕ) : 4/(mesh n:ℝ) = 4/10 * ((1:ℝ)/2)^n := by
      unfold mesh
      push_cast
      rw [div_pow, one_pow]
      ring
    simp_rw [he]
    simpa using hp.const_mul (4/10)
  have hl : Filter.Tendsto (fun n => r - 1/10 - 4/(mesh n:ℝ))
      Filter.atTop (nhds (r - 1/10)) := by
    simpa using (tendsto_const_nhds (x := r - 1/10)).sub h0
  have hs : HasSum term (r - 1/10) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg hn]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
      (fun n => (error_bound h n).1) (fun n => (error_bound h n).2)
  rw [hs.tsum_eq]
  ring

lemma optimum :
    IsLeast {x : ℝ | Nonempty (SquarePacking.Packing 21 SquarePacking.UnitCircle
      (SquarePacking.Square x))} ((1/10 + ∑' n : ℕ, term n)⁻¹) := by
  obtain ⟨r,h⟩ := exists_best
  have hr : 0 < r := by linarith [h.1]
  rw [sum_value h]
  constructor
  · obtain ⟨f,hf⟩ := h.2.2.1
    have hs := scale hf (inv_pos.mpr hr)
    rw [mul_one, inv_mul_cancel₀ hr.ne'] at hs
    exact to_packing hs
  · rintro s ⟨p⟩
    obtain ⟨hs,f,hf⟩ := from_packing p
    have ht := scale hf (inv_pos.mpr hs)
    rw [inv_mul_cancel₀ hs.ne', mul_one] at ht
    exact (inv_le_comm₀ hr hs).mpr (h.2.2.2 _ _ ht)

end DiscDigits

/-- 各项仅需整数运算。设 b₀ = 1，第 n 轮在边长 10·2^(n+1) 的整点图中
依次测试 2bₙ+4 和 2bₙ+2 两个阈值，取相应增量 dₙ 为 4、2 或 0，
令 bₙ₊₁ = 2bₙ + dₙ。分母中级数的前 N 项误差不超过 4/(10·2^N)。 -/
noncomputable def OMA.answer : ℝ :=
  (1/10 + ∑' n : ℕ, DiscDigits.term n)⁻¹

theorem OMA.solution : SquarePacking.least_twenty_one_circle_packing_in_square.answer = OMA.answer → type_of% @SquarePacking.least_twenty_one_circle_packing_in_square := by
  intro h
  rw [h]
  exact DiscDigits.optimum
