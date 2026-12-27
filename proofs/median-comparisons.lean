import OMAStatements.S_median_comparisons

/-!
中位数比较次数的下界。二元标记、正关联及失衡惩罚的思路受
Qin 和 Sun 的 Improved Worst-Case Comparison Bounds for Deterministic Median
Selection（https://arxiv.org/abs/2612.41261）启发。

这里直接对比较树归纳。每个节点保留可行输入 P、尚未比较的键 F 和标记上的
非负权重 μ。正权重标记允许把低组排在高组之前，并保持两组内部的次序。
使用未归一化的熵分数 sc，归纳命题 Budget 对所有偏移量 b 同时成立。
两个已比较的键用 FKG 控制标记不同的概率，单步代价至多 0.347。
首次比较时用三组显式权重之一更新 μ，分支偏移量让失衡惩罚中的交叉项抵消，
从而为每个新键多计 0.006。叶节点用与中位数分割的距离估计剩余分数。
-/

open OMA.S_median_comparisons Finset Real
noncomputable section
namespace MedianBound

variable {n : ℕ}
abbrev Word (n : ℕ) := Fin n → Bool
abbrev Keys (n : ℕ) := Fin n → ℕ
abbrev Law (n : ℕ) := Word n → ℝ

def bit (b : Bool) : ℝ := if b then 1 else 0
def signB (b : Bool) : ℝ := 2 * bit b - 1
def pen (y b : ℝ) := (y^2 + (y-b)^2) / 100000
def sc (u z : ℝ) := u * (1 - log u + z)

lemma splitSc (u z r k z' : ℝ) (hr : 0 < r) (hk : 0 ≤ k) :
    r * sc (u * (k / r)) z' =
    k * sc u z + u * (k * (z' - z + - log (k / r))) := by
  by_cases hu : u = 0
  · simp [sc, hu]
  rcases hk.eq_or_lt with h|h
  · simp [sc, ← h]
  unfold sc
  rw [log_mul hu (div_pos h hr).ne']
  field_simp
  ring


-- 每个分支的权重、偏移量和两个标记上的密度乘子。
structure Trial where
  r : ℝ
  d : ℝ
  k : Bool → Bool → ℝ

def Trial.cost (a : Trial) (y b : ℝ) (x z : Bool) :=
  a.k x z * (log (a.k x z / a.r) + pen (y + signB z) (b + a.d) - pen y b)

def Trial.pairCost (a : Trial) (y b : ℝ) (x : Bool) :=
  a.cost y b x false + a.cost y b x true

structure PairOK (a c : Trial) (b : ℝ) : Prop where
  ha : 0 < a.r
  hc : 0 < c.r
  total : a.r + c.r ≤ 1
  an : ∀ x z, 0 ≤ a.k x z
  cn : ∀ x z, 0 ≤ c.k x z
  az : a.k true false = 0
  cz : c.k false true = 0
  mass : ∀ x, a.k x false + a.k x true + c.k x false + c.k x true = 2
  cost : ∀ y x, a.pairCost y b x + c.pairCost y b x ≤ 0.668

def table (a b c d : ℝ) (x z : Bool) :=
  if x then (if z then d else c) else (if z then b else a)

set_option maxHeartbeats 1200000 in
lemma freshTrials (b : ℝ) : ∃ a c, PairOK a c b := by
  have h43 : log (4 / 3) ≤ 0.288 := by
    rw [log_div (by norm_num) (by norm_num), show (4:ℝ) = 2*2 by norm_num,
      log_mul (by norm_num) (by norm_num)]
    linarith [log_two_lt_d9, log_three_gt_d9]
  have h32 : log (3 / 2) ≤ 0.406 := by
    rw [log_div (by norm_num) (by norm_num)]
    linarith [log_two_gt_d9, log_three_lt_d9]
  have h85 : log (8 / 5) ≤ 0.6 := by
    linarith [log_le_sub_one_of_pos (show 0 < (8:ℝ)/5 by norm_num)]
  by_cases h : b ≤ -6000
  · refine ⟨⟨5/8, -6/11, table (5/8) 1 0 (15/16)⟩,
        ⟨3/8, 26/11, table (3/8) 0 (1/2) (9/16)⟩, ?_⟩
    constructor
    all_goals try norm_num [table] <;> done
    · intro y x
      cases x <;> norm_num [Trial.pairCost, Trial.cost, table, signB, bit, pen] <;>
        linarith
  by_cases g : 6000 ≤ b
  · refine ⟨⟨3/8, -26/11, table (9/16) (1/2) 0 (3/8)⟩,
        ⟨5/8, 6/11, table (15/16) 0 1 (5/8)⟩, ?_⟩
    constructor
    all_goals try norm_num [table] <;> done
    · intro y x
      cases x <;> norm_num [Trial.pairCost, Trial.cost, table, signB, bit, pen] <;>
        linarith
  refine ⟨⟨1/2, -2, table (2/3) (2/3) 0 (2/3)⟩,
      ⟨1/2, 2, table (2/3) 0 (2/3) (2/3)⟩, ?_⟩
  constructor
  all_goals try norm_num [table] <;> done
  · intro y x
    cases x <;> norm_num [Trial.pairCost, Trial.cost, table, signB, bit, pen] <;>
      linarith

def Trial.val (a : Trial) (y b u w : ℝ) (x z : Bool) :=
  a.r * sc (u * (a.k x z / a.r)) (w + 0.334 - pen (y + signB z) (b + a.d))

lemma val_eq (a : Trial) (y b u w : ℝ) (x z : Bool) (hr : 0 < a.r) (hk : 0 ≤ a.k x z) :
    a.val y b u w x z = a.k x z * (sc u (w - pen y b) + u * 0.334) -
      u * a.cost y b x z := by
  unfold Trial.val Trial.cost
  rw [splitSc u (w - pen y b) _ _ _ hr hk]
  ring

set_option maxHeartbeats 1200000 in
lemma pairGain {a c : Trial} {b : ℝ} (h : PairOK a c b) (y u w : ℝ) (hu : 0 ≤ u) (x : Bool) :
    2 * sc u (w - pen y b) ≤
      (a.val y b u w x false + c.val y b u w x false) +
      (a.val y b u w x true + c.val y b u w x true) := by
  rw [val_eq a _ _ _ _ _ _ h.ha (h.an _ _), val_eq c _ _ _ _ _ _ h.hc (h.cn _ _),
    val_eq a _ _ _ _ _ _ h.ha (h.an _ _), val_eq c _ _ _ _ _ _ h.hc (h.cn _ _)]
  have hc := mul_le_mul_of_nonneg_left (h.cost y x) hu
  unfold Trial.pairCost at hc
  linarith only [hc, congrArg (fun t : ℝ => t * (sc u (w - pen y b) + u * 0.334)) (h.mass x)]

def SM (μ : Law n) : Prop :=
  (0 ≤ μ) ∧ ∀ a b, μ a * μ b ≤ μ (a ⊓ b) * μ (a ⊔ b)

def rt (s : ℝ) := exp (s - s^2/2) / 2
def tie (x z : Bool) := table (1/2) 1 0 (1/2) x z

lemma rtpos (s) : 0 < rt s := by unfold rt; positivity
lemma rtsum (s) : rt s + rt (-s) ≤ 1 := by
  unfold rt
  rw [neg_sq, exp_sub, exp_sub]
  have h := cosh_le_exp_half_sq s
  rw [cosh_eq] at h
  have he := exp_pos (s^2 / 2)
  field_simp
  linarith

set_option maxHeartbeats 1200000 in
lemma tie_gain (u z s : ℝ) (hu : 0 ≤ u) (x y : Bool) :
    sc u z + u * ((0.347 - s^2/2) + s*(bit y - bit x) -
        0.694*(bit x + bit y - 2*(bit x * bit y))) ≤
      rt s * sc (u * (tie x y / rt s)) (z + 0.347) +
      rt (-s) * sc (u * (tie y x / rt (-s))) (z + 0.347) := by
  have ht (v w : Bool) : 0 ≤ tie v w := by cases v <;> cases w <;> norm_num [tie,table]
  rw [splitSc u z _ _ _ (rtpos _) (ht _ _), splitSc u z _ _ _ (rtpos _) (ht _ _)]
  have hl (v : ℝ) : log (rt v) = v - v^2/2 - log 2 := by
    rw [rt, log_div (exp_pos _).ne' (by norm_num), log_exp]
  have h2 (v : ℝ) : log (2⁻¹ / rt v) = -log 2 - log (rt v) := by
    rw [log_div (by norm_num) (rtpos _).ne']; simp
  have hm := mul_le_mul_of_nonneg_left (show log 2 ≤ 0.694 by linarith [log_two_lt_d9]) hu
  cases x <;> cases y <;> simp [bit, tie, table, h2, hl] <;> (try simp only [← one_div]) <;> linarith only [hm]

def tilt (μ : Law n) (i j : Fin n) (s : ℝ) : Law n :=
  fun x => μ x * (tie (x i) (x j) / rt s)

lemma bitMono (i : Fin n) : Monotone (fun x : Word n => bit (x i)) := by
  intro a b hab
  have h := hab i
  dsimp
  cases ha : a i <;> cases hb : b i <;> simp [ha,hb,bit] at h ⊢
  exact absurd h (show ¬ (true : Bool) ≤ false by decide)

set_option maxHeartbeats 1200000 in
lemma active_gain (μ : Law n) (hμ : SM μ) (i j : Fin n) (w : Word n → ℝ)
    (hM : 0 < ∑ x, μ x) :
    ∃ s, (∑ x, sc (μ x) (w x)) ≤
      rt s * (∑ x, sc (tilt μ i j s x) (w x + 0.347)) +
      rt (-s) * (∑ x, sc (tilt μ j i (-s) x) (w x + 0.347)) := by
  let M := ∑ x, μ x
  let P := ∑ x, μ x * bit (x i)
  let Q := ∑ x, μ x * bit (x j)
  let D := ∑ x, μ x * (bit (x i) * bit (x j))
  have hbit (k : Fin n) : 0 ≤ (fun x : Word n => bit (x k)) := by
    intro x; simp [bit]; split <;> norm_num
  have hf : P*Q ≤ M*D := fkg _ _ μ hμ.1 (hbit i) (hbit j) (bitMono i) (bitMono j) hμ.2
  let s := (Q - P) / M
  have hcost : 0 ≤ M*(0.347 - s^2/2) + s*(Q-P) - 0.694*(P+Q-2*D) := by
    have hp : 0 < M := hM
    dsimp only [s]
    field_simp
    nlinarith only [hf, sq_nonneg (P+Q-M), sq_nonneg (Q-P)]
  refine ⟨s, ?_⟩
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine le_trans ?_ (sum_le_sum (s := univ) (fun x _ => tie_gain (μ x) (w x) s (hμ.1 x) (x i) (x j)))
  rw [sum_add_distrib]
  apply le_add_of_nonneg_right
  refine hcost.trans (le_of_eq ?_)
  dsimp only [M,P,Q,D]
  simp only [sum_mul, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  ring


-- 将一个键的二元标记翻转。
def flipAt (i : Fin n) (x : Word n) : Word n :=
  fun j => if j = i then !(x j) else x j

@[simp] lemma flip_same (x : Word n) (i : Fin n) : flipAt i x i = !(x i) := by simp [flipAt]
@[simp] lemma flip_ne (x : Word n) {i j : Fin n} (h : j ≠ i) : flipAt i x j = x j := by
  simp [flipAt,h]

lemma flipSum (j : Fin n) (f : Word n → ℝ) :
    ∑ x, f (flipAt j x) = ∑ x, f x := by
  have h : Function.Involutive (flipAt j) := by
    intro x; funext i; by_cases e : i = j <;> simp [flipAt,e]
  exact Equiv.sum_comp (h.toPerm) f

def biased (μ : Law n) (i j : Fin n) (a : Trial) : Law n :=
  fun x => μ x * (a.k (x i) (x j) / a.r)

set_option maxHeartbeats 1200000 in
lemma adjust_sm {μ : Law n} (hμ : SM μ) (i j : Fin n) (a : Trial)
    (hr : 0 < a.r) (hk : ∀ x z, 0 ≤ a.k x z)
    (hz : a.k true false = 0 ∨ a.k false true = 0) : SM (biased μ i j a) := by
  have hn (x y) := div_nonneg (hk x y) hr.le
  refine ⟨fun x => mul_nonneg (hμ.1 x) (hn _ _), ?_⟩
  intro x y
  unfold biased
  rw [mul_mul_mul_comm, mul_mul_mul_comm (μ (x ⊓ y))]
  refine mul_le_mul (hμ.2 x y) ?_ (mul_nonneg (hn _ _) (hn _ _))
    (mul_nonneg (hμ.1 _) (hμ.1 _))
  simp only [Pi.inf_apply, Pi.sup_apply]
  generalize x i = u, x j = v, y i = w, y j = z
  cases u <;> cases v <;> cases w <;> cases z <;>
    first | exact le_rfl | exact le_of_eq (mul_comm _ _) |
      (rcases hz with hz|hz <;> simp [hz] <;> exact mul_nonneg (hn _ _) (hn _ _))

abbrev Pool (n : ℕ) := Keys n → Prop
def reorder (v : Keys n) (x : Word n) : Keys n :=
  fun i => if x i then v i + (∑ j, v j) + 1 else v i

lemma re_lt {v : Keys n} {x : Word n} {i j : Fin n} (hi : x i = false) (hj : x j = true) :
    reorder v x i < reorder v x j := by
  have h := single_le_sum (f := v) (fun _ _ => Nat.zero_le _) (mem_univ i)
  simp only [reorder,hi,hj,Bool.false_eq_true,↓reduceIte]
  omega

lemma re_same {v : Keys n} {x : Word n} {i j : Fin n} (h : x i = x j) :
    reorder v x i < reorder v x j ↔ v i < v j := by
  cases hj : x j <;> simp [reorder,h,hj]

lemma re_inj {v : Keys n} (hv : Function.Injective v) (x : Word n) :
    Function.Injective (reorder v x) := by
  intro i j h
  cases hi : x i <;> cases hj : x j
  · apply hv; simpa [reorder,hi,hj] using h
  · exact ((re_lt (v:=v) hi hj).ne h).elim
  · exact ((re_lt (v:=v) hj hi).ne h.symm).elim
  · apply hv; simpa [reorder,hi,hj] using h

def Allowed (P : Pool n) (x : Word n) := ∀ v, P v → P (reorder v x)
def side (P : Pool n) (i j : Fin n) : Pool n := fun v => P v ∧ v i < v j
def single (k : Fin n) (b : Bool) : Word n := fun i => if i = k then b else !b

lemma allow_side {P : Pool n} {i j : Fin n} {x : Word n} (hx : Allowed P x)
    (h : x i = true → x j = true) : Allowed (side P i j) x := by
  rintro v ⟨hv,hv'⟩
  refine ⟨hx v hv, ?_⟩
  cases hi : x i <;> cases hj : x j
  · exact (re_same (hi.trans hj.symm)).mpr hv'
  · exact re_lt hi hj
  · simp [h hi] at hj
  · exact (re_same (hi.trans hj.symm)).mpr hv'

structure State (P : Pool n) (F : Finset (Fin n)) (μ : Law n) : Prop where
  inj : ∀ v, P v → Function.Injective v
  ex : ∃ v, P v
  sm : SM μ
  ok : ∀ x, μ x ≠ 0 → Allowed P x
  free : ∀ k ∈ F, ∀ b, Allowed P (single k b)
  inv : ∀ k ∈ F, ∀ x, μ (flipAt k x) = μ x

variable {P : Pool n} {F : Finset (Fin n)} {μ : Law n} {i j : Fin n}

lemma State.move (H : State P F μ) (hi : i ∉ F) (hj : j ∉ F)
    (he : ∃ v, side P i j v) (a : Trial) (hr : 0 < a.r)
    (hk : ∀ x z, 0 ≤ a.k x z) (hz : a.k true false = 0) :
    State (side P i j) F (biased μ i j a) := by
  refine ⟨fun v hv => H.inj v hv.1, he, adjust_sm H.sm i j a hr hk (.inl hz), ?_, ?_, ?_⟩
  · intro x hx
    apply allow_side (H.ok x (left_ne_zero_of_mul hx))
    intro e
    cases g : x j
    · simp [biased, e, g, hz] at hx
    · rfl
  · intro k h b
    apply allow_side (H.free k h b)
    simp [single, show i ≠ k by rintro rfl; contradiction, show j ≠ k by rintro rfl; contradiction]
  · intro k h x
    simp [biased, H.inv k h x, show i ≠ k by rintro rfl; contradiction,
      show j ≠ k by rintro rfl; contradiction]


def bal (F : Finset (Fin n)) (x : Word n) :=
  ∑ k, if k ∈ F then 0 else signB (x k)

lemma bal_flip (hj : j ∈ F) (x : Word n) : bal F (flipAt j x) = bal F x := by
  apply sum_congr rfl
  intro k _
  by_cases e : k = j
  · simp [e,hj]
  · simp [e]

lemma bal_erase (hj : j ∈ F) (x : Word n) :
    bal (F.erase j) x = bal F x + signB (x j) := by
  unfold bal
  conv_rhs => rhs; rw [← sum_ite_eq' univ j (fun k => signB (x k)) |>.trans (if_pos (mem_univ j))]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  by_cases e : k = j
  · simp [e,hj]
  · simp [e]

def score (F : Finset (Fin n)) (μ : Law n) (b z : ℝ) :=
  ∑ x, sc (μ x) (z - pen (bal F x) b)

lemma mono_score (hμ : SM μ) (F : Finset (Fin n)) (b : ℝ) {z z' : ℝ} (h : z ≤ z') :
    score F μ b z ≤ score F μ b z' := by
  apply sum_le_sum
  intro x _
  exact mul_le_mul_of_nonneg_left (by linarith) (hμ.1 x)

lemma paired (j : Fin n) (f g : Word n → ℝ)
    (h : ∀ x, 2 * f x ≤ g x + g (flipAt j x)) : (∑ x, f x) ≤ ∑ x, g x := by
  have he := sum_le_sum (s := univ) (fun x _ => h x)
  rw [← mul_sum, sum_add_distrib, flipSum] at he
  linarith

lemma State.drop (H : State P F μ) (j : Fin n) : State P (F.erase j) μ where
  inj := H.inj
  ex := H.ex
  sm := H.sm
  ok := H.ok
  free k h := H.free k (mem_of_mem_erase h)
  inv k h := H.inv k (mem_of_mem_erase h)

set_option maxHeartbeats 1200000 in
lemma first_gain (H : State P F μ) (hj : j ∈ F) (b z : ℝ) :
    score F μ b z ≤ score (F.erase j) μ b (z + 0.00002) := by
  apply paired j
  intro x
  rw [H.inv j hj, bal_erase hj, bal_erase hj, bal_flip hj, flip_same]
  cases h : x j <;> simp [sc,pen,signB,bit] <;> exact le_of_eq (by ring)

set_option maxHeartbeats 1200000 in
lemma fresh_gain (H : State P F μ) (hj : j ∈ F) (hij : i ≠ j)
    (b z : ℝ) {a c : Trial} (h : PairOK a c b) :
    score F μ b z ≤
      a.r * score (F.erase j) (biased μ i j a) (b + a.d) (z + 0.334) +
      c.r * score (F.erase j) (biased μ i j c) (b + c.d) (z + 0.334) := by
  unfold score
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply paired j
  intro x
  simp only [biased,H.inv j hj,bal_erase hj,bal_flip hj,flip_same,flip_ne x hij]
  have hp := pairGain h (bal F x) (μ x) z (H.sm.1 x) (x i)
  unfold Trial.val at hp
  cases hz : x j
  · exact hp
  · rw [add_comm (_ + _) (_ + _)]
    exact hp

def Budget (P : Pool n) (z : ℝ) : Prop :=
  ∀ F μ b, State P F μ → score F μ b (z + 0.006 * F.card) ≤ 1

lemma Budget.weaken {z z' : ℝ} (H : Budget P z) (h : z' ≤ z) : Budget P z' := by
  intro F μ b hs
  exact (mono_score hs.sm F b (add_le_add_left h _)).trans (H F μ b hs)

lemma combine {r s x y : ℝ} (hr : 0 < r) (hs : 0 < s) (h : r + s ≤ 1)
    (hx : x ≤ 1) (hy : y ≤ 1) : r*x + s*y ≤ 1 := by
  nlinarith

set_option maxHeartbeats 1200000 in
lemma use_fresh (H : State P F μ) (hj : j ∈ F) (hi : i ∉ F)
    (e : ∃ v, side P i j v) (f : ∃ v, side P j i v) {z : ℝ}
    (A : Budget (side P i j) (z + 0.347)) (B : Budget (side P j i) (z + 0.347))
    (b : ℝ) :
    score F μ b (z + 0.006 * F.card + 0.0061) ≤ 1 := by
  have hij : i ≠ j := by rintro rfl; contradiction
  obtain ⟨a,c,h⟩ := freshTrials b
  have hi' : i ∉ F.erase j := fun h => hi (mem_of_mem_erase h)
  have ha := (H.drop j).move hi' (notMem_erase _ _) e a h.ha h.an h.az
  let d : Trial := ⟨c.r,c.d,fun x y => c.k y x⟩
  have hc : State (side P j i) (F.erase j) (biased μ i j c) :=
    (H.drop j).move (notMem_erase _ _) hi' f d h.hc (fun _ _ => h.cn _ _) h.cz
  have hcard : ((F.erase j).card : ℝ) + 1 = F.card := by
    exact_mod_cast card_erase_add_one hj
  have hl : z + 0.006 * F.card + 0.0061 + 0.334 ≤ z + 0.347 + 0.006 * (F.erase j).card := by
    linarith
  exact (fresh_gain H hj hij _ _ h).trans (combine h.ha h.hc h.total
    ((mono_score ha.sm _ _ hl).trans (A _ _ _ ha))
    ((mono_score hc.sm _ _ hl).trans (B _ _ _ hc)))


set_option maxHeartbeats 1200000 in
lemma compare_budget {z : ℝ} (e : ∃ v, side P i j v) (f : ∃ v, side P j i v)
    (A : Budget (side P i j) (z + 0.347)) (B : Budget (side P j i) (z + 0.347)) :
    Budget P z := by
  intro F μ b H
  by_cases hj : j ∈ F
  · by_cases hi : i ∈ F
    · have hij : i ≠ j := by
        obtain ⟨v,_,hv⟩ := e
        rintro rfl; exact lt_irrefl _ hv
      have hcard : ((F.erase i).card : ℝ) + 1 = F.card := by
        exact_mod_cast card_erase_add_one hi
      refine (first_gain H hi b _).trans ((mono_score H.sm _ _ ?_).trans
        (use_fresh (H.drop i) (mem_erase.mpr ⟨hij.symm,hj⟩) (notMem_erase _ _) e f A B b))
      linarith
    exact (mono_score H.sm _ _ (by linarith : z + 0.006 * F.card ≤ _ + (0.0061:ℝ))).trans
      (use_fresh H hj hi e f A B b)
  by_cases hi : i ∈ F
  · refine (mono_score H.sm _ _ ?_).trans (use_fresh H hi hj f e B A b)
    linarith
  by_cases hM : 0 < ∑ x, μ x
  · obtain ⟨s,hs⟩ := active_gain μ H.sm i j
      (fun x => z + 0.006 * F.card - pen (bal F x) b) hM
    have ht (v w : Bool) : 0 ≤ tie v w := by cases v <;> cases w <;> norm_num [tie,table]
    have ha : State (side P i j) F (tilt μ i j s) :=
      H.move hi hj e ⟨rt s,0,tie⟩ (rtpos s) ht rfl
    have hc : State (side P j i) F (tilt μ j i (-s)) :=
      H.move hj hi f ⟨rt (-s),0,tie⟩ (rtpos _) ht rfl
    simp_rw [show ∀ a : ℝ, z + 0.006 * F.card - a + 0.347 =
        z + 0.347 + 0.006 * F.card - a by intro a; ring] at hs
    exact hs.trans (combine (rtpos _) (rtpos _) (rtsum _) (A _ _ b ha) (B _ _ b hc))
  have hzero (x : Word n) : μ x = 0 :=
    le_antisymm ((single_le_sum (f := μ) (fun y _ => H.sm.1 y) (mem_univ x)).trans
      (le_of_not_gt hM)) (H.sm.1 x)
  simp [score,sc,hzero]

def smaller (v : Keys n) (a : Fin n) := univ.filter fun k => v k < v a

def Correct (P : Pool n) (t : CompTree n) :=
  ∀ v, P v → (smaller v (t.run v)).card = (n + 1) / 2 - 1

lemma leaf_order {a : Fin n} (C : Correct P (.leaf a)) {v : Keys n} (hv : P v)
    {x : Word n} (hx : Allowed P x) :
    smaller (reorder v x) a = smaller v a := by
  have he : (smaller (reorder v x) a).card = (smaller v a).card :=
    (C _ (hx _ hv)).trans (C _ hv).symm
  cases ha : x a
  · refine eq_of_subset_of_card_le ?_ he.ge
    intro k hk
    simp only [smaller,mem_filter,mem_univ,true_and] at hk ⊢
    cases h : x k
    · exact (re_same (h.trans ha.symm)).mp hk
    · exact ((re_lt (v:=v) ha h).not_ge hk.le).elim
  · symm
    refine eq_of_subset_of_card_le ?_ he.le
    intro k hk
    simp only [smaller,mem_filter,mem_univ,true_and] at hk ⊢
    cases h : x k
    · exact re_lt h ha
    · exact (re_same (h.trans ha.symm)).mpr hk

lemma leaf_empty {a : Fin n} (hn : 3 ≤ n) (H : State P F μ) (C : Correct P (.leaf a)) :
    F = ∅ := by
  obtain ⟨v,hv⟩ := H.ex
  refine eq_empty_iff_forall_notMem.mpr ?_
  intro k hk
  have e (t : Bool) := leaf_order C hv (H.free k hk t)
  by_cases h : k = a
  · subst k
    have hs : smaller (reorder v (single a false)) a = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro l hl
      have g := (mem_filter.mp hl).2
      by_cases hl' : l = a
      · simp [hl'] at g
      exact (re_lt (v:=v) (x:=single a false) (i:=a) (j:=l)
        (by simp [single]) (by simp [single,hl'])).not_ge g.le
    rw [e] at hs
    have hc : (smaller v a).card = (n+1)/2-1 := C _ hv
    rw [hs,card_empty] at hc
    omega
  have h0 : k ∈ smaller (reorder v (single k false)) a :=
    mem_filter.mpr ⟨mem_univ _, re_lt (by simp [single]) (by simp [single,Ne.symm h])⟩
  rw [e, ← e true] at h0
  exact (re_lt (v:=v) (x:=single k true) (i:=a) (j:=k)
    (by simp [single,Ne.symm h]) (by simp [single])).not_ge (mem_filter.mp h0).2.le


def target (v : Keys n) (a : Fin n) : Word n :=
  fun k => if v k < v a then false else true

def err (s t : Bool) : ℝ := if s = t then 0 else 1

lemma bal_target (v : Keys n) (a : Fin n) :
    bal ∅ (target v a) = n - 2 * ((smaller v a).card : ℝ) := by
  have h (k : Fin n) : signB (target v a k) = 1 - 2 * (if v k < v a then 1 else 0 : ℝ) := by
    by_cases hv : v k < v a <;> norm_num [target,hv,signB,bit]
  simp [bal,h,sum_sub_distrib,← sum_filter,smaller,mul_comm]

lemma err_count (x m : Word n) (h : x ≤ m ∨ m ≤ x) :
    2 * (∑ k, err (x k) (m k)) = bal ∅ m - bal ∅ x ∨
    2 * (∑ k, err (x k) (m k)) = bal ∅ x - bal ∅ m := by
  rcases h with h|h
  · left
    simp only [bal,notMem_empty,↓reduceIte,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    have hk := h k
    cases ha : x k <;> cases hb : m k <;> norm_num [ha,hb,signB,bit,err] at hk ⊢
    exact absurd hk (show ¬ (true : Bool) ≤ false by decide)
  · right
    simp only [bal,notMem_empty,↓reduceIte,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    have hk := h k
    cases ha : x k <;> cases hb : m k <;> norm_num [ha,hb,signB,bit,err] at hk ⊢
    exact absurd hk (show ¬ (true : Bool) ≤ false by decide)

lemma leaf_chain {a : Fin n} (C : Correct P (.leaf a)) {v : Keys n} (hv : P v)
    {x : Word n} (hx : Allowed P x) : x ≤ target v a ∨ target v a ≤ x := by
  have e := leaf_order C hv hx
  cases ha : x a
  · left
    intro k
    by_cases h : v k < v a
    · have g : k ∈ smaller v a := mem_filter.mpr ⟨mem_univ _,h⟩
      rw [← e] at g
      cases hk : x k
      · simp [target,h]
      · exact ((re_lt (v:=v) ha hk).not_ge (mem_filter.mp g).2.le).elim
    · simp [target,h]
  · right
    intro k
    cases hk : x k
    · have g : k ∈ smaller (reorder v x) a := mem_filter.mpr ⟨mem_univ _, re_lt hk ha⟩
      rw [e] at g
      simp [target,(mem_filter.mp g).2]
    · simp

lemma sc_exp (u z : ℝ) (hu : 0 ≤ u) : sc u z ≤ exp z := by
  rcases hu.eq_or_lt with hu|hu
  · rw [← hu]; simp [sc, (exp_pos z).le]
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (z - log u)) hu.le
  rw [exp_sub,exp_log hu,mul_div_cancel₀ _ hu.ne'] at h
  unfold sc
  linarith

lemma exp_small : exp (-10) ≤ 0.001 := by
  have hl : 10 * log 2 ≤ 10 := by linarith [log_two_lt_d9]
  have he := exp_le_exp.mpr (neg_le_neg hl)
  rw [exp_neg (10 * log 2), show (10:ℝ) * log 2 = (10:ℕ) * log 2 by norm_num,
    exp_nat_mul, exp_log (by norm_num)] at he
  norm_num at he ⊢
  linarith

set_option maxHeartbeats 1200000 in
lemma cube_sum (m : Word n) :
    (∑ x : Word n, exp (-0.001 * n - 10 * ∑ k, err (x k) (m k))) ≤ 1 := by
  let f (i : Fin n) (z : Bool) := exp (-10 * err z (m i))
  have h (i) : ∑ z, f i z ≤ exp (0.001) := by
    have hh := add_one_le_exp (0.001)
    have hg := exp_small
    cases e : m i <;> norm_num [f,e,err,Fintype.sum_bool] <;> linarith
  calc
    _ = exp (-0.001 * n) * ∏ i, ∑ z, f i z := by
      rw [Fintype.prod_sum, mul_sum]
      apply sum_congr rfl
      intro x _
      simp only [f,← exp_sum,← mul_sum,← exp_add]
      congr 1
      ring
    _ ≤ exp (-0.001 * n) * ∏ _i : Fin n, exp 0.001 := by
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      exact prod_le_prod (fun i _ => sum_nonneg fun z _ => (exp_pos _).le) (fun i _ => h i)
    _ = 1 := by
      rw [prod_const,card_univ,Fintype.card_fin,← exp_nat_mul,← exp_add]
      convert exp_zero using 2
      ring

def terminal (n : ℕ) : ℝ := -1000000 - 0.001 * n

set_option maxHeartbeats 1200000 in
lemma leaf_budget (hn : 3 ≤ n) {a : Fin n} (C : Correct P (.leaf a)) :
    Budget P (terminal n) := by
  intro F μ b H
  have hF := leaf_empty hn H C
  subst F
  obtain ⟨v,hv⟩ := H.ex
  have hm : (smaller v a).card = (n+1)/2-1 := C _ hv
  have hlo : (2:ℝ) * (smaller v a).card ≤ (n:ℝ) := by
    exact_mod_cast (show 2 * (smaller v a).card ≤ n by omega)
  have hhi : (n:ℝ) ≤ 2 * (smaller v a).card + 2 := by
    exact_mod_cast (show n ≤ 2 * (smaller v a).card + 2 by omega)
  refine le_trans ?_ (cube_sum (target v a))
  apply sum_le_sum
  intro x _
  by_cases hx : μ x = 0
  · simp [hx,sc,(exp_pos _).le]
  refine (sc_exp _ _ (H.sm.1 x)).trans (exp_le_exp.mpr ?_)
  have g := err_count _ _ (leaf_chain C hv (H.ok x hx))
  rw [bal_target] at g
  simp only [terminal,card_empty,Nat.cast_zero,mul_zero,add_zero,pen]
  rcases g with h|h <;> linarith only [h,hlo,hhi,sq_nonneg (bal ∅ x - b),
    sq_nonneg (bal ∅ x + 250000),sq_nonneg (bal ∅ x - 250000)]


set_option maxHeartbeats 1200000 in
lemma tree_budget (hn : 3 ≤ n) (t : CompTree n) (C : Correct P t) :
    Budget P (terminal n - 0.347 * t.depth) := by
  induction t generalizing P with
  | leaf a =>
    simpa [CompTree.depth] using leaf_budget hn C
  | cmp i j l r ihl ihr =>
    let z := terminal n - 0.347 * ((CompTree.cmp i j l r).depth : ℝ)
    have hl : z + 0.347 ≤ terminal n - 0.347 * l.depth := by
      simp only [z,CompTree.depth,Nat.cast_add,Nat.cast_one]
      have hg : (l.depth : ℝ) ≤ (max l.depth r.depth : ℕ) := by exact_mod_cast le_max_left _ _
      linarith
    have hr : z + 0.347 ≤ terminal n - 0.347 * r.depth := by
      simp only [z,CompTree.depth,Nat.cast_add,Nat.cast_one]
      have hg : (r.depth : ℝ) ≤ (max l.depth r.depth : ℕ) := by exact_mod_cast le_max_right _ _
      linarith
    change Budget P z
    have L (v) (hv : P v) (h : v i < v j) :
        (smaller v (l.run v)).card = (n + 1)/2-1 := by
      simpa [CompTree.run,h] using C v hv
    have R (v) (hv : P v) (h : ¬ v i < v j) :
        (smaller v (r.run v)).card = (n + 1)/2-1 := by
      simpa [CompTree.run,h] using C v hv
    by_cases e : ∃ v, side P i j v
    · by_cases f : ∃ v, side P j i v
      · exact compare_budget e f
          ((ihl (P := side P i j) (fun v hv => L v hv.1 hv.2)).weaken hl)
          ((ihr (P := side P j i) (fun v hv => R v hv.1 hv.2.not_gt)).weaken hr)
      intro F μ b H
      obtain ⟨v,_,hv⟩ := e
      have hne : i ≠ j := by rintro rfl; exact lt_irrefl _ hv
      have cl : Correct P l := by
        intro u hu
        exact L u hu (lt_of_le_of_ne (le_of_not_gt (fun h => f ⟨u,hu,h⟩))
          (fun h => hne (H.inj u hu h)))
      exact ((ihl cl).weaken (by linarith : z ≤ terminal n - 0.347 * l.depth)) F μ b H
    · have cr : Correct P r := fun v hv => R v hv (fun h => e ⟨v,hv,h⟩)
      exact (ihr cr).weaken (by linarith)

def uniform (n : ℕ) : Law n := fun _ => exp (-(n * log 2))

lemma start (n : ℕ) :
    State (fun v : Keys n => Function.Injective v) univ (uniform n) := by
  refine ⟨fun _ h => h, ⟨Fin.val,Fin.val_injective⟩,
    ⟨fun x => (exp_pos _).le,fun _ _ => le_rfl⟩,
    fun x _ _ hv => re_inj hv x, fun _ _ _ _ hv => re_inj hv _, fun _ _ _ => rfl⟩

lemma start_score (n : ℕ) (z : ℝ) :
    score univ (uniform n) 0 (z + 0.006 * (univ : Finset (Fin n)).card) =
    1 + n * log 2 + (z + 0.006 * n) := by
  have h : (Fintype.card (Word n) : ℝ) * exp (-(n * log 2)) = 1 := by
    rw [exp_neg,exp_nat_mul,exp_log (by norm_num)]
    simp [Word]
  simp only [score,sc,uniform,bal,mem_univ,↓reduceIte,sum_const_zero,pen,sub_zero,
    zero_pow (by decide : 2 ≠ 0),add_zero,zero_div,log_exp,sub_neg_eq_add,
    sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin]
  rw [← mul_assoc,h,one_mul]

lemma main_lower {t : CompTree n} (hn : 2000000000 ≤ n) (ht : FindsMedian t) :
    2.01 * (n : ℝ) ≤ t.depth := by
  have C : Correct (fun v => Function.Injective v) t := ht
  have h := tree_budget (by omega) t C _ _ 0 (start n)
  rw [start_score,terminal] at h
  have hn' : (2000000000:ℝ) ≤ n := by exact_mod_cast hn
  have he := mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) n)
  linarith

end MedianBound

theorem OMA.solution : type_of% @OMA.S_median_comparisons.main := by
  right
  exact ⟨2000000000, fun _ hn _ ht => MedianBound.main_lower hn ht⟩

