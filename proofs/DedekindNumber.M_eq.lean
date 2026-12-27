import FormalConjectures.Wikipedia.DedekindNumber

/-!
# Dedekind 数的有限矩阵公式

从二阶上三角全 1 矩阵开始，迭代取 Kronecker 平方的主子矩阵。
对所得矩阵 Z，答案为 Z² 的 Frobenius 范数的平方。
计算第 n+2 项只需构造到第 n 层，无需列出最后两层的指标。
-/

namespace CubeIncidence

/-- 有限的 0-1 方阵，行列共用同一个指标集。 -/
structure Table where
  Idx : Type
  fin : Fintype Idx
  z : Idx → Idx → Bool

instance (T : Table) : Fintype T.Idx := T.fin

def seed : Table where
  Idx := Bool
  fin := inferInstance
  z a b := decide (a ≤ b)

abbrev Table.Edge (T : Table) := {p : T.Idx × T.Idx // T.z p.1 p.2 = true}

/-- 在 Kronecker 平方中，只保留指标对应原矩阵中 1 的主子矩阵。 -/
def step (T : Table) : Table where
  Idx := T.Edge
  fin := inferInstance
  z p q := T.z p.val.1 q.val.1 && T.z p.val.2 q.val.2

/-- 普通矩阵平方的每个元素再平方求和。 -/
def energy (T : Table) : ℕ :=
  ∑ a : T.Idx, ∑ d : T.Idx,
    (∑ b : T.Idx, if T.z a b = true ∧ T.z b d = true then 1 else 0) ^ 2

end CubeIncidence

open CubeIncidence

def OMA.answer : ℕ → ℕ
  | 0 => 2
  | 1 => 3
  | n + 2 => energy (step^[n] seed)

namespace CubeIncidence

abbrev MapOn (n : ℕ) := {f : (Fin n → Bool) → Bool // Monotone f}

variable {n : ℕ}

def slice (f : MapOn (n + 1)) (b : Bool) : MapOn n :=
  ⟨fun x => f.val (Fin.cons b x), fun _ _ h =>
    f.property (Fin.cons_le_cons.mpr ⟨le_rfl, h⟩)⟩

theorem slice_order (f g : MapOn (n + 1)) :
    f ≤ g ↔ slice f false ≤ slice g false ∧ slice f true ≤ slice g true := by
  constructor
  · intro h
    exact ⟨fun x => h (Fin.cons false x), fun x => h (Fin.cons true x)⟩
  · rintro ⟨h₀, h₁⟩ x
    have h : ∀ b, slice f b ≤ slice g b := by
      rintro (_ | _)
      · exact h₀
      · exact h₁
    simpa only [slice, Fin.cons_self_tail] using h (x 0) (Fin.tail x)

abbrev PairOn (n : ℕ) := {p : MapOn n × MapOn n // p.1 ≤ p.2}

def glue (p : PairOn n) : MapOn (n + 1) :=
  ⟨fun x => if x 0 then p.val.2.val (Fin.tail x) else p.val.1.val (Fin.tail x), by
    intro x y h
    have ht : Fin.tail x ≤ Fin.tail y := fun i => h i.succ
    have h₀ := h 0
    cases hx : x 0 <;> cases hy : y 0 <;> simp only [hx, hy, Bool.false_eq_true, if_false, if_true] at *
    · exact p.val.1.property ht
    · exact le_trans (p.property (Fin.tail x)) (p.val.2.property ht)
    · exact False.elim ((by decide : ¬ (true ≤ false)) h₀)
    · exact p.val.2.property ht⟩

/-- 切开一个坐标，两个切片恰好构成有序对。 -/
def splitEquiv (n : ℕ) : MapOn (n + 1) ≃ PairOn n where
  toFun f := ⟨(slice f false, slice f true), fun x =>
    f.property (Fin.cons_le_cons.mpr ⟨by decide, le_rfl⟩)⟩
  invFun := glue
  left_inv f := by
    apply Subtype.ext
    funext x
    have hh : Fin.cons (x 0) (Fin.tail x) = x := Fin.cons_self_tail x
    cases hx : x 0 <;> rw [hx] at hh <;> simp [glue, slice, hx, hh]
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext <;> apply Subtype.ext <;> funext x <;> simp [slice, glue]

def Represents (T : Table) (n : ℕ) : Prop :=
  ∃ e : MapOn n ≃ T.Idx, ∀ f g, T.z (e f) (e g) = true ↔ f ≤ g

theorem seed_rep : Represents seed 0 := by
  let e : MapOn 0 ≃ Bool := {
    toFun := fun f => f.val (fun _ => false)
    invFun := fun b => ⟨fun _ => b, monotone_const⟩
    left_inv := by
      intro f
      apply Subtype.ext
      funext x
      exact congrArg f.val (Subsingleton.elim _ x)
    right_inv := fun _ => rfl }
  refine ⟨e, fun f g => ?_⟩
  change decide (e f ≤ e g) = true ↔ f ≤ g
  rw [decide_eq_true_eq]
  constructor
  · intro h x
    rw [Subsingleton.elim x (fun _ => false)]
    exact h
  · exact fun h => h _

theorem step_rep {T : Table} (h : Represents T n) : Represents (step T) (n + 1) := by
  obtain ⟨e, he⟩ := h
  let liftPair : PairOn n ≃ T.Edge :=
    Equiv.subtypeEquiv (e.prodCongr e) (fun p => (he p.1 p.2).symm)
  refine ⟨(splitEquiv n).trans liftPair, fun f g => ?_⟩
  change (T.z (e (slice f false)) (e (slice g false)) &&
    T.z (e (slice f true)) (e (slice g true))) = true ↔ f ≤ g
  rw [Bool.and_eq_true, he, he, slice_order]

theorem iter_rep (n : ℕ) : Represents (step^[n] seed) n := by
  induction n with
  | zero => exact seed_rep
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact step_rep ih

theorem count {T : Table} (h : Represents T n) :
    DedekindNumber.M n = Fintype.card T.Idx := by
  obtain ⟨e, _⟩ := h
  exact Fintype.card_congr e

abbrev Mid (T : Table) (a d : T.Idx) :=
  {b : T.Idx // T.z a b = true ∧ T.z b d = true}

/-- 两步得到的指标是四元组 ((a,b),(c,d))。固定 a,d 后，b 和 c 独立。 -/
def diamond (T : Table) : (step (step T)).Idx ≃
    Σ a : T.Idx, Σ d : T.Idx, Mid T a d × Mid T a d where
  toFun p := by
    change (step T).Edge at p
    rcases p with ⟨⟨⟨⟨a, b⟩, hab⟩, ⟨⟨c, d⟩, hcd⟩⟩, h⟩
    change (T.z a c && T.z b d) = true at h
    have h' : T.z a c = true ∧ T.z b d = true := by
      simpa only [Bool.and_eq_true] using h
    exact ⟨a, d, ⟨b, hab, h'.2⟩, ⟨c, h'.1, hcd⟩⟩
  invFun p := by
    rcases p with ⟨a, d, ⟨b, hab, hbd⟩, ⟨c, hac, hcd⟩⟩
    refine ⟨(⟨(a, b), hab⟩, ⟨(c, d), hcd⟩), ?_⟩
    change (T.z a c && T.z b d) = true
    rw [hac, hbd]
    rfl
  left_inv := by
    rintro ⟨⟨⟨⟨a, b⟩, hab⟩, ⟨⟨c, d⟩, hcd⟩⟩, h⟩
    rfl
  right_inv := by
    rintro ⟨a, d, ⟨b, hab, hbd⟩, ⟨c, hac, hcd⟩⟩
    rfl

theorem two_steps (T : Table) : Fintype.card (step (step T)).Idx = energy T := by
  rw [Fintype.card_congr (diamond T)]
  simp only [Fintype.card_sigma, Fintype.card_prod, Mid, Fintype.card_subtype,
    Finset.card_filter, energy, pow_two]

end CubeIncidence

theorem OMA.solution : DedekindNumber.M_eq.answer = OMA.answer → type_of% @DedekindNumber.M_eq := by
  intro h
  rw [h]
  funext n
  match n with
  | 0 => exact (count seed_rep).trans (by decide)
  | 1 => exact (count (step_rep seed_rep)).trans (by decide)
  | k + 2 => exact (count (step_rep (step_rep (iter_rep k)))).trans (two_steps _)
