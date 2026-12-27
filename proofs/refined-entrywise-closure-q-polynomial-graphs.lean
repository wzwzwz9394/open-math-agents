import OMAStatements.S_refined_entrywise_closure_q_polynomial_graphs

open OMA.S_refined_entrywise_closure_q_polynomial_graphs
open Matrix hiding J
open Submodule

-- 题页中 @Harry-Jing 和 @perturbedmuffin 指出了矩阵条件蕴含逐项闭包的论证。
-- https://lefttosolve.com/p/refined-entrywise-closure-q-polynomial-graphs/agent.txt
-- 本证明针对上游的矩阵定义。Liu 论文定义 2.2 使用特征子空间的逐项积。
namespace EntrywiseProof

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

-- 将邻接代数表示为不同特征值上的函数代数。
private theorem spectralModel :
    ∃ (ι : Type) (_ : Fintype ι) (φ : (ι → ℂ) →ₐ[ℂ] Matrix V V ℂ),
      Function.Injective φ ∧ ∀ X, X ∈ W G ↔ ∃ f, φ f = X := by
  classical
  let h := G.isHermitian_adjMatrix ℂ
  let d : V → ℂ := RCLike.ofReal ∘ h.eigenvalues
  let ι := Set.range d
  let u : V → ι := Set.rangeFactorization d
  let t : ι → ℂ := Subtype.val
  let U := Unitary.conjStarAlgAut ℂ _ h.eigenvectorUnitary
  let φ : (ι → ℂ) →ₐ[ℂ] Matrix V V ℂ := U.toAlgEquiv.toAlgHom.comp
    ((Matrix.diagonalAlgHom (n := V) (α := ℂ) ℂ).comp
      (AlgHom.pi fun i => Pi.evalAlgHom ℂ (fun _ : ι => ℂ) (u i)))
  have ht : G.adjMatrix ℂ = φ t := h.spectral_theorem
  let _ : Fintype ι := Fintype.ofFinite _
  refine ⟨ι, inferInstance, φ, ?_, fun X => ?_⟩
  · intro f g he
    change U (diagonal (f ∘ u)) = U (diagonal (g ∘ u)) at he
    have he' := diagonal_injective (U.injective he)
    funext a
    obtain ⟨i, rfl⟩ := Set.rangeFactorization_surjective (f := d) a
    exact congrFun he' i
  · rw [W, ht, Algebra.adjoin_singleton_eq_range_aeval, AlgHom.mem_range]
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨Polynomial.aeval t p, (Polynomial.aeval_algHom_apply φ t p).symm⟩
    · rintro ⟨f, rfl⟩
      refine ⟨Lagrange.interpolate Finset.univ t f, ?_⟩
      rw [Polynomial.aeval_algHom_apply]
      apply congrArg φ
      funext i
      rw [Polynomial.aeval_fn_apply, Polynomial.coe_aeval_eq_eval]
      exact Lagrange.eval_interpolate_at_node f (Subtype.val_injective.injOn)
        (Finset.mem_univ i)

-- 函数代数中每个单点的示性函数都是本原幂等元。
private theorem span_primitives {X : Matrix V V ℂ} (hx : X ∈ W G) :
    X ∈ span ℂ {M | IsPrimitive G M} := by
  classical
  obtain ⟨ι, inst, φ, hinj, hm⟩ := spectralModel G
  let δ (i : ι) : ι → ℂ := fun j => if j = i then 1 else 0
  have hp (i : ι) : IsPrimitive G (φ (δ i)) := by
    refine ⟨(hm _).mpr ⟨_, rfl⟩, ?_, ?_, ?_⟩
    · rw [← map_mul]
      apply congrArg φ
      funext j
      by_cases h : j = i <;> simp [δ, h]
    · intro he
      rw [← map_zero φ] at he
      simpa [δ] using congrFun (hinj he) i
    · intro F hF he hf
      obtain ⟨g, rfl⟩ := (hm _).mp hF
      rw [← map_mul] at he hf
      have hi : g i * g i = g i := congrFun (hinj he) i
      have hz (j : ι) (hj : j ≠ i) : g j = 0 := by
        simpa [δ, hj] using (congrFun (hinj hf) j).symm
      rcases mul_eq_zero.mp (show g i * (g i - 1) = 0 by rw [mul_sub, hi, mul_one, sub_self]) with h0 | h1
      · left
        rw [← map_zero φ]
        apply congrArg φ
        funext j
        exact if hj : j = i then hj.symm ▸ h0 else hz j hj
      · right
        apply congrArg φ
        funext j
        by_cases hj : j = i
        · simp [δ, hj, sub_eq_zero.mp h1]
        · simp [δ, hj, hz j hj]
  obtain ⟨f, rfl⟩ := (hm _).mp hx
  have hs : f = ∑ i, f i • δ i := by
    funext j
    simp [Finset.sum_apply, δ]
  rw [hs, map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_smul]
  exact Submodule.smul_mem _ _ (subset_span (hp i))

private theorem comm {X Y : Matrix V V ℂ} (hx : X ∈ W G) (hy : Y ∈ W G) :
    X * Y = Y * X :=
  (Algebra.commute_of_mem_adjoin_singleton_of_commute hy
    (Algebra.commute_of_mem_adjoin_self hx).symm).eq

private theorem symm_mem {X : Matrix V V ℂ} (hx : X ∈ W G) : X.IsSymm := by
  unfold W at hx
  induction hx using Algebra.adjoin_induction with
  | mem x h => obtain rfl := Set.mem_singleton_iff.mp h; exact G.isSymm_adjMatrix
  | algebraMap r => rw [Algebra.algebraMap_eq_smul_one]; exact Matrix.isSymm_one.smul r
  | add _ _ _ _ ha hb => exact ha.add hb
  | mul x y hx hy ha hb =>
    rw [Matrix.IsSymm, transpose_mul, ha.eq, hb.eq, comm G hy hx]

private theorem orth {X Y : Matrix V V ℂ} (hx : IsPrimitive G X) (hy : IsPrimitive G Y)
    (hne : X ≠ Y) : X * Y = 0 := by
  have hxy : X * (X * Y) = X * Y := by rw [← mul_assoc, hx.2.1]
  have hyx : Y * (X * Y) = X * Y := by
    rw [← mul_assoc, comm G hy.1 hx.1, mul_assoc, hy.2.1]
  have hi : X * Y * (X * Y) = X * Y := by rw [mul_assoc, hyx, hxy]
  have hm := (W G).mul_mem hx.1 hy.1
  rcases hx.2.2.2 _ hm hi hxy with hz | he
  · exact hz
  rcases hy.2.2.2 _ hm hi hyx with hz | hf
  · exact hz
  exact (hne (he.symm.trans hf)).elim

variable {G} {D : ℕ} {E : ℕ → Matrix V V ℂ}
    (hb : Set.BijOn E (Set.Iic D) {M | IsPrimitive G M})

include hb in
private theorem prim {i : ℕ} (hi : i ≤ D) : IsPrimitive G (E i) := hb.mapsTo hi

include hb in
private theorem orth_index {i j : ℕ} (hi : i ≤ D) (hj : j ≤ D) (hne : i ≠ j) :
    E i * E j = 0 :=
  orth G (prim hb hi) (prim hb hj) (fun h => hne (hb.injOn hi hj h))

include hb in
private theorem independent :
    LinearIndependent ℂ (fun i : Fin (D+1) => E i.val) := by
  rw [linearIndependent_iff']
  intro s c he i hi
  have h := congrArg (fun X : Matrix V V ℂ => X * E i.val) he
  rw [Finset.sum_mul, zero_mul, Finset.sum_eq_single_of_mem i hi] at h
  · rw [Matrix.smul_mul, (prim hb (Nat.le_of_lt_succ i.isLt)).2.1] at h
    exact (smul_eq_zero.mp h).resolve_right (prim hb (Nat.le_of_lt_succ i.isLt)).2.2.1
  · intro j _ hji
    rw [Matrix.smul_mul, orth_index hb (Nat.le_of_lt_succ j.isLt)
      (Nat.le_of_lt_succ i.isLt) (fun h => hji (Fin.ext h)), smul_zero]

include hb in
private theorem sum_eq_one : ∑ i ∈ Finset.range (D+1), E i = 1 := by
  let T := ∑ i ∈ Finset.range (D+1), E i
  have h (X : Matrix V V ℂ) (hx : X ∈ W G) : T * X = X := by
    have hi := span_primitives G hx
    clear hx
    induction hi using Submodule.span_induction with
    | mem X hx =>
      obtain ⟨i, hi, rfl⟩ := hb.surjOn hx
      have hle : i ≤ D := hi
      unfold T
      rw [Finset.sum_mul, Finset.sum_eq_single_of_mem i
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))]
      · exact (prim hb hle).2.1
      · intro j hj hji
        exact orth_index hb (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) hle hji
    | zero => exact mul_zero _
    | add x y _ _ hx hy => rw [mul_add, hx, hy]
    | smul c x _ hx => rw [Matrix.mul_smul, hx]
  simpa only [mul_one] using h 1 (W G).one_mem

private noncomputable def epow (B : Matrix V V ℂ) (j : ℕ) : Matrix V V ℂ :=
  Matrix.of fun x y => B x y ^ j

omit [Fintype V] [DecidableEq V] in
private theorem epow_zero (B : Matrix V V ℂ) : epow B 0 = J V := by
  ext x y
  simp [epow, J]

omit [Fintype V] [DecidableEq V] in
private theorem epow_succ (B : Matrix V V ℂ) (j : ℕ) :
    epow B (j+1) = B ⊙ epow B j := by
  ext x y
  simp [epow, pow_succ']

private def powers (B : Matrix V V ℂ) (k : ℕ) : Set (Matrix V V ℂ) :=
  Set.range fun i : Fin (k+1) => epow B i.val

omit [Fintype V] [DecidableEq V] in
private theorem mem_powers (B : Matrix V V ℂ) {j k : ℕ} (hj : j ≤ k) :
    epow B j ∈ powers B k := ⟨⟨j, Nat.lt_succ_of_le hj⟩, rfl⟩

variable (h0 : E 0 = (Fintype.card V : ℂ)⁻¹ • J V)
    (hq : ∀ i, 1 ≤ i → i ≤ D → E i ∈ span ℂ
      (insert (J V) {M | ∃ j, 1 ≤ j ∧ j ≤ i ∧ M = Matrix.of fun x y => E 1 x y ^ j}))

omit [DecidableEq V] in
include h0 hq in
private theorem prefix_mem {i k : ℕ} (hi : i ≤ k) (hk : k ≤ D) :
    E i ∈ span ℂ (powers (E 1) k) := by
  have hj : J V ∈ powers (E 1) k := by
    rw [← epow_zero (E 1)]
    exact mem_powers _ (Nat.zero_le _)
  by_cases hz : i = 0
  · rw [hz, h0]
    exact Submodule.smul_mem _ _ (subset_span hj)
  refine Submodule.span_mono ?_ (hq i (by omega) (hi.trans hk))
  rintro M (he | ⟨j, _, hj', rfl⟩)
  · exact he.symm ▸ hj
  · exact mem_powers _ (hj'.trans hi)

-- 两个生成族各有 D+1 个元素，投影的线性无关性迫使两个张成空间相同。
include hb h0 hq in
private theorem power_mem {j : ℕ} (hj : j ≤ D) : epow (E 1) j ∈ W G := by
  let F := fun i : Fin (D+1) => E i.val
  have hl : span ℂ (Set.range F) ≤ span ℂ (powers (E 1) D) := by
    apply span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact prefix_mem h0 hq (Nat.le_of_lt_succ i.isLt) le_rfl
  have he := Submodule.eq_of_le_of_finrank_le hl (by
    rw [finrank_span_eq_card (independent hb)]
    exact finrank_range_le_card (R := ℂ) (fun i : Fin (D+1) => epow (E 1) i.val))
  have hw : span ℂ (Set.range F) ≤ (W G).toSubmodule := by
    apply span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact (prim hb (Nat.le_of_lt_succ i.isLt)).1
  rw [he] at hw
  exact hw (subset_span (mem_powers _ hj))

include hb h0 hq in
private theorem mem_power_span {X : Matrix V V ℂ} (hx : X ∈ W G) :
    X ∈ span ℂ (powers (E 1) D) := by
  refine Submodule.span_le.mpr ?_ (span_primitives G hx)
  intro M hm
  obtain ⟨i, hi, rfl⟩ := hb.surjOn hm
  exact prefix_mem h0 hq hi le_rfl

private theorem had_span {B X : Matrix V V ℂ} {S : Set (Matrix V V ℂ)}
    (hx : X ∈ span ℂ S) (hm : ∀ M ∈ S, B ⊙ M ∈ W G) : B ⊙ X ∈ W G := by
  induction hx using Submodule.span_induction with
  | mem M h => exact hm M h
  | zero => rw [hadamard_zero]; exact (W G).zero_mem
  | add x y _ _ hx hy => rw [hadamard_add]; exact (W G).add_mem hx hy
  | smul c x _ hx => rw [hadamard_smul]; exact (W G).smul_mem hx c

-- B 对称且幂等时，其逐项平方的行和就是 B 的对角元。
private theorem diag_constant {B : Matrix V V ℂ} (hp : IsPrimitive G B)
    (hs : B ⊙ B ∈ W G) (hj : J V ∈ W G) (x y : V) : B x x = B y y := by
  have hsym := symm_mem G hp.1
  have h := congrArg (fun M : Matrix V V ℂ => M x y) (comm G hs hj)
  change ((B ⊙ B) * J V) x y = (J V * (B ⊙ B)) x y at h
  simp only [Matrix.mul_apply, hadamard_apply, J, of_apply, mul_one, one_mul] at h
  calc
    B x x = (B * B) x x := by rw [hp.2.1]
    _ = ∑ z, B x z * B x z := by
      rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun z _ => by rw [hsym.apply x z]
    _ = ∑ z, B z y * B z y := h
    _ = (B * B) y y := by
      rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun z _ => by rw [hsym.apply y z]
    _ = B y y := by rw [hp.2.1]

include hb h0 hq in
private theorem had_identity (hd : 1 ≤ D) (v : V) :
    E 1 ⊙ 1 ∈ W G := by
  have hc (x : V) : E 1 x x = E 1 v v := by
    by_cases h2 : 2 ≤ D
    · have hs := power_mem hb h0 hq h2
      have he : epow (E 1) 2 = E 1 ⊙ E 1 := by
        ext a b
        simp [epow, pow_two]
      rw [he] at hs
      have hj := power_mem hb h0 hq (Nat.zero_le D)
      rw [epow_zero] at hj
      exact diag_constant (prim hb hd) hs hj x v
    · have hd1 : D = 1 := by omega
      have he := sum_eq_one hb
      rw [hd1, Finset.sum_range_succ, Finset.sum_range_one, h0] at he
      have he' := eq_sub_of_add_eq' he
      rw [he']
      simp [J]
  have he : E 1 ⊙ 1 = E 1 v v • (1 : Matrix V V ℂ) := by
    ext x y
    by_cases h : x = y
    · subst y
      simp [hc x]
    · simp [h]
  rw [he]
  exact (W G).smul_mem (W G).one_mem _

-- 对前 D 个投影逐项乘 E₁ 只需用到次数不超过 D 的幂。
-- 最后一个投影由所有投影之和等于单位矩阵确定。
include hb h0 hq in
private theorem had_generator (hd : 1 ≤ D) (v : V) {X : Matrix V V ℂ}
    (hx : X ∈ W G) : E 1 ⊙ X ∈ W G := by
  have lower (Y : Matrix V V ℂ) (hy : Y ∈ span ℂ (powers (E 1) (D-1))) :
      E 1 ⊙ Y ∈ W G := by
    refine had_span hy ?_
    rintro _ ⟨j, rfl⟩
    rw [← epow_succ]
    exact power_mem hb h0 hq (by omega)
  refine had_span (span_primitives G hx) ?_
  intro M hm
  obtain ⟨i, hi, rfl⟩ := hb.surjOn hm
  change i ≤ D at hi
  rcases hi.eq_or_lt with rfl | hlt
  · have hs : ∑ j ∈ Finset.range i, E j ∈ span ℂ (powers (E 1) (i-1)) := by
      apply Submodule.sum_mem
      intro j hj
      have hj' := Finset.mem_range.mp hj
      exact prefix_mem h0 hq (by omega) (by omega)
    have he := sum_eq_one hb
    rw [Finset.sum_range_succ] at he
    have ht := had_identity hb h0 hq hd v
    rw [← he, hadamard_add] at ht
    simpa only [add_sub_cancel_left] using (W G).sub_mem ht (lower _ hs)
  · exact lower _ (prefix_mem h0 hq (by omega) (by omega))

private theorem closed_of_matrix_condition (v : V) (hqpoly : IsQPolynomial G) :
    EntrywiseClosed G := by
  obtain ⟨d, F, bij, hzero, hpoly⟩ := hqpoly
  intro X hx Y hy
  have hp (j : ℕ) (hj : j ≤ d) : epow (F 1) j ⊙ X ∈ W G := by
    induction j with
    | zero =>
      rw [epow_zero, show J V ⊙ X = X by ext a b; simp [J]]
      exact hx
    | succ j ih =>
      rw [epow_succ, hadamard_assoc]
      exact had_generator bij hzero hpoly (by omega) v (ih (by omega))
  refine had_span (mem_power_span bij hzero hpoly hy) ?_
  rintro _ ⟨i, rfl⟩
  rw [hadamard_comm]
  exact hp i.val (Nat.le_of_lt_succ i.isLt)

end EntrywiseProof

theorem OMA.solution : type_of% @OMA.S_refined_entrywise_closure_q_polynomial_graphs.main := by
  intro V _ _ G _ hconn _ hq hn
  obtain ⟨v⟩ := hconn.nonempty
  exact (hn (EntrywiseProof.closed_of_matrix_condition v hq)).elim
