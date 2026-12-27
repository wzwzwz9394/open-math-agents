import FormalConjectures.ErdosProblems.«409»

/-!
# 欧拉函数迭代步数的行列式公式

给定 φ(0), …, φ(n)，构造单位下三角矩阵 B。若 φ(i)+1 < i，第 i 行取
eᵢ - e_{φ(i)+1}，其余行取 eᵢ。于是 BᵀB 是这片森林的接地 Laplacian。
对 n ≥ 2，从 BᵀB 删去末行末列，所得行列式减一恰为所求步数。
减去的一项对应根到地的单位电阻。公式只用欧拉函数表，无需迭代或素性测试。
-/

open Filter Matrix
open scoped Nat

namespace TotientForest

noncomputable def edges (n : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  Matrix.of fun i j =>
    if j.val = φ i.val + 1 ∧ φ i.val + 1 < i.val then 1 else 0

noncomputable def incidence (n : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  1 - edges n

end TotientForest

open TotientForest

noncomputable def OMA.answer : ℕ → ℝ := fun n =>
  let B := incidence n
  ((Bᵀ * B).submatrix (Fin.last n).succAbove (Fin.last n).succAbove).det - 1

namespace TotientForest

private lemma det_incidence (n : ℕ) : (incidence n).det = 1 := by
  have ht : (incidence n).IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    have hz : ¬ (j.val = φ i.val + 1 ∧ φ i.val + 1 < i.val) := by omega
    simp [incidence, edges, hz, Matrix.one_apply_ne hij.ne]
  rw [Matrix.det_of_isLowerTriangular _ ht]
  apply Finset.prod_eq_one
  intro i _
  have hz : ¬ (i.val = φ i.val + 1 ∧ φ i.val + 1 < i.val) := by omega
  simp [incidence, edges, hz]

private lemma adj_row {n : ℕ} (i : Fin (n+1)) :
    (incidence n).adjugate i = Pi.single i 1 + (edges n * (incidence n).adjugate) i := by
  have h := Matrix.mul_adjugate (incidence n)
  rw [det_incidence, one_smul] at h
  change (1 - edges n) * (incidence n).adjugate = 1 at h
  rw [sub_mul, one_mul, sub_eq_iff_eq_add] at h
  funext k
  exact (congrArg (fun M : Matrix (Fin (n+1)) (Fin (n+1)) ℝ => M i k) h).trans
    (by rw [Matrix.add_apply, Matrix.one_eq_pi_single, Pi.add_apply])

variable {c : ℕ → ℕ}
    (hc : ∀ n > 0, IsLeast { i | ((φ · + 1)^[i] n).Prime } (c n))

include hc in
private lemma step_count {m : ℕ} (hm : 0 < m) (hp : ¬ m.Prime) :
    c m = c (φ m + 1) + 1 := by
  have hs := hc m hm
  have ht := hc (φ m + 1) (Nat.succ_pos _)
  have upper : c m ≤ c (φ m + 1) + 1 := by
    apply hs.2
    change ((φ · + 1)^[c (φ m + 1) + 1] m).Prime
    rw [Function.iterate_succ_apply]
    exact ht.1
  have hit : ((φ · + 1)^[c m] m).Prime := hs.1
  cases he : c m with
  | zero =>
    rw [he, Function.iterate_zero_apply] at hit
    exact (hp hit).elim
  | succ k =>
    rw [he, Function.iterate_succ_apply] at hit
    have lower : c (φ m + 1) ≤ k := ht.2 hit
    omega

-- 伴随矩阵的每行只支撑在对角线及其左侧，平方范数等于步数加一。
include hc in
private lemma energy {n : ℕ} (i : Fin (n+1)) (hi : 1 < i.val) :
    (∀ j, i < j → (incidence n).adjugate i j = 0) ∧
    (incidence n).adjugate i ⬝ᵥ (incidence n).adjugate i = (c i.val : ℝ) + 1 := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have hpos : 0 < i.val := by omega
    by_cases hp : i.val.Prime
    · have hfix : φ i.val + 1 = i.val := by
        rw [Nat.totient_prime hp, Nat.sub_add_cancel hpos]
      have hzero : edges n i = 0 := by
        funext j
        simp [edges, hfix]
      have hr : (incidence n).adjugate i = Pi.single i 1 := by
        rw [adj_row]
        funext k
        simp [Matrix.mul_apply', hzero]
      have hc0 : c i.val = 0 :=
        Nat.eq_zero_of_le_zero ((hc i.val hpos).2 (show ((φ · + 1)^[0] i.val).Prime from hp))
      rw [hr, hc0]
      exact ⟨fun j hj => Pi.single_eq_of_ne hj.ne' _, by simp⟩
    · have hlt : φ i.val + 1 < i.val := by
        have h₁ := Nat.totient_lt i.val hi
        have h₂ := mt (Nat.totient_eq_iff_prime hpos).mp hp
        omega
      let p : Fin (n+1) := ⟨φ i.val + 1, hlt.trans i.isLt⟩
      have hpi : p < i := hlt
      have hp1 : 1 < p.val := Nat.succ_lt_succ (Nat.totient_pos.mpr hpos)
      obtain ⟨hz, he⟩ := ih p hpi hp1
      have hedge : edges n i = Pi.single p 1 := by
        funext j
        simp [edges, hlt, Pi.single_apply, Fin.ext_iff, p]
      have hr : (incidence n).adjugate i = Pi.single i 1 + (incidence n).adjugate p := by
        rw [adj_row]
        funext k
        simp [Matrix.mul_apply', hedge]
      rw [hr]
      constructor
      · intro j hj
        rw [Pi.add_apply, Pi.single_eq_of_ne hj.ne', hz j (hpi.trans hj), add_zero]
      · have hs : c i.val = c p.val + 1 := step_count hc hpos hp
        rw [hs, Nat.cast_add, Nat.cast_one, add_dotProduct, dotProduct_add, dotProduct_add]
        simp [hz i hpi, he, add_comm]

include hc in
theorem exact_value {n : ℕ} (hn : 1 < n) : (c n : ℝ) = OMA.answer n := by
  let i := Fin.last n
  have hcof := Matrix.adjugate_fin_succ_eq_det_submatrix
    ((incidence n)ᵀ * incidence n) i i
  rw [← two_mul, pow_mul, neg_one_sq, one_pow, one_mul] at hcof
  unfold OMA.answer
  dsimp only
  rw [← hcof, Matrix.adjugate_mul_distrib, ← Matrix.adjugate_transpose]
  change (c n : ℝ) = (incidence n).adjugate i ⬝ᵥ (incidence n).adjugate i - 1
  rw [(energy hc i hn).2, add_sub_cancel_right]
  rfl

end TotientForest

theorem OMA.solution : Erdos409.erdos_409.parts.i.isTheta.answer = OMA.answer →
    type_of% @Erdos409.erdos_409.parts.i.isTheta := by
  intro h
  rw [h]
  intro c hc
  apply Filter.EventuallyEq.isTheta
  filter_upwards [eventually_gt_atTop 1] with n hn
  exact TotientForest.exact_value hc hn
