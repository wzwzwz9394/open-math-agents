import OMAStatements.S_exact_subrank_matrix_multiplication

open OMA.S_exact_subrank_matrix_multiplication

namespace FiveByFive

private abbrev Vec (n : ℕ) := Fin n → ℂ
private abbrev Mat (r : ℕ) := Matrix (Fin r) (Fin r) ℂ

/-
把 (x,z) 映到 (X(x)Y(y) + X(z)Y(1), x|s)。用 L 读出 x*y+z，
由 x|s 可知 x*y，故可恢复 z。消去可逆的 Y(y) 即恢复 X(x)。
-/
private theorem support_bound {r n : ℕ} {X Y : Vec n →ₗ[ℂ] Mat r}
    {L : Mat r →ₗ[ℂ] Vec n} (h : Realizes X Y L)
    (s : Finset (Fin n)) (y : Vec n) (hs : ∀ i, i ∉ s → y i = 0)
    (hu : IsUnit (Y y)) : 2 * n ≤ r * r + s.card := by
  unfold Realizes at h
  let F : (Vec n × Vec n) →ₗ[ℂ] (Mat r × (↥s → ℂ)) :=
    { toFun := fun p => (X p.1 * Y y + X p.2 * Y 1, fun i => p.1 i.val)
      map_add' := by
        intro a b
        simp only [Prod.fst_add, Prod.snd_add, map_add, add_mul, Prod.mk_add_mk,
          Pi.add_apply, add_add_add_comm]
        rfl
      map_smul' := by
        intro c a
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_mul_assoc,
          RingHom.id_apply, Prod.smul_mk, smul_add]
        rfl }
  have hinj : Function.Injective F := by
    rintro ⟨x,z⟩ ⟨x',z'⟩ he
    have hM : X x * Y y + X z * Y 1 = X x' * Y y + X z' * Y 1 := congrArg Prod.fst he
    have hS : (fun i : ↥s => x i.val) = (fun i : ↥s => x' i.val) := congrArg Prod.snd he
    have heq : x * y = x' * y := by
      funext i
      by_cases hi : i ∈ s
      · exact congrArg (· * y i) (congrFun hS ⟨i,hi⟩)
      · simp [hs i hi]
    have hz := congrArg L hM
    simp only [map_add, h, mul_one, heq, add_right_inj] at hz
    subst z'
    have hx := hu.mul_left_injective (add_right_cancel hM)
    have hx' := congrArg (fun M => L (M * Y 1)) hx
    simp only [h, mul_one] at hx'
    rw [hx']
  have hd := LinearMap.finrank_le_finrank_of_injective hinj
  simpa [Mat, Vec, Module.finrank_matrix, Module.finrank_pi, two_mul] using hd

/- 六边形构造取自 G. Vengrovski, "Thirteen independent products from one
5 × 5 matrix multiplication", https://hexagonmath.org/pdf/2612.04595v1, §2.
在六维空间模去常向量后，取前五个标准基的像作基。编号 2i, 2i+1
分别表示从 i 出发的正向边、反向边，12 表示额外的恒等算子。
下列坐标表只用加减法，因此也能以任意阶的复矩阵作为输入块。 -/
section Blocks

variable {R : Type} [Ring R] [Algebra ℂ R]

private def assemble (a : Fin 5 → Fin 5 → ((Fin 13 → R) →ₗ[ℂ] R)) :
    (Fin 13 → R) →ₗ[ℂ] Matrix (Fin 5) (Fin 5) R where
  toFun x := Matrix.of fun i j => a i j x
  map_add' x y := by ext i j; exact map_add (a i j) x y
  map_smul' c x := by ext i j; exact map_smul (a i j) c x

private def left : (Fin 13 → R) →ₗ[ℂ] Matrix (Fin 5) (Fin 5) R :=
  let p : Fin 13 → ((Fin 13 → R) →ₗ[ℂ] R) := fun i => LinearMap.proj i
  assemble
    ![![0, -p 5, p 4 + p 5 + p 7 + p 12, -p 4 - p 6 - p 7 - p 12, p 6],
      ![0, -p 5, p 4 + p 5 + p 12, -p 4 + p 9, -p 8 - p 9 - p 12],
      ![p 10, -p 5, p 4 + p 5 + p 12, -p 4, p 11],
      ![-p 0 - p 1 - p 12, p 0 - p 5, p 4 + p 5 + p 12, -p 4, 0],
      ![p 3, -p 2 - p 3 - p 5 - p 12, p 2 + p 4 + p 5 + p 12, -p 4, 0]]

private def right : (Fin 13 → R) →ₗ[ℂ] Matrix (Fin 5) (Fin 5) R :=
  let p : Fin 13 → ((Fin 13 → R) →ₗ[ℂ] R) := fun i => LinearMap.proj i
  assemble
    ![![p 3 + p 8 + p 10 + p 12, -p 10, 0, 0, p 1],
      ![-p 5 + p 8, p 0 + p 5 + p 12, -p 0, 0, p 1],
      ![p 8, -p 7, p 2 + p 7 + p 12, -p 2, p 1],
      ![p 8, 0, -p 9, p 4 + p 9 + p 12, p 1 - p 4],
      ![p 8, 0, 0, -p 11, p 1 + p 6 + p 11 + p 12]]

private def readout : Matrix (Fin 5) (Fin 5) R →ₗ[ℂ] (Fin 13 → R) :=
  let m : Fin 5 → Fin 5 → (Matrix (Fin 5) (Fin 5) R →ₗ[ℂ] R) :=
    fun i j => Matrix.entryLinearMap ℂ R i j
  LinearMap.pi
    ![m 2 2 - m 3 2,
      -m 3 4 + m 4 4,
      m 3 3 - m 4 3,
      m 4 0 + m 4 1 + m 4 2 + m 4 3 + m 4 4,
      m 4 4,
      m 0 0,
      m 0 0 + m 0 1 + m 0 2 + m 0 3 + m 0 4,
      -m 0 1 + m 1 1,
      m 0 0 - m 1 0,
      -m 1 2 + m 2 2,
      m 1 1 - m 2 1,
      -m 2 3 + m 3 3,
      m 0 0 + m 1 1 + m 2 2 + m 3 3 + m 4 4]

set_option maxHeartbeats 4000000 in
private theorem block_identity (x y : Fin 13 → R) :
    readout (left x * right y) = x * y := by
  funext i
  fin_cases i <;>
    simp [readout, left, right, assemble, Matrix.mul_apply, Fin.sum_univ_succ,
      LinearMap.proj_apply] <;> noncomm_ring

end Blocks

set_option maxHeartbeats 800000 in
private theorem right_unit :
    right (Pi.single (12 : Fin 13) (1 : ℂ)) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp +decide [right, assemble, LinearMap.proj_apply]

private theorem greatest_five :
    IsGreatest {n : ℕ | ∃ (X Y : Vec n →ₗ[ℂ] Mat 5) (L : Mat 5 →ₗ[ℂ] Vec n),
      Realizes X Y L ∧ ∃ i : Fin n, IsUnit (Y (Pi.single i 1))} 13 := by
  constructor
  · refine ⟨left, right, readout, fun x y => block_identity x y, 12, ?_⟩
    rw [right_unit]
    exact isUnit_one
  · rintro n ⟨X, Y, L, h, i, hi⟩
    have hb := support_bound h {i} (Pi.single i 1)
      (by intro j hj; simp only [Finset.mem_singleton] at hj; exact Pi.single_eq_of_ne hj _) hi
    rw [Finset.card_singleton] at hb
    omega

/- 每组输入先独立编码为 r 阶矩阵，再把它们当作五阶矩阵的块。
拼接块的代数等价保留乘法，故原解码器可以逐块使用。 -/
private theorem amplify {r n : ℕ} (h : Achievable r n) : Achievable (5 * r) (13 * n) := by
  obtain ⟨X, Y, L, hXY⟩ := h
  let split : Vec (13 * n) ≃ₗ[ℂ] (Fin 13 → Vec n) :=
    (LinearEquiv.funCongrLeft ℂ ℂ finProdFinEquiv).trans
      (LinearEquiv.curry ℂ ℂ (Fin 13) (Fin n))
  let join : Matrix (Fin 5) (Fin 5) (Mat r) ≃ₐ[ℂ] Mat (5 * r) :=
    (Matrix.compAlgEquiv (Fin 5) (Fin r) ℂ ℂ).trans
      (Matrix.reindexAlgEquiv ℂ ℂ finProdFinEquiv)
  let U : Vec (13 * n) →ₗ[ℂ] (Fin 13 → Mat r) :=
    (LinearMap.piMap fun _ : Fin 13 => X).comp split.toLinearMap
  let V : Vec (13 * n) →ₗ[ℂ] (Fin 13 → Mat r) :=
    (LinearMap.piMap fun _ : Fin 13 => Y).comp split.toLinearMap
  let W : (Fin 13 → Mat r) →ₗ[ℂ] (Fin 13 → Vec n) :=
    LinearMap.piMap fun _ : Fin 13 => L
  refine ⟨join.toLinearMap.comp (left.comp U), join.toLinearMap.comp (right.comp V),
    split.symm.toLinearMap.comp (W.comp (readout.comp join.symm.toLinearMap)), ?_⟩
  intro x y
  change split.symm (W (readout (join.symm (join (left (U x)) * join (right (V y)))))) = x * y
  rw [← map_mul, join.symm_apply_apply, block_identity]
  apply split.symm_apply_eq.mpr
  funext i
  exact hXY (split x i) (split y i)

end FiveByFive

theorem OMA.solution : type_of% @OMA.S_exact_subrank_matrix_multiplication.main := by
  exact ⟨fun _ _ _ _ _ h => FiveByFive.support_bound h,
    FiveByFive.greatest_five, fun _ _ => FiveByFive.amplify⟩
