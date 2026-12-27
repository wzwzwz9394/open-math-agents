import OMAStatements.S_lefschetz_standard_conjecture

namespace OMA.S_lefschetz_standard_conjecture.LefschetzData

open Module.End Finset

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {X : LefschetzData K V}

private lemma power_mem {a : ℤ} {A : Module.End K V} (hA : A ∈ X.C a) (n : ℕ) :
    A ^ n ∈ X.C ((n : ℤ) * a) := by
  induction n with
  | zero => simpa using X.diagonal
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact X.compose ih hA

private lemma L_mem (X : LefschetzData K V) (n : ℕ) : X.L ^ n ∈ X.C (n : ℤ) := by
  simpa using power_mem X.hyperplane n

/-- 在一个次数上比较两个算子，只需在该次数的原始链向量上比较。 -/
private lemma agree (h : X.Spanned) (j : ℤ) (A B : Module.End K V)
    (he : ∀ s ≤ X.d, ∀ r ≤ s, 2 * (r : ℤ) - s = j →
      ∀ x, X.Primitive s x → A ((X.L ^ r) x) = B ((X.L ^ r) x)) :
    ∀ y ∈ X.H j, A y = B y := by
  have hker : X.H j ≤ LinearMap.ker (A - B) := by
    refine (h j).trans (Submodule.span_le.mpr ?_)
    rintro _ ⟨s, hs, r, hr, hj, x, hx, rfl⟩
    exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (he s hs r hr hj x hx))
  intro y hy
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hker hy) : A y - B y = 0)

/-- 沿链先上升 n 步再下降 n 步，在未越过链顶时回到原位。 -/
private lemma down_pow {Λ : Module.End K V} {s : ℕ} {x : V}
    (hΛ : ∀ r < s, Λ ((X.L ^ (r + 1)) x) = (X.L ^ r) x)
    (n r : ℕ) (h : n + r ≤ s) :
    (Λ ^ n) ((X.L ^ (n + r)) x) = (X.L ^ r) x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_apply, show n + 1 + r = n + r + 1 by omega, hΛ _ (by omega)]
    exact ih (by omega)

private lemma of_lowering (h : X.Spanned) (hl : X.Lowering) : X.Inverses := by
  obtain ⟨Λ, hΛ, step⟩ := hl
  intro n _
  refine ⟨Λ ^ n, by simpa using power_mem hΛ n, ?_, ?_⟩
  · apply agree h (-(n : ℤ)) (Λ ^ n * X.L ^ n) 1
    intro s hs r hr hj x hx
    rw [mul_apply, one_apply, ← mul_apply (X.L ^ n) (X.L ^ r), ← pow_add]
    exact down_pow (step s hs x hx).2 n r (by omega)
  · apply agree h (n : ℤ) (X.L ^ n * Λ ^ n) 1
    intro s hs r hr hj x hx
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (show n ≤ r by omega)
    rw [mul_apply, one_apply, down_pow (step s hs x hx).2 n t hr, ← mul_apply, ← pow_add]

/-- Q 保留长度参数不超过 n 的链，并消去其余链。 -/
private def Cut (X : LefschetzData K V) (n : ℕ) (Q : Module.End K V) : Prop :=
  ∀ s ≤ X.d, ∀ r ≤ s, ∀ x, X.Primitive s x →
    Q ((X.L ^ r) x) = if s ≤ n then (X.L ^ r) x else 0

private lemma cut_low (h : X.Spanned) {n : ℕ} {Q : Module.End K V} (hc : X.Cut n Q)
    {j : ℤ} (hj : j < -(n : ℤ)) : ∀ y ∈ X.H j, Q y = 0 := by
  apply agree h j Q 0
  intro s hs r hr he x hx
  rw [hc s hs r hr x hx, if_neg (by omega), LinearMap.zero_apply]

/-- Q Z Q 在保留下来的链上只可能把长度参数为 n 的链顶送回起点。
较低的向量经过 Z 后次数严格小于 -n，因而被左边的 Q 消去。 -/
private lemma top_only (h : X.Spanned) (hi : X.Inverses) (n : ℕ) (hn : n ≤ X.d)
    {Q : Module.End K V} (hq : Q ∈ X.C 0) (hc : X.Cut n Q) :
    ∃ T ∈ X.C (-(n : ℤ)), ∀ s ≤ X.d, ∀ r : ℕ, ∀ x, X.Primitive s x →
      T ((X.L ^ r) x) = if s = n ∧ r = n then x else 0 := by
  obtain ⟨Z, hz, hzL, _⟩ := hi n hn
  refine ⟨Q * Z * Q, by simpa using X.compose (X.compose hq hz) hq, ?_⟩
  intro s hs r x hx
  by_cases hr : r ≤ s
  · rw [mul_apply, hc s hs r hr x hx]
    by_cases hsn : s ≤ n
    · rw [if_pos hsn, mul_apply]
      split_ifs with he
      · obtain ⟨hsn', hrn⟩ := he
        subst n r
        rw [hzL x hx.1]
        simpa using hc s hs 0 (Nat.zero_le s) x hx
      · apply cut_low h hc _ _ (X.shift hz _ _ (X.shift (L_mem X r) _ x hx.1))
        omega
    · rw [if_neg hsn, map_zero, if_neg (by omega)]
  · rw [pow_map_zero_of_le (show s + 1 ≤ r by omega) hx.2, map_zero, if_neg (by omega)]

/-- T 提取链顶后，T L^(n-j) 恰好提取同一条链的第 j 项。
再作用 F j 并求和，得到一个只在长度参数为 n 的链上作用的对应。 -/
private lemma layer (h : X.Spanned) (hi : X.Inverses) (n : ℕ) (hn : n ≤ X.d)
    {Q : Module.End K V} (hq : Q ∈ X.C 0) (hc : X.Cut n Q)
    (a : ℤ) (F : ℕ → Module.End K V) (hf : ∀ j ≤ n, F j ∈ X.C (a + j)) :
    ∃ E ∈ X.C a, ∀ s ≤ X.d, ∀ r ≤ s, ∀ x, X.Primitive s x →
      E ((X.L ^ r) x) = if s = n then F r x else 0 := by
  obtain ⟨T, ht, act⟩ := top_only h hi n hn hq hc
  refine ⟨∑ j ∈ range (n + 1), F j * T * X.L ^ (n - j), ?_, ?_⟩
  · refine sum_mem fun j hj => ?_
    have hj' : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
    have hm := X.compose (X.compose (hf j hj') ht) (L_mem X (n - j))
    rwa [show a + (j : ℤ) + -(n : ℤ) + ↑(n - j) = a by omega] at hm
  intro s hs r hr x hx
  rw [LinearMap.sum_apply]
  calc
    _ = ∑ j ∈ range (n + 1), if r = j then (if s = n then F j x else 0) else 0 := by
      refine sum_congr rfl fun j hj => ?_
      have hj' := mem_range.mp hj
      rw [mul_apply, mul_apply, ← mul_apply (X.L ^ (n - j)) (X.L ^ r),
        ← pow_add, act s hs _ x hx]
      split_ifs <;> first | rfl | exact map_zero _ | omega
    _ = _ := by
      rw [sum_ite_eq]
      by_cases he : s = n
      · rw [if_pos (mem_range.mpr (by omega))]
      · simp [he]

/-- 从最长的链开始，逐层减去已构造出的投影。 -/
private lemma cuts (h : X.Spanned) (hi : X.Inverses) (n : ℕ) (hn : n ≤ X.d) :
    ∃ Q ∈ X.C 0, X.Cut n Q := by
  induction hn using Nat.decreasingInduction with
  | self =>
    refine ⟨1, X.diagonal, ?_⟩
    intro s hs r _ x _
    rw [one_apply, if_pos hs]
  | of_succ n hn ih =>
    obtain ⟨Q, hq, hc⟩ := ih
    obtain ⟨E, he, act⟩ := layer h hi (n + 1) hn hq hc 0 (fun j => X.L ^ j)
      (fun j _ => by simpa using L_mem X j)
    refine ⟨Q - E, (X.C 0).sub_mem hq he, ?_⟩
    intro s hs r hr x hx
    rw [LinearMap.sub_apply, hc s hs r hr x hx, act s hs r hr x hx]
    split_ifs <;> first | exact sub_self _ | exact sub_zero _ | omega

/-- 将各层的对应相加，所有项具有相同的余维。 -/
private lemma assemble (h : X.Spanned) (hi : X.Inverses) (a : ℤ)
    (F : ℕ → ℕ → Module.End K V) (hf : ∀ n j : ℕ, j ≤ n → F n j ∈ X.C (a + j)) :
    ∃ A ∈ X.C a, ∀ s ≤ X.d, ∀ r ≤ s, ∀ x, X.Primitive s x →
      A ((X.L ^ r) x) = F s r x := by
  have layers : ∀ n ≤ X.d, ∃ E ∈ X.C a, ∀ s ≤ X.d, ∀ r ≤ s, ∀ x, X.Primitive s x →
      E ((X.L ^ r) x) = if s = n then F n r x else 0 := by
    intro n hn
    obtain ⟨Q, hq, hc⟩ := cuts h hi n hn
    exact layer h hi n hn hq hc a (F n) (hf n)
  choose! E he act using layers
  refine ⟨∑ n ∈ range (X.d + 1), E n,
    sum_mem fun n hn => he n (Nat.le_of_lt_succ (mem_range.mp hn)), ?_⟩
  intro s hs r hr x hx
  rw [LinearMap.sum_apply]
  calc
    _ = ∑ n ∈ range (X.d + 1), if s = n then F n r x else 0 :=
      sum_congr rfl fun n hn => act n (Nat.le_of_lt_succ (mem_range.mp hn)) s hs r hr x hx
    _ = _ := sum_ite_eq_of_mem _ _ _ (mem_range.mpr (Nat.lt_succ_of_le hs))

private lemma to_lowering (h : X.Spanned) (hi : X.Inverses) : X.Lowering := by
  let F : ℕ → ℕ → Module.End K V := fun _ r => if r = 0 then 0 else X.L ^ (r - 1)
  have hf : ∀ n j : ℕ, j ≤ n → F n j ∈ X.C (-1 + (j : ℤ)) := by
    intro n j _
    unfold F
    split
    · exact (X.C _).zero_mem
    · rw [show -1 + (j : ℤ) = ↑(j - 1) by omega]
      exact L_mem X _
  obtain ⟨Λ, hΛ, act⟩ := assemble h hi (-1) F hf
  refine ⟨Λ, hΛ, ?_⟩
  intro s hs x hx
  constructor
  · simpa [F] using act s hs 0 (Nat.zero_le _) x hx
  · intro r hr
    simpa [F] using act s hs (r + 1) hr x hx

private lemma kunneth (h : X.Spanned) (hi : X.Inverses) (j : ℤ) :
    ∃ π ∈ X.C 0, ∀ k : ℤ, ∀ y ∈ X.H k, π y = if k = j then y else 0 := by
  let F : ℕ → ℕ → Module.End K V := fun s r =>
    if 2 * (r : ℤ) - s = j then X.L ^ r else 0
  have hf : ∀ n r : ℕ, r ≤ n → F n r ∈ X.C (0 + (r : ℤ)) := by
    intro n r _
    rw [zero_add]
    unfold F
    split
    · exact L_mem X _
    · exact (X.C _).zero_mem
  obtain ⟨π, hp, act⟩ := assemble h hi 0 F hf
  refine ⟨π, hp, ?_⟩
  intro k
  by_cases hk : k = j
  · simp only [if_pos hk]
    apply agree h k π 1
    intro s hs r hr he x hx
    rw [act s hs r hr x hx, one_apply]
    simp [F, he, hk]
  · simp only [if_neg hk]
    apply agree h k π 0
    intro s hs r hr he x hx
    rw [act s hs r hr x hx]
    simp [F, he, hk]

end OMA.S_lefschetz_standard_conjecture.LefschetzData

open OMA.S_lefschetz_standard_conjecture.LefschetzData

theorem OMA.solution : type_of% @OMA.S_lefschetz_standard_conjecture.main := by
  intro K V _ _ _ X h
  exact ⟨⟨to_lowering h, of_lowering h⟩, kunneth h⟩
