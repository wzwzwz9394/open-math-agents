import FormalConjectures.GreensOpenProblems.«25»

/-!
# Green 第 25 题的逐点精确阈值

设 X = [1,N]。对每个大小为 ⌊(N-1)/10⌋ 的候选和集 S，在 X 上将和属于 S
的不同顶点相连。令 a(T) 为删去 T 后的团数，计入空团。计算整数

  C_S(j) = ∑_{T ⊆ X} (-1)^|T| a(T)^j.

阈值是各 C_S 在 [1,N] 中的公共零点个数。公式只枚举子集，无需枚举划分。
容斥给出 C_S(j) 等于有序 j 团覆盖的个数。覆盖可重复使用团，因而公共零点
形成初始区间。下文证明 j ≤ N 时可将覆盖改造成恰有 j 个非空块的划分。
这个公式给出每个 N 的判据，未估计阈值的渐近阶。
-/

open Finset Filter

namespace GreenThreshold

def cliques (X S : Finset ℕ) : Finset (Finset ℕ) :=
  X.powerset.filter fun A => ∀ x ∈ A, ∀ y ∈ A, x ≠ y → x + y ∈ S

def masks (N : ℕ) : Finset (Finset ℕ) :=
  powersetCard ((N - 1) / 10) (range (2 * N + 1))

def countAway (F : Finset (Finset ℕ)) (T : Finset ℕ) : ℕ :=
  #(univ.filter fun A : ↥F => ∀ x ∈ T, x ∉ A.val)

def score (X : Finset ℕ) (F : Finset (Finset ℕ)) (j : ℕ) : ℤ :=
  ∑ T ∈ X.powerset, (-1 : ℤ) ^ #T * (countAway F T : ℤ) ^ j

def zeros (N : ℕ) : Finset ℕ :=
  (Icc 1 N).filter fun j =>
    ∀ S ∈ masks N, score (Icc 1 N) (cliques (Icc 1 N) S) j = 0

theorem score_ne (X : Finset ℕ) (F : Finset (Finset ℕ)) (j : ℕ) :
    score X F j ≠ 0 ↔ ∃ f : Fin j → ↥F, ∀ x ∈ X, ∃ i, x ∈ (f i).val := by
  classical
  let miss : ℕ → Finset (Fin j → ↥F) := fun x =>
    univ.filter fun f => ∀ i, x ∉ (f i).val
  have hc (T : Finset ℕ) : #(T.inf miss) = (countAway F T) ^ j := by
    unfold countAway
    rw [← Fintype.card_piFinset_const]
    congr 1
    ext f
    simp only [Finset.mem_inf, miss, mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    exact ⟨fun h i x hx => h x hx i, fun h x hx i => h i x hx⟩
  have he : score X F j = (#(X.inf fun x => (miss x)ᶜ) : ℤ) := by
    rw [inclusion_exclusion_card_inf_compl]
    unfold score
    simp only [hc, Nat.cast_pow]
  rw [he, Nat.cast_ne_zero, Finset.card_ne_zero]
  simp [Finset.Nonempty, Finset.mem_inf, miss]

def fits (A S : Finset ℕ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → x + y ∈ S

theorem singleton_fits (x : ℕ) (S : Finset ℕ) : fits {x} S := by
  simp [fits]

theorem fits.mono {A B S : Finset ℕ} (h : fits B S) (hAB : A ⊆ B) : fits A S :=
  fun x hx y hy => h x (hAB hx) y (hAB hy)

theorem of_cover {S X : Finset ℕ} {j : ℕ} (hj : j ≤ #X)
    (f : Fin j → Finset ℕ) (hf : ∀ i, fits (f i) S)
    (cov : ∀ x ∈ X, ∃ i, x ∈ f i) :
    ∃ P : Finpartition X, #P.parts = j ∧ ∀ A ∈ P.parts, fits A S := by
  induction j generalizing X with
  | zero =>
    have hX : X = ∅ := eq_empty_of_forall_notMem fun x hx => by
      obtain ⟨i, _⟩ := cov x hx
      exact Fin.elim0 i
    subst X
    exact ⟨⊥, by simp, by simp⟩
  | succ j ih =>
    have tail (x : ℕ) (hx : x ∈ X) (hn : x ∉ f 0) : ∃ i : Fin j, x ∈ f i.succ := by
      obtain ⟨i, hi⟩ := cov x hx
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
      · exact (hn hi).elim
      · exact ⟨i, hi⟩
    have step : ∃ Y : Finset ℕ, Y < X ∧ fits (X \ Y) S ∧
        ∀ x ∈ Y, ∃ i : Fin j, x ∈ f i.succ := by
      by_cases he : X \ f 0 = X
      · obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < #X by omega)
        refine ⟨X.erase a, erase_ssubset ha, (singleton_fits a S).mono ?_, ?_⟩
        · intro x hx
          rcases mem_sdiff.mp hx with ⟨hx, hn⟩
          exact mem_singleton.mpr (by_contra fun h => hn (mem_erase.mpr ⟨h, hx⟩))
        · intro x hx
          have h := mem_of_mem_erase hx
          exact tail x h (mem_sdiff.mp (show x ∈ X \ f 0 from he.symm ▸ h)).2
      · refine ⟨X \ f 0, lt_of_le_of_ne sdiff_subset he, (hf 0).mono ?_, ?_⟩
        · intro x hx
          rcases mem_sdiff.mp hx with ⟨hx, hn⟩
          exact by_contra fun h => hn (mem_sdiff.mpr ⟨hx, h⟩)
        · intro x hx
          exact tail x (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2
    obtain ⟨Y, hY, hfit, hcov⟩ := step
    -- 剩余顶点不足 j 个时，从已取出的团移回若干顶点，再取 j 个单点块。
    have rest : ∃ Z : Finset ℕ, Z < X ∧ fits (X \ Z) S ∧
        ∃ Q : Finpartition Z, #Q.parts = j ∧ ∀ A ∈ Q.parts, fits A S := by
      rcases le_total j #Y with h | h
      · exact ⟨Y, hY, hfit, ih h (fun i => f i.succ) (fun i => hf i.succ) hcov⟩
      · obtain ⟨Z, hYZ, hZX, hz⟩ := exists_subsuperset_card_eq hY.le h (by omega)
        have hlt : Z < X := lt_of_le_of_ne hZX (fun he => by subst Z; omega)
        refine ⟨Z, hlt, hfit.mono (sdiff_subset_sdiff_right X hYZ), ⊥,
          (Finpartition.card_bot Z).trans hz, ?_⟩
        intro A hA
        obtain ⟨x, _, rfl⟩ := Finpartition.mem_bot_iff.mp hA
        exact singleton_fits x S
    obtain ⟨Z, hZ, hfitZ, Q, hQ, hall⟩ := rest
    have hn : X \ Z ≠ ⊥ := fun h => hZ.not_ge (sdiff_eq_bot_iff.mp h)
    refine ⟨Q.extend hn disjoint_sdiff_self_right (sup_sdiff_cancel_right hZ.le), ?_, ?_⟩
    · rw [Finpartition.card_extend, hQ]
    · intro A hA
      rcases mem_insert.mp hA with rfl | hA
      · exact hfitZ
      · exact hall A hA

theorem fits_iff {A S : Finset ℕ} : fits A S ↔ A.restrictedSumset ⊆ S := by
  constructor
  · intro h z hz
    obtain ⟨⟨x, y⟩, hm, rfl⟩ := mem_image.mp hz
    obtain ⟨hx, hy, hne⟩ := mem_offDiag.mp hm
    exact h x hx y hy hne
  · intro h x hx y hy hne
    exact h (mem_image.mpr ⟨(x, y), mem_offDiag.mpr ⟨hx, hy, hne⟩, rfl⟩)

theorem score_partition {X S : Finset ℕ} {j : ℕ} (hj : j ≤ #X) :
    score X (cliques X S) j ≠ 0 ↔
    ∃ P : Finpartition X, #P.parts = j ∧ P.parts.biUnion restrictedSumset ⊆ S := by
  rw [score_ne]
  constructor
  · rintro ⟨f, hcov⟩
    have hf : ∀ i, fits (f i).val S := fun i => (mem_filter.mp (f i).property).2
    obtain ⟨P, hp, ha⟩ := of_cover hj (fun i => (f i).val) hf hcov
    exact ⟨P, hp, biUnion_subset.mpr (fun A hA => fits_iff.mp (ha A hA))⟩
  · rintro ⟨P, hp, ha⟩
    let e := Finset.equivFinOfCardEq hp
    have incl (A : ↥P.parts) : A.val ∈ cliques X S :=
      mem_filter.mpr ⟨mem_powerset.mpr (P.subset A.property),
        fits_iff.mpr (biUnion_subset.mp ha A.val A.property)⟩
    refine ⟨fun i => ⟨(e.symm i).val, incl (e.symm i)⟩, ?_⟩
    intro x hx
    obtain ⟨A, hA, hmem⟩ := P.exists_mem hx
    refine ⟨e ⟨A, hA⟩, ?_⟩
    simpa using hmem

theorem mem_zeros {N j : ℕ} : j ∈ zeros N ↔ Green25.Property25 j N := by
  rw [zeros, mem_filter, mem_Icc]
  constructor
  · rintro ⟨⟨hj, hjN⟩, hall⟩
    refine ⟨hj, hjN, ?_⟩
    intro P hp
    by_contra! h
    let S := P.parts.biUnion restrictedSumset
    have hS : S ⊆ range (2 * N + 1) := by
      apply biUnion_subset.mpr
      intro A hA
      apply fits_iff.mp
      intro x hx y hy _
      have h1 := (mem_Icc.mp (P.subset hA hx)).2
      have h2 := (mem_Icc.mp (P.subset hA hy)).2
      exact mem_range.mpr (by omega)
    have hsmall : 10 * #S < N := h
    obtain ⟨U, hSU, hu, hsize⟩ := exists_subsuperset_card_eq hS
      (show #S ≤ (N - 1) / 10 by omega) (by rw [card_range]; omega)
    have hcard : j ≤ #(Icc 1 N) := by simpa using hjN
    exact (score_partition hcard).mpr ⟨P, hp, hSU⟩ (hall U (mem_powersetCard.mpr ⟨hu, hsize⟩))
  · rintro ⟨hj, hjN, h⟩
    refine ⟨⟨hj, hjN⟩, ?_⟩
    intro S hS
    by_contra hn
    have hcard : j ≤ #(Icc 1 N) := by simpa using hjN
    obtain ⟨P, hp, hs⟩ := (score_partition hcard).mp hn
    have hbig := (h P hp).trans (Nat.mul_le_mul_left 10 (card_le_card hs))
    have hsize := (mem_powersetCard.mp hS).2
    omega

theorem zeros_initial {N j k : ℕ} (hk : k ∈ zeros N) (hj : 1 ≤ j) (hjk : j ≤ k) :
    j ∈ zeros N := by
  obtain ⟨hkn, hz⟩ := mem_filter.mp hk
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hj, hjk.trans (mem_Icc.mp hkn).2⟩, ?_⟩
  intro S hS
  by_contra hn
  obtain ⟨f, hf⟩ := (score_ne _ _ _).mp hn
  let r : Fin k → Fin j := fun i => if h : i.val < j then ⟨i.val, h⟩ else ⟨0, hj⟩
  apply ((score_ne _ _ k).mpr ⟨fun i => f (r i), ?_⟩) (hz S hS)
  intro x hx
  obtain ⟨i, hi⟩ := hf x hx
  refine ⟨Fin.castLE hjk i, ?_⟩
  have hr : r (Fin.castLE hjk i) = i := by simp [r, i.isLt]
  change x ∈ (f (r (Fin.castLE hjk i))).val
  rw [hr]
  exact hi

theorem threshold {N k : ℕ} : Green25.Property25 k N ↔ 1 ≤ k ∧ k ≤ #(zeros N) := by
  rw [← mem_zeros]
  constructor
  · intro hk
    have h : Icc 1 k ⊆ zeros N := fun _ hi =>
      zeros_initial hk (mem_Icc.mp hi).1 (mem_Icc.mp hi).2
    exact ⟨(mem_Icc.mp (mem_filter.mp hk).1).1, by simpa using card_le_card h⟩
  · rintro ⟨hk, hcard⟩
    by_contra hn
    have h : zeros N ⊆ Ico 1 k := by
      intro j hj
      exact mem_Ico.mpr ⟨(mem_Icc.mp (mem_filter.mp hj).1).1,
        lt_of_not_ge fun hle => hn (zeros_initial hj hk hle)⟩
    have hle := card_le_card h
    rw [Nat.card_Ico] at hle
    omega

end GreenThreshold

def OMA.answer : Set (ℕ → ℕ) :=
  {k | ∀ᶠ N in atTop, 1 ≤ k N ∧ k N ≤ #(GreenThreshold.zeros N)}

theorem OMA.solution : Green25.green_25.answer = OMA.answer → type_of% @Green25.green_25 := by
  intro h
  rw [h]
  ext k
  exact eventually_congr (Eventually.of_forall fun _ => GreenThreshold.threshold)
