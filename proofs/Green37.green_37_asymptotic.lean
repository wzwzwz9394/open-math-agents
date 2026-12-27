import FormalConjectures.GreensOpenProblems.«37»

/-!
# 等差数列覆盖的有限窗口递推

压缩所有见证数列所跨越的区间后，用固定的转移算子计算可行基数。
对给定的 k、N，每层至多有 2^(N + (k-1)*N) 个不同的可达状态。
最后利用可行基数构成整数区间这一性质得到精确答案。
-/

open Finset

namespace ProgressionTransfer

/- 每个公差 d 只需保留一条等差数列跨过的单位区间。
   全部区间压紧后，所需的格点数至多为下式。 -/
def width (k N : ℕ) : ℕ := (∑ d ∈ Icc 1 N, (k - 1) * d) + 1

/- 从右向左扫描。D 记录尚缺的公差，B 记录右侧窗口中已选的相对位置。
   表中每一项是左侧可选点数的集合。 -/
abbrev Table := Finset ℕ → Finset ℕ → Finset ℕ

def initial : Table := fun D _ => if D = ∅ then {0} else ∅

def pending (k : ℕ) (D S : Finset ℕ) : Finset ℕ :=
  D.filter fun d => ¬ (∀ i ∈ range k, i * d ∈ S)

def window (k N : ℕ) (S : Finset ℕ) : Finset ℕ :=
  S.filter fun j => j < (k - 1) * N

def step (k N : ℕ) (F : Table) : Table := fun D B =>
  let S := B.image Nat.succ
  let next := fun U => F (pending k D U) (window k N U)
  next S ∪ (next (insert 0 S)).image Nat.succ

end ProgressionTransfer

open ProgressionTransfer

noncomputable def OMA.answer (k N : ℕ) : ℝ :=
  ↑(width k N + 1 - ((step k N)^[width k N] initial (Icc 1 N) ∅).card)

namespace ProgressionTransfer

def covers (k n : ℕ) (D A : Finset ℕ) : Prop :=
  ∀ d ∈ D, ∃ a < n, ∀ i ∈ range k, a + i * d ∈ A

def joinAt (n : ℕ) (P S : Finset ℕ) : Finset ℕ :=
  P ∪ S.image (fun j => n + j)

lemma at_boundary {n : ℕ} {P : Finset ℕ} (hP : P ⊆ range n) (S : Finset ℕ) (j : ℕ) :
    n + j ∈ joinAt n P S ↔ j ∈ S := by
  have hn : n + j ∉ P := fun h => (Nat.not_lt_of_ge (Nat.le_add_right n j)) (mem_range.mp (hP h))
  simp [joinAt, hn]

lemma before_boundary {k N n a d i : ℕ} (ha : a < n) (hd : d ≤ N) (hi : i ∈ range k)
    (P S : Finset ℕ) :
    a + i * d ∈ joinAt n P (window k N S) ↔ a + i * d ∈ joinAt n P S := by
  have hi' := mem_range.mp hi
  have hle := Nat.mul_le_mul (show i ≤ k - 1 by omega) hd
  simp only [joinAt, window, mem_union, mem_image, mem_filter]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨j, hj, he⟩
    exact ⟨j, hj.1, he⟩
  · rintro ⟨j, hj, he⟩
    exact ⟨j, ⟨hj, by omega⟩, he⟩

lemma split_boundary {k N n : ℕ} {D P : Finset ℕ}
    (hD : D ⊆ Icc 1 N) (hP : P ⊆ range n) (S : Finset ℕ) :
    covers k (n + 1) D (joinAt n P S) ↔
    covers k n (pending k D S) (joinAt n P (window k N S)) := by
  constructor
  · intro h d hd
    obtain ⟨hd, hmiss⟩ := mem_filter.mp hd
    obtain ⟨a, ha, hseq⟩ := h d hd
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ha) with hal | rfl
    · exact ⟨a, hal, fun i hi =>
        (before_boundary hal (mem_Icc.mp (hD hd)).2 hi P S).mpr (hseq i hi)⟩
    · exact (hmiss fun i hi => (at_boundary hP S _).mp (hseq i hi)).elim
  · intro h d hd
    by_cases hs : ∀ i ∈ range k, i * d ∈ S
    · exact ⟨n, Nat.lt_succ_self n, fun i hi => (at_boundary hP S _).mpr (hs i hi)⟩
    obtain ⟨a, ha, hseq⟩ := h d (mem_filter.mpr ⟨hd, hs⟩)
    exact ⟨a, Nat.lt_succ_of_lt ha, fun i hi =>
      (before_boundary ha (mem_Icc.mp (hD hd)).2 hi P S).mp (hseq i hi)⟩

lemma shift (n : ℕ) (P B : Finset ℕ) :
    joinAt (n+1) P B = joinAt n P (B.image Nat.succ) := by
  simp [joinAt, image_image, add_comm, add_left_comm]
  rfl

lemma shift_insert (n : ℕ) (P B : Finset ℕ) :
    joinAt (n+1) (insert n P) B = joinAt n P (insert 0 (B.image Nat.succ)) := by
  rw [shift]
  simp [joinAt, insert_union, union_insert]

/-- 经过 n 步后，表中恰好记录可以补齐所缺公差的前缀基数。 -/
lemma table_spec (k N n : ℕ) (D B : Finset ℕ) (hD : D ⊆ Icc 1 N) (t : ℕ) :
    t ∈ (step k N)^[n] initial D B ↔
      ∃ P ⊆ range n, P.card = t ∧ covers k n D (joinAt n P B) := by
  induction n generalizing D B t with
  | zero =>
    by_cases he : D = ∅
    · simp [initial, he, covers, eq_comm]
    · obtain ⟨d, hd⟩ := nonempty_iff_ne_empty.mpr he
      have hfalse (A : Finset ℕ) : ¬covers k 0 D A := by
        intro h
        obtain ⟨a, ha, _⟩ := h d hd
        omega
      simp [initial, he, hfalse]
  | succ n ih =>
    have branch (S : Finset ℕ) (u : ℕ) :
        u ∈ (step k N)^[n] initial (pending k D S) (window k N S) ↔
        ∃ P ⊆ range n, P.card = u ∧ covers k (n+1) D (joinAt n P S) := by
      have hsub : pending k D S ⊆ D := filter_subset _ _
      rw [ih _ _ (hsub.trans hD)]
      constructor
      · rintro ⟨P, hP, hc, hv⟩
        exact ⟨P, hP, hc, (split_boundary hD hP S).mpr hv⟩
      · rintro ⟨P, hP, hc, hv⟩
        exact ⟨P, hP, hc, (split_boundary hD hP S).mp hv⟩
    rw [Function.iterate_succ_apply']
    simp only [step, mem_union, mem_image, branch]
    constructor
    · rintro (⟨P, hP, hc, hv⟩ | ⟨u, ⟨P, hP, hc, hv⟩, rfl⟩)
      · exact ⟨P, hP.trans (range_mono (Nat.le_succ n)), hc, by rw [shift]; exact hv⟩
      · have hn : n ∉ P := fun h => (Nat.lt_irrefl n) (mem_range.mp (hP h))
        refine ⟨insert n P, ?_, ?_, ?_⟩
        · rw [range_add_one]
          exact insert_subset_insert n hP
        · rw [card_insert_of_notMem hn, hc]
        · rw [shift_insert]
          exact hv
    · rintro ⟨P, hP, rfl, hv⟩
      rw [range_add_one] at hP
      by_cases hn : n ∈ P
      · have hp := subset_insert_iff.mp hP
        have eq := insert_erase hn
        rw [← eq, shift_insert] at hv
        right
        exact ⟨(P.erase n).card, ⟨P.erase n, hp, rfl, hv⟩, by
          rw [Nat.succ_eq_add_one, ← card_insert_of_notMem (notMem_erase n P), eq]⟩
      · rw [shift] at hv
        exact Or.inl ⟨P, (subset_insert_iff_of_notMem hn).mp hP, rfl, hv⟩

lemma toAP {k n N : ℕ} {A : Finset ℕ} (h : covers k n (Icc 1 N) A) :
    Green37.IsAPCover (A : Set ℕ) N k := by
  intro d hd
  obtain ⟨a, _, ha⟩ := h d (mem_Icc.mpr hd)
  refine ⟨a, ((range k).image (fun i => a + i * d) : Set ℕ), ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact ha i hi
  · rw [ENat.card_coe_set_eq, Set.encard_coe_eq_coe_finsetCard,
      card_image_of_injective _
        (fun _ _ h => Nat.eq_of_mul_eq_mul_right hd.1 (Nat.add_left_cancel h)), card_range]
  · ext x
    simp [smul_eq_mul]

def rankIn (E : Finset ℕ) (x : ℕ) : ℕ := (E.filter (· < x)).card

lemma rank_span {E : Finset ℕ} {a r : ℕ} (h : Ico a (a+r) ⊆ E) :
    rankIn E (a+r) = rankIn E a + r := by
  have he : E.filter (· < a+r) = E.filter (· < a) ∪ Ico a (a+r) := by
    ext x
    simp only [mem_union, mem_filter, mem_Ico]
    constructor
    · rintro ⟨hx, hlt⟩
      by_cases ha : x < a
      · exact Or.inl ⟨hx, ha⟩
      · exact Or.inr ⟨by omega, hlt⟩
    · rintro (⟨hx, hl⟩ | hi)
      · exact ⟨hx, by omega⟩
      · exact ⟨h (mem_Ico.mpr hi), hi.2⟩
  have hd : Disjoint (E.filter (· < a)) (Ico a (a+r)) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    exact (Nat.not_lt.mpr (mem_Ico.mp hy).1) (mem_filter.mp hx).2
  unfold rankIn
  rw [he, card_union_of_disjoint hd, Nat.card_Ico, Nat.add_sub_cancel_left]

/-- 只保留见证数列跨过的单位区间。按保留下来的区间计数，
    每个见证的起点到各项的距离都不变。 -/
lemma compress {k N : ℕ} {A : Finset ℕ} (h : Green37.IsAPCover (A : Set ℕ) N k) :
    ∃ P ⊆ range (width k N), P.card ≤ A.card ∧ covers k (width k N) (Icc 1 N) P := by
  have starts : ∀ d ∈ Icc 1 N, ∃ a : ℕ, ∀ i ∈ range k, a + i * d ∈ A := by
    intro d hd
    obtain ⟨a, s, hs, _, he⟩ := h d (mem_Icc.mp hd)
    refine ⟨a, fun i hi => hs ?_⟩
    rw [he]
    exact ⟨i, by exact_mod_cast mem_range.mp hi, by simp [smul_eq_mul]⟩
  choose! a ha using starts
  let seg := fun d => Ico (a d) (a d + (k - 1) * d)
  let E := (Icc 1 N).biUnion seg
  have hE : E.card ≤ ∑ d ∈ Icc 1 N, (k - 1) * d := by
    calc
      E.card ≤ ∑ d ∈ Icc 1 N, (seg d).card := card_biUnion_le
      _ = _ := by simp [seg]
  have bound (x : ℕ) : rankIn E x < width k N :=
    Nat.lt_succ_of_le ((card_filter_le E (· < x)).trans hE)
  refine ⟨A.image (rankIn E), image_subset_iff.mpr (fun x _ => mem_range.mpr (bound x)),
    card_image_le, ?_⟩
  intro d hd
  refine ⟨rankIn E (a d), bound _, ?_⟩
  intro i hi
  have hi' := mem_range.mp hi
  have hle := Nat.mul_le_mul_right d (show i ≤ k - 1 by omega)
  have hseg : Ico (a d) (a d + i * d) ⊆ E := by
    intro x hx
    obtain ⟨hl, hu⟩ := mem_Ico.mp hx
    exact mem_biUnion.mpr ⟨d, hd, mem_Ico.mpr ⟨hl, hu.trans_le (Nat.add_le_add_left hle _)⟩⟩
  rw [← rank_span hseg]
  exact mem_image_of_mem _ (ha d hd i hi)

lemma optimum (k N : ℕ) :
    ∃ P ⊆ range (width k N), P.card ≤ Green37.m N k ∧
      covers k (width k N) (Icc 1 N) P := by
  have hex : {t | ∃ A : Finset ℕ, A.card = t ∧ Green37.IsAPCover (A : Set ℕ) N k}.Nonempty := by
    refine ⟨_, range (k * N + 1), rfl, toAP (n := 1) ?_⟩
    intro d hd
    refine ⟨0, by decide, ?_⟩
    intro i hi
    rw [zero_add]
    exact mem_range.mpr (Nat.lt_succ_of_le
      (Nat.mul_le_mul (mem_range.mp hi).le (mem_Icc.mp hd).2))
  obtain ⟨A, hc, hA⟩ := Nat.sInf_mem hex
  obtain ⟨P, hp, hle, hv⟩ := compress hA
  exact ⟨P, hp, hle.trans_eq hc, hv⟩

lemma final_table (k N : ℕ) :
    (step k N)^[width k N] initial (Icc 1 N) ∅ = Icc (Green37.m N k) (width k N) := by
  ext t
  rw [table_spec _ _ _ _ _ (Subset.refl _), mem_Icc]
  simp only [joinAt, image_empty, union_empty]
  constructor
  · rintro ⟨P, hp, rfl, hv⟩
    exact ⟨Nat.sInf_le ⟨P, rfl, toAP hv⟩, (card_le_card hp).trans_eq (card_range _)⟩
  · rintro ⟨hl, hu⟩
    obtain ⟨P, hp, hle, hv⟩ := optimum k N
    obtain ⟨Q, hpq, hq, hc⟩ := exists_subsuperset_card_eq hp (hle.trans hl)
      (hu.trans_eq (card_range _).symm)
    refine ⟨Q, hq, hc, ?_⟩
    intro d hd
    obtain ⟨a, ha, hs⟩ := hv d hd
    exact ⟨a, ha, fun i hi => hpq (hs i hi)⟩

end ProgressionTransfer

theorem OMA.solution : Green37.green_37_asymptotic.answer = OMA.answer →
    type_of% @Green37.green_37_asymptotic := by
  intro h
  rw [h]
  intro k
  apply Filter.Eventually.of_forall
  intro N
  obtain ⟨P, hp, _, hv⟩ := optimum k N
  have hm : Green37.m N k ≤ P.card := Nat.sInf_le ⟨P, rfl, toAP hv⟩
  have hw := hm.trans ((card_le_card hp).trans_eq (card_range _))
  unfold OMA.answer
  rw [final_table, Nat.card_Icc, Nat.sub_sub_self (by omega)]
