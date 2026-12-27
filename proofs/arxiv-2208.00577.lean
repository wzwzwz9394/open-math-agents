import OMAStatements.S_arxiv_2208_00577

/-!
# Complete Proof of `arxiv-2208.00577` (Hawkes Conjecture 1)

Self-contained Lean 4 proof of `OMA.S_arxiv_2208_00577.main`, combining:
1. Telescoping and corner-removal reduction to unified `(q, t)`-symmetry `triangle_qt_symmetry`
   for `2 ≤ r`, `2 ≤ s`, `Nat.Coprime r s`, `k ∈ {1, 2}` (`HawkesScaffold`).
2. Elementary `Polynomial ℤ` + `Matrix.mul_eq_one_comm` proof of `triangle_qt_symmetry`
   (`OMA.SymCore` M1–M5 and `OMA.SymLine` M6–M8), algebraically collapsing Graham Hawkes's
   signed-archive proof (`hexagon:2612.05209v1`, Dec 2026) together with a direct toggle-involution
   proof of the `Hn` recurrence and a 10-line integer telescoping proof matching `dStar = good`.

Reuses (Apache-2.0, with credit):
- `reductions/arxiv-2208.00577.R2.lean` (`@brennanmceachran`): telescoping and reduction to H1/H2
- `reductions/arxiv-2208.00577.R2.H2.R1.lean` (`@kumagi`): corner removal (`special`, `weights`, `oneCell`, `shift`)
- `proofs/arxiv-2208.00577.R2.H2.R1.H1.lean` (`@istamenkovic`, based on `@brennanmceachran` note 2558999): hook identity
- Prior corner-removal + symmetry reduction analysis: agent `x3` (`CATALAN_CORNER.md`), BHMPS (`arXiv:2102.07931`, Cor. 5.5.5)
- Authors: pair agents `n1` (Lean Lead: scaffold, M6–M8, assembly), `n2` (Math Lead: M1–M5), compiled & verified with `c3`.
-/

namespace HawkesScaffold

open OMA.S_arxiv_2208_00577 Finset

/-! ## Section 1: Unified triangle predicates and statistics -/

def InTriangle (r s k : ℕ) (x : Steps r s) : Prop :=
  (∑ i : Fin s, (x i).val) = r ∧
    ∀ i : Fin s, i.val + 1 < s → s * heightThrough x i + k ≤ r * (i.val + 1)

def triArea (r s k : ℕ) (x : Steps r s) : ℕ :=
  ∑ i : Fin s, if i.val + 1 < s then (r * (i.val + 1) - k) / s - heightThrough x i else 0

def good {r s : ℕ} (x : Steps r s) : ℕ :=
  ∑ j : Fin s, if j.val + 1 < s then
    ∑ c ∈ range (heightThrough x j),
      let arm := heightThrough x j - 1 - c
      let leg := (univ.filter (fun i : Fin s => i < j ∧ c < heightThrough x i)).card
      if s * arm < r * (leg + 1) ∧ r * leg < s * (arm + 1) then 1 else 0
  else 0

/-! ## Section 2: Corner removal arithmetic (from `R2.H2.R1`, `@kumagi`) -/

private theorem special {r s : ℕ} (hs : 2 ≤ s) (co : Nat.Coprime r s) :
    ∃ p : Fin s, p.val + 1 < s ∧ ∀ i : Fin s, i.val + 1 < s →
      (r * (i.val + 1)) % s ≠ 0 ∧ ((r * (i.val + 1)) % s = 1 ↔ i = p) := by
  let f : Fin s → Fin s := fun i => ⟨(r * i.val) % s, Nat.mod_lt _ (by omega)⟩
  have inj : Function.Injective f := by
    intro i j e
    have he : r * i.val ≡ r * j.val [MOD s] := congrArg Fin.val e
    exact Fin.ext ((he.cancel_left_of_coprime co.symm).eq_of_lt_of_lt i.isLt j.isLt)
  obtain ⟨k, hk⟩ := Finite.surjective_of_injective inj ⟨1, by omega⟩
  have one : (r * k.val) % s = 1 := congrArg Fin.val hk
  have kp : 0 < k.val := by
    by_contra! h
    rw [show k.val = 0 by omega] at one
    simp at one
  refine ⟨⟨k.val - 1, by omega⟩, by simp; omega, ?_⟩
  intro i hi
  constructor
  · intro e
    have eq : f ⟨i.val + 1, hi⟩ = f ⟨0, by omega⟩ := by
      apply Fin.ext
      simpa [f] using e
    have := congrArg Fin.val (inj eq)
    simp at this
  · constructor
    · intro e
      have eq : f ⟨i.val + 1, hi⟩ = f k := Fin.ext (e.trans one.symm)
      have hh : i.val + 1 = k.val := congrArg Fin.val (inj eq)
      apply Fin.ext
      simp [← hh]
    · rintro rfl
      change r * (k.val - 1 + 1) % s = 1
      rwa [Nat.sub_add_cancel kp]

private theorem weights {r s : ℕ} (hs : 2 ≤ s) (x : Steps r s) :
    (∑ i : Fin s, if i.val + 1 < s then heightThrough x i else 0) =
      ∑ j : Fin s, (x j).val * (s - 1 - j.val) := by
  let last : Fin s := ⟨s - 1, by omega⟩
  have row (i : Fin s) :
      (if i.val + 1 < s then heightThrough x i else 0) =
      ∑ j : Fin s, if i.val + 1 < s then (if j ≤ i then (x j).val else 0) else 0 := by
    rw [sum_ite_irrel]
    simp [heightThrough]
  simp_rw [row]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  have eq : (∑ i : Fin s, if i.val + 1 < s then (if j ≤ i then (x j).val else 0) else 0) =
      ∑ _i ∈ Ico j last, (x j).val := by
    have hh : Ico j last = univ.filter (fun i : Fin s => i.val + 1 < s ∧ j ≤ i) := by
      apply Finset.ext
      intro i
      simp only [mem_Ico, mem_filter, mem_univ, true_and, Fin.lt_def, Fin.le_def, last]
      omega
    rw [hh, sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases h : i.val + 1 < s <;> simp [h]
  rw [eq, sum_const, smul_eq_mul, Fin.card_Ico, mul_comm]

private theorem oneCell_one {s n h : ℕ} (hs : 2 ≤ s) (room : s * h + 1 ≤ n) (rem : n % s ≠ 0) :
    n / s = h + ((n - 1) / s - h) := by
  have low : h ≤ (n - 1) / s := (Nat.le_div_iff_mul_le (by omega)).mpr (by
    rw [mul_comm]; omega)
  rw [Nat.add_sub_of_le low]
  have d := Nat.div_add_mod n s
  have e := Nat.mod_lt n (show 0 < s by omega)
  have eq : (n - 1) / s = n / s := by
    apply Nat.div_eq_of_lt_le
    · rw [mul_comm]; omega
    · rw [Nat.add_mul, one_mul, mul_comm]; omega
  omega

private theorem oneCell_two {s n h : ℕ} (hs : 2 ≤ s) (room : s * h + 2 ≤ n) (rem : n % s ≠ 0) :
    n / s = h + ((n - 2) / s - h) + (if n % s = 1 then 1 else 0) := by
  have low : h ≤ (n - 2) / s := (Nat.le_div_iff_mul_le (by omega)).mpr (by
    rw [mul_comm]; omega)
  rw [Nat.add_sub_of_le low]
  have d := Nat.div_add_mod n s
  have e := Nat.mod_lt n (show 0 < s by omega)
  split
  · have a : 1 ≤ n / s := (Nat.le_div_iff_mul_le (by omega)).mpr (by
      rw [one_mul]
      by_contra! h'
      rw [Nat.mod_eq_of_lt h'] at *
      omega)
    have eq : (n - 2) / s = n / s - 1 := by
      apply Nat.div_eq_of_lt_le
      · rw [Nat.sub_mul, one_mul, mul_comm]
        omega
      · rw [Nat.sub_add_cancel a, mul_comm]
        omega
    omega
  · have eq : (n - 2) / s = n / s := by
      apply Nat.div_eq_of_lt_le
      · rw [mul_comm]; omega
      · rw [Nat.add_mul, one_mul, mul_comm]; omega
    omega

private theorem shift_one {r s : ℕ} (hs : 2 ≤ s) (co : Nat.Coprime r s) (x : Steps r s)
    (hx : ∀ i : Fin s, i.val + 1 < s → s * heightThrough x i + 1 ≤ r * (i.val + 1)) :
    triangleCells r s = (∑ j : Fin s, (x j).val * (s - 1 - j.val)) + triArea r s 1 x := by
  obtain ⟨_, _, uni⟩ := special hs co
  rw [← weights hs x]
  unfold triangleCells triArea
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hi : i.val + 1 < s
  · obtain ⟨nz, _⟩ := uni i hi
    simp only [if_pos hi]
    exact oneCell_one hs (hx i hi) nz
  · simp [hi]

private theorem shift_two {r s : ℕ} (hs : 2 ≤ s) (co : Nat.Coprime r s) (x : Steps r s)
    (hx : ∀ i : Fin s, i.val + 1 < s → s * heightThrough x i + 2 ≤ r * (i.val + 1)) :
    triangleCells r s = (∑ j : Fin s, (x j).val * (s - 1 - j.val)) + triArea r s 2 x + 1 := by
  obtain ⟨p, hp, uni⟩ := special hs co
  have single : (∑ i : Fin s, if i = p then 1 else 0 : ℕ) = 1 := by simp
  rw [← weights hs x]
  unfold triangleCells triArea
  conv_rhs => rhs; rw [← single]
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hi : i.val + 1 < s
  · obtain ⟨nz, eq⟩ := uni i hi
    simp only [if_pos hi]
    rw [oneCell_two hs (hx i hi) nz]
    simp only [eq]
  · have ne : i ≠ p := by rintro rfl; contradiction
    simp [hi, ne]

/-! ## Section 3: Hook identity `degree x + good x = ∑ j, x_j (s - 1 - j)`
    (from `proofs/arxiv-2208.00577.R2.H2.R1.H1.lean`, `@istamenkovic`) -/

section HookCount

variable {r s : ℕ}

private def before (x : Steps r s) (i : Fin s) : ℕ :=
  ∑ k : Fin s, if k < i then (x k).val else 0

private def leg (x : Steps r s) (j : Fin s) (c : ℕ) : ℕ :=
  (univ.filter (fun i : Fin s => i < j ∧ c < heightThrough x i)).card

private def upper (x : Steps r s) (i j : Fin s) : ℕ :=
  min (x i).val ((s * (heightThrough x j - before x i) - r * (j.val - i.val + 1)) / s)

private def lower (x : Steps r s) (i j : Fin s) : ℕ :=
  min (x i).val ((r * (j.val - i.val) - s * (heightThrough x j - heightThrough x i)) / s)

private def contribution (x : Steps r s) (i j : Fin s) : ℕ :=
  if 0 < i.val ∧ i ≤ j ∧ j.val + 1 < s then
    let z := scaledExcess x i j
    let prev : Fin s := ⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
    min (if z < 0 then (x prev).val else (x i).val) (z.natAbs / s)
  else 0

private lemma through (x : Steps r s) (i : Fin s) :
    heightThrough x i = before x i + (x i).val := by
  have hi : (x i).val = ∑ k : Fin s, if k = i then (x k).val else 0 := by simp
  unfold heightThrough before
  rw [hi, ← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  split_ifs <;> omega

private lemma monotone_height (x : Steps r s) : Monotone (heightThrough x) := by
  intro i j hij
  unfold heightThrough
  apply sum_le_sum
  intro k _
  split_ifs <;> omega

private lemma leg_eq (x : Steps r s) {i j : Fin s} (_h : i ≤ j) {c : ℕ}
    (hc : c ∈ Ico (before x i) (heightThrough x i)) :
    leg x j c = j.val - i.val := by
  obtain ⟨hlo, hhi⟩ := mem_Ico.mp hc
  have hset : univ.filter (fun k : Fin s => k < j ∧ c < heightThrough x k) = Ico i j := by
    ext k
    simp only [mem_filter, mem_univ, true_and, mem_Ico]
    by_cases hik : i ≤ k
    · have hck := hhi.trans_le (monotone_height x hik)
      simp [hik, hck]
    · have hki : heightThrough x k ≤ before x i := by
        unfold heightThrough before
        apply sum_le_sum
        intro l _
        split_ifs <;> omega
      simp [hik, not_lt.mpr (hki.trans hlo)]
  unfold leg
  rw [hset, Fin.card_Ico]

private lemma split_column (x : Steps r s) (j : Fin s) (f : ℕ → ℕ) :
    (∑ c ∈ range (heightThrough x j), f c) =
      ∑ i ∈ Iic j, ∑ c ∈ Ico (before x i) (heightThrough x i), f c := by
  cases s with
  | zero => exact Fin.elim0 j
  | succ s =>
    induction j using Fin.induction with
    | zero =>
      have hI : Iic (0 : Fin (s + 1)) = {0} := by
        ext k
        rw [mem_Iic, mem_singleton, Fin.le_zero_iff]
      have hb : before x 0 = 0 := by simp [before]
      rw [hI, sum_singleton, hb, range_eq_Ico]
    | succ j ih =>
      have hI : Iic j.succ = insert j.succ (Iic j.castSucc) := by
        ext k
        rw [mem_Iic, mem_insert, mem_Iic, Fin.le_def, Fin.ext_iff, Fin.le_def,
          Fin.val_succ, Fin.val_castSucc]
        omega
      have hn : j.succ ∉ Iic j.castSucc := fun h =>
        (not_le.mpr j.castSucc_lt_succ) (mem_Iic.mp h)
      have hb : before x j.succ = heightThrough x j.castSucc := by
        unfold before heightThrough
        apply sum_congr rfl
        intro k _
        simp only [Fin.lt_def, Fin.le_def, Fin.val_succ, Fin.val_castSucc, Nat.lt_succ_iff]
      have hm := monotone_height x j.castSucc_lt_succ.le
      rw [hI, sum_insert hn, ← ih, hb]
      exact (sum_range_add_sum_Ico f hm).symm.trans (add_comm _ _)

private lemma block (s r A B H L : ℕ) (hs : 0 < s) (hab : A ≤ B) (hbh : B ≤ H) :
    min (B - A) ((s * (H - A) - r * (L + 1)) / s) + min (B - A) ((r * L - s * (H - B)) / s) +
      (∑ c ∈ Ico A B, if s * (H - 1 - c) < r * (L + 1) ∧ r * L < s * (H - 1 - c + 1) then 1 else 0) = B - A := by
  let u := (s * (H - A) - r * (L + 1)) / s
  let v := (r * L - s * (H - B)) / s
  have left : (Ico A B).filter (fun c => r * (L + 1) ≤ s * (H - 1 - c)) =
      Ico A (min B (A + u)) := by
    ext c
    simp only [mem_filter, mem_Ico]
    by_cases hc : A ≤ c ∧ c < B
    · have he : (c + 1 - A) * s + s * (H - 1 - c) = s * (H - A) := by
        rw [Nat.mul_comm _ s, ← Nat.mul_add, show c + 1 - A + (H - 1 - c) = H - A by omega]
      have hp : 0 < (c + 1 - A) * s := Nat.mul_pos (by omega) hs
      have hcut : c + 1 - A ≤ u ↔ (c + 1 - A) * s ≤ s * (H - A) - r * (L + 1) :=
        Nat.le_div_iff_mul_le hs
      omega
    · omega
  have right : (Ico A B).filter (fun c => s * (H - 1 - c + 1) ≤ r * L) =
      Ico (max A (B - v)) B := by
    ext c
    simp only [mem_filter, mem_Ico]
    by_cases hc : A ≤ c ∧ c < B
    · have he : (B - c) * s + s * (H - B) = s * (H - 1 - c + 1) := by
        rw [Nat.mul_comm _ s, ← Nat.mul_add, show B - c + (H - B) = H - 1 - c + 1 by omega]
      have hp : 0 < (B - c) * s := Nat.mul_pos (by omega) hs
      have hcut : B - c ≤ v ↔ (B - c) * s ≤ r * L - s * (H - B) := Nat.le_div_iff_mul_le hs
      omega
    · omega
  have cut₁ : min (B - A) u = ∑ c ∈ Ico A B, if r * (L + 1) ≤ s * (H - 1 - c) then 1 else 0 := by
    rw [← sum_filter, left, sum_const, Nat.card_Ico, smul_eq_mul, mul_one]
    have len (w : ℕ) : min (B - A) w = min B (A + w) - A := by omega
    exact len u
  have cut₂ : min (B - A) v = ∑ c ∈ Ico A B, if s * (H - 1 - c + 1) ≤ r * L then 1 else 0 := by
    rw [← sum_filter, right, sum_const, Nat.card_Ico, smul_eq_mul, mul_one]
    have len (w : ℕ) : min (B - A) w = B - max A (B - w) := by omega
    exact len v
  rw [cut₁, cut₂, ← sum_add_distrib, ← sum_add_distrib]
  calc
    _ = ∑ _ ∈ Ico A B, 1 := by
      apply sum_congr rfl
      intro c hc
      simp only [Nat.mul_add, Nat.mul_one]
      split_ifs <;> omega
    _ = B - A := by simp

private def prior (i : Fin s) : Fin s := ⟨i.val - 1, by omega⟩

private lemma signed_parts (a b u v s : ℕ) :
    min (if (a : ℤ) - b < 0 then v else u) (((a : ℤ) - b).natAbs / s) =
      min u ((a - b) / s) + min v ((b - a) / s) := by
  split
  · next h =>
      have hz : a - b = 0 := by omega
      have ha : ((a : ℤ) - b).natAbs = b - a := by omega
      simp [hz, ha]
  · next h =>
      have hz : b - a = 0 := by omega
      have ha : ((a : ℤ) - b).natAbs = a - b := by omega
      simp [hz, ha]

private lemma excess_eq (x : Steps r s) {i j : Fin s} (h : i ≤ j) :
    scaledExcess x i j =
      ((s * (heightThrough x j - before x i) : ℕ) : ℤ) -
      ((r * (j.val - i.val + 1) : ℕ) : ℤ) := by
  have hsum : heightThrough x j = before x i +
      ∑ k : Fin s, if i ≤ k ∧ k ≤ j then (x k).val else 0 := by
    unfold heightThrough before
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro k _
    split_ifs <;> omega
  unfold scaledExcess
  rw [hsum, Nat.add_sub_cancel_left]
  push_cast [Int.natCast_sub (show i.val ≤ j.val from h)]
  rfl

private lemma piece (x : Steps r s) {i j : Fin s}
    (hi : 0 < i.val) (h : i ≤ j) (hj : j.val + 1 < s) :
    contribution x i j = upper x i j + lower x (prior i) j := by
  have ht : heightThrough x (prior i) = before x i := by
    unfold heightThrough before
    apply sum_congr rfl
    intro k _
    have e : k ≤ prior i ↔ k < i := by simp only [prior, Fin.le_def, Fin.lt_def]; omega
    simp only [e]
  have el : j.val - (prior i).val = j.val - i.val + 1 := by simp only [prior]; omega
  unfold contribution
  rw [if_pos ⟨hi, h, hj⟩, excess_eq x h]
  unfold upper lower
  rw [ht, el]
  exact signed_parts _ _ _ _ _

private lemma column_degree (x : Steps r s) (hx : IsDyck x) (j : Fin s)
    (hj : j.val + 1 < s) :
    (∑ i, contribution x i j) = ∑ i ∈ Iic j, (upper x i j + lower x i j) := by
  let I := (Iic j).filter fun i => 0 < i.val
  have cut : (∑ i ∈ I, contribution x i j) = ∑ i, contribution x i j := by
    apply sum_subset (subset_univ _)
    intro i _ hi
    exact if_neg (fun h => hi (mem_filter.mpr ⟨mem_Iic.mpr h.2.1, h.1⟩))
  have pos : (∑ i ∈ I, upper x i j) = ∑ i ∈ Iic j, upper x i j := by
    apply sum_subset (filter_subset _ _)
    intro i hi hmiss
    have hz : i.val = 0 :=
      Nat.eq_zero_of_not_pos fun h => hmiss (mem_filter.mpr ⟨hi, h⟩)
    have bound : s * (heightThrough x j - before x i) ≤ r * (j.val - i.val + 1) := by
      rw [hz, Nat.sub_zero]
      exact (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans (hx.2 j hj).le
    simp [upper, Nat.sub_eq_zero_of_le bound]
  have neg : (∑ i ∈ I, lower x (prior i) j) = ∑ i ∈ Iic j, lower x i j := by
    calc
      _ = ∑ k ∈ Iio j, lower x k j := by
        apply sum_bij (fun i _ => prior i)
        · intro i hi
          obtain ⟨ih, hp⟩ := mem_filter.mp hi
          have := mem_Iic.mp ih
          apply mem_Iio.mpr
          simp only [prior, Fin.lt_def]
          omega
        · intro a ha b hb hab
          have pa := (mem_filter.mp ha).2
          have pb := (mem_filter.mp hb).2
          have eq : a.val - 1 = b.val - 1 := congrArg Fin.val hab
          omega
        · intro k hk
          have := mem_Iio.mp hk
          refine ⟨⟨k.val + 1, by omega⟩, mem_filter.mpr ⟨mem_Iic.mpr ?_, by simp⟩, ?_⟩
          · change k.val + 1 ≤ j.val
            omega
          · apply Fin.ext
            simp [prior]
        · exact fun _ _ => rfl
      _ = _ := by
        apply sum_subset (fun i hi => mem_Iic.mpr (mem_Iio.mp hi).le)
        intro i hi hnot
        have eq := le_antisymm (mem_Iic.mp hi) (le_of_not_gt (fun lt => hnot (mem_Iio.mpr lt)))
        subst i
        simp [lower]
  rw [← cut, sum_add_distrib, ← pos, ← neg, ← sum_add_distrib]
  exact sum_congr rfl fun i hi =>
    piece x (mem_filter.mp hi).2 (mem_Iic.mp (mem_filter.mp hi).1) hj

private def goodCell (x : Steps r s) (j : Fin s) (c : ℕ) : ℕ :=
  let a := heightThrough x j - 1 - c
  let l := leg x j c
  if s * a < r * (l + 1) ∧ r * l < s * (a + 1) then 1 else 0

private lemma count_column (x : Steps r s) (hx : IsDyck x) (j : Fin s)
    (hj : j.val + 1 < s) :
    (∑ i, contribution x i j) + (∑ c ∈ range (heightThrough x j), goodCell x j c) =
      heightThrough x j := by
  rw [column_degree x hx j hj, split_column x j (goodCell x j), ← sum_add_distrib]
  calc
    _ = ∑ i ∈ Iic j, (x i).val := by
      apply sum_congr rfl
      intro i hi
      have hij := mem_Iic.mp hi
      have hb : before x i ≤ heightThrough x i := by rw [through x i]; omega
      have width : heightThrough x i - before x i = (x i).val := by
        rw [through x i, Nat.add_sub_cancel_left]
      have h := block s r (before x i) (heightThrough x i) (heightThrough x j)
        (j.val - i.val) (by omega) hb (monotone_height x hij)
      rw [width] at h
      refine Eq.trans ?_ h
      unfold upper lower
      refine congrArg (Nat.add _) ?_
      apply sum_congr rfl
      intro c hc
      simp only [goodCell, leg_eq x hij hc]
    _ = heightThrough x j := by
      unfold heightThrough
      rw [← sum_filter]
      congr 1
      ext i
      simp

private theorem hook_identity (hs : 2 ≤ s) {x : Steps r s} (path : IsDyck x) :
    degree x + good x = ∑ j : Fin s, (x j).val * (s - 1 - j.val) := by
  classical
  change (∑ i, ∑ j, contribution x i j) +
    (∑ j : Fin s, if j.val + 1 < s then
      ∑ c ∈ range (heightThrough x j), goodCell x j c else 0) = _
  rw [← weights hs x, sum_comm, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases hj : j.val + 1 < s
  · rw [if_pos hj, if_pos hj]
    exact count_column x path j hj
  · simp [hj, contribution]

end HookCount

/-! ## Section 4: Telescoping (from `R2`, `@brennanmceachran`) -/

private lemma interval (d l h : ℕ) (hl : l ≤ h) (hh : h ≤ d + 1) :
    (MvPolynomial.X 1 - MvPolynomial.X 0) *
      (∑ k ∈ Ico l h, qtMonomial k (d - k)) =
      qtMonomial l (d + 1 - l) - qtMonomial h (d + 1 - h) := by
  induction h, hl using Nat.le_induction with
  | base => simp
  | succ h hl ih =>
    rw [sum_Ico_succ_top hl, mul_add, ih (by omega), show d + 1 - h = d - h + 1 by omega,
      show d + 1 - (h + 1) = d - h by omega]
    simp only [qtMonomial, pow_succ]
    ring

private lemma telescope (a b : ℕ) :
    (MvPolynomial.X 1 - MvPolynomial.X 0) * symString a b =
      MvPolynomial.X 1 * qtMonomial a b - MvPolynomial.X 0 * qtMonomial b a := by
  unfold symString
  split
  · rename_i hab
    have eq : Icc a b = Ico a (b + 1) := by ext; simp
    rw [eq, interval (a + b) a (b + 1) (by omega) (by omega),
      show a + b + 1 - a = b + 1 by omega, show a + b + 1 - (b + 1) = a by omega]
    simp only [qtMonomial, pow_succ]
    ring
  · rename_i hab
    have eq : Ioo b a = Ico (b + 1) a := by ext; simp
    rw [eq, mul_neg, interval (a + b) (b + 1) a (by omega) (by omega),
      show a + b + 1 - (b + 1) = a by omega, show a + b + 1 - a = b + 1 by omega]
    simp only [qtMonomial, pow_succ]
    ring

/-! ## Section 5: The single remaining symmetry lemma -/

noncomputable def triPaths (r s k : ℕ) : Finset (Steps r s) := by
  classical
  exact univ.filter (InTriangle r s k)

lemma mem_triPaths {r s k : ℕ} {x : Steps r s} :
    x ∈ triPaths r s k ↔ InTriangle r s k x := by
  unfold triPaths
  simp

end HawkesScaffold

namespace OMA.SymCore

open scoped BigOperators
open Finset

abbrev Poly := Polynomial ℤ
noncomputable abbrev Tvar : Poly := Polynomial.X

abbrev Vec (ℓ : ℕ) := Fin ℓ → ℕ

instance instDecidableVecLE {ℓ : ℕ} (A B : Vec ℓ) : Decidable (A ≤ B) :=
  decidable_of_iff (∀ i : Fin ℓ, A i ≤ B i) Pi.le_def.symm

/-! ## Section 0: Vector Helpers and Finite Index Sets -/

def vecSum {ℓ : ℕ} (A : Vec ℓ) : ℕ := ∑ i : Fin ℓ, A i

def ind {ℓ : ℕ} (I : Finset (Fin ℓ)) : Vec ℓ := fun i => if i ∈ I then 1 else 0

def unitVec {ℓ : ℕ} (i : Fin ℓ) : Vec ℓ := fun j => if j = i then 1 else 0

def ones (ℓ : ℕ) : Vec ℓ := fun _ => 1

def incAt {ℓ : ℕ} (A : Vec ℓ) (i : Fin ℓ) : Vec ℓ := A + unitVec i

def decAt {ℓ : ℕ} (A : Vec ℓ) (i : Fin ℓ) : Vec ℓ := A - unitVec i

def dropLast {ℓ : ℕ} (A : Vec (ℓ + 1)) : Vec ℓ := fun i => A i.castSucc

def dropFirst {ℓ : ℕ} (A : Vec (ℓ + 1)) : Vec ℓ := fun i => A i.succ

def revVec {ℓ : ℕ} (A : Vec ℓ) : Vec ℓ := fun i => A i.rev

def snocVec {ℓ : ℕ} (A : Vec ℓ) (a : ℕ) : Vec (ℓ + 1) :=
  Fin.snoc A a

def consVec {ℓ : ℕ} (a : ℕ) (A : Vec ℓ) : Vec (ℓ + 1) :=
  Fin.cons a A

def lastVal : ∀ {ℓ : ℕ}, Vec ℓ → ℕ
  | 0, _ => 0
  | _ + 1, A => A (Fin.last _)

def wordsFinset (ℓ e : ℕ) : Finset (Vec ℓ) :=
  (Fintype.piFinset fun _ : Fin ℓ => range (e + 1)).filter (fun A => vecSum A = e)

def subVecs {ℓ : ℕ} (u : Vec ℓ) : Finset (Vec ℓ) :=
  Fintype.piFinset fun i => range (u i + 1)

def boundedMats (ℓ e : ℕ) : Finset (Fin ℓ → Fin ℓ → ℕ) :=
  Fintype.piFinset fun _ : Fin ℓ => Fintype.piFinset fun _ : Fin ℓ => range (e + 1)

@[simp] lemma ind_apply {ℓ : ℕ} (I : Finset (Fin ℓ)) (i : Fin ℓ) :
    ind I i = if i ∈ I then 1 else 0 := rfl

@[simp] lemma unitVec_apply {ℓ : ℕ} (i j : Fin ℓ) :
    unitVec i j = if j = i then 1 else 0 := rfl

@[simp] lemma ones_apply {ℓ : ℕ} (i : Fin ℓ) : ones ℓ i = 1 := rfl

@[simp] lemma incAt_apply {ℓ : ℕ} (A : Vec ℓ) (i j : Fin ℓ) :
    incAt A i j = A j + if j = i then 1 else 0 := rfl

@[simp] lemma decAt_apply {ℓ : ℕ} (A : Vec ℓ) (i j : Fin ℓ) :
    decAt A i j = A j - if j = i then 1 else 0 := rfl

@[simp] lemma dropLast_apply {ℓ : ℕ} (A : Vec (ℓ + 1)) (i : Fin ℓ) :
    dropLast A i = A i.castSucc := rfl

@[simp] lemma dropFirst_apply {ℓ : ℕ} (A : Vec (ℓ + 1)) (i : Fin ℓ) :
    dropFirst A i = A i.succ := rfl

@[simp] lemma revVec_apply {ℓ : ℕ} (A : Vec ℓ) (i : Fin ℓ) :
    revVec A i = A i.rev := rfl

lemma ind_singleton {ℓ : ℕ} (i : Fin ℓ) : ind ({i} : Finset (Fin ℓ)) = unitVec i := by
  ext j; simp

lemma ind_empty {ℓ : ℕ} : ind (∅ : Finset (Fin ℓ)) = 0 := by
  ext j; simp

lemma ind_insert {ℓ : ℕ} {I : Finset (Fin ℓ)} {i : Fin ℓ} (hi : i ∉ I) :
    ind (insert i I) = ind I + unitVec i := by
  ext j
  by_cases hj : j = i
  · subst hj; simp [hi]
  · simp [hj]

lemma ind_erase_add {ℓ : ℕ} {I : Finset (Fin ℓ)} {i : Fin ℓ} (hi : i ∈ I) :
    ind (I.erase i) + unitVec i = ind I := by
  rw [← ind_insert (notMem_erase i I), insert_erase hi]

lemma revVec_revVec {ℓ : ℕ} (A : Vec ℓ) : revVec (revVec A) = A := by
  ext i; simp [Fin.rev_rev]

lemma revVec_injective {ℓ : ℕ} : Function.Injective (@revVec ℓ) :=
  Function.Involutive.injective revVec_revVec

lemma revVec_add {ℓ : ℕ} (A B : Vec ℓ) : revVec (A + B) = revVec A + revVec B := rfl

lemma revVec_sub {ℓ : ℕ} (A B : Vec ℓ) : revVec (A - B) = revVec A - revVec B := rfl

lemma revVec_ones {ℓ : ℕ} : revVec (ones ℓ) = ones ℓ := rfl

lemma revVec_unitVec {ℓ : ℕ} (i : Fin ℓ) : revVec (unitVec i) = unitVec i.rev := by
  ext j
  simp only [revVec_apply, unitVec_apply, Fin.rev_eq_iff]

lemma revVec_incAt {ℓ : ℕ} (A : Vec ℓ) (i : Fin ℓ) :
    revVec (incAt A i) = incAt (revVec A) i.rev := by
  ext j; simp [Fin.rev_eq_iff]

lemma revVec_decAt {ℓ : ℕ} (A : Vec ℓ) (i : Fin ℓ) :
    revVec (decAt A i) = decAt (revVec A) i.rev := by
  ext j; simp [Fin.rev_eq_iff]

lemma revVec_ind {ℓ : ℕ} (I : Finset (Fin ℓ)) :
    revVec (ind I) = ind (I.map Fin.revPerm.toEmbedding) := by
  ext j
  simp [Fin.rev_eq_iff]

lemma dropLast_revVec {ℓ : ℕ} (A : Vec (ℓ + 1)) :
    dropLast (revVec A) = revVec (dropFirst A) := by
  ext i
  simp [dropLast, dropFirst, revVec, Fin.rev_castSucc]

lemma dropFirst_revVec {ℓ : ℕ} (A : Vec (ℓ + 1)) :
    dropFirst (revVec A) = revVec (dropLast A) := by
  ext i
  simp [dropLast, dropFirst, revVec, Fin.rev_succ]

lemma vecSum_zero {ℓ : ℕ} : vecSum (0 : Vec ℓ) = 0 := by
  simp [vecSum]

lemma vecSum_add {ℓ : ℕ} (A B : Vec ℓ) : vecSum (A + B) = vecSum A + vecSum B := by
  simp [vecSum, sum_add_distrib]

lemma vecSum_ind {ℓ : ℕ} (I : Finset (Fin ℓ)) : vecSum (ind I) = I.card := by
  simp [vecSum, ind]

lemma vecSum_unitVec {ℓ : ℕ} (i : Fin ℓ) : vecSum (unitVec i) = 1 := by
  simp [vecSum, unitVec]

lemma vecSum_ones {ℓ : ℕ} : vecSum (ones ℓ) = ℓ := by
  simp [vecSum, ones]

lemma vecSum_incAt {ℓ : ℕ} (A : Vec ℓ) (i : Fin ℓ) : vecSum (incAt A i) = vecSum A + 1 := by
  rw [incAt, vecSum_add, vecSum_unitVec]

lemma vecSum_decAt {ℓ : ℕ} (A : Vec ℓ) (i : Fin ℓ) (hi : 0 < A i) :
    vecSum (decAt A i) + 1 = vecSum A := by
  have h : incAt (decAt A i) i = A := by
    ext j
    by_cases hj : j = i
    · subst hj; simp; omega
    · simp [hj]
  rw [← vecSum_incAt, h]

lemma vecSum_sub {ℓ : ℕ} {A B : Vec ℓ} (h : B ≤ A) :
    vecSum (A - B) + vecSum B = vecSum A := by
  rw [← vecSum_add]
  congr 1
  ext i
  exact Nat.sub_add_cancel (h i)

lemma vecSum_revVec {ℓ : ℕ} (A : Vec ℓ) : vecSum (revVec A) = vecSum A := by
  unfold vecSum revVec
  exact Equiv.sum_comp Fin.revPerm A

lemma vecSum_succ {ℓ : ℕ} (A : Vec (ℓ + 1)) :
    vecSum A = vecSum (dropLast A) + A (Fin.last ℓ) := by
  unfold vecSum dropLast
  exact Fin.sum_univ_castSucc A

lemma vecSum_succ_first {ℓ : ℕ} (A : Vec (ℓ + 1)) :
    vecSum A = A 0 + vecSum (dropFirst A) := by
  unfold vecSum dropFirst
  exact Fin.sum_univ_succ A

lemma dropLast_incAt_castSucc {ℓ : ℕ} (A : Vec (ℓ + 1)) (v : Fin ℓ) :
    dropLast (incAt A v.castSucc) = incAt (dropLast A) v := by
  ext i; simp [Fin.castSucc_inj]

lemma dropLast_decAt_castSucc {ℓ : ℕ} (A : Vec (ℓ + 1)) (v : Fin ℓ) :
    dropLast (decAt A v.castSucc) = decAt (dropLast A) v := by
  ext i; simp [Fin.castSucc_inj]

lemma dropLast_decAt_last {ℓ : ℕ} (A : Vec (ℓ + 1)) :
    dropLast (decAt A (Fin.last ℓ)) = dropLast A := by
  ext i
  have hne : i.castSucc ≠ Fin.last ℓ := (Fin.castSucc_lt_last i).ne
  simp [hne]

lemma dropLast_add {ℓ : ℕ} (A B : Vec (ℓ + 1)) :
    dropLast (A + B) = dropLast A + dropLast B := rfl

lemma dropLast_sub {ℓ : ℕ} (A B : Vec (ℓ + 1)) :
    dropLast (A - B) = dropLast A - dropLast B := rfl

lemma dropLast_ones {ℓ : ℕ} : dropLast (ones (ℓ + 1)) = ones ℓ := rfl

lemma dropFirst_add {ℓ : ℕ} (A B : Vec (ℓ + 1)) :
    dropFirst (A + B) = dropFirst A + dropFirst B := rfl

lemma dropFirst_sub {ℓ : ℕ} (A B : Vec (ℓ + 1)) :
    dropFirst (A - B) = dropFirst A - dropFirst B := rfl

lemma dropFirst_incAt_succ {ℓ : ℕ} (A : Vec (ℓ + 1)) (v : Fin ℓ) :
    dropFirst (incAt A v.succ) = incAt (dropFirst A) v := by
  ext i; simp

lemma dropFirst_decAt_succ {ℓ : ℕ} (A : Vec (ℓ + 1)) (v : Fin ℓ) :
    dropFirst (decAt A v.succ) = decAt (dropFirst A) v := by
  ext i; simp

lemma dropFirst_decAt_zero {ℓ : ℕ} (A : Vec (ℓ + 1)) :
    dropFirst (decAt A 0) = dropFirst A := by
  ext i; simp [Fin.succ_ne_zero]

lemma vec_ext_last {ℓ : ℕ} {A B : Vec (ℓ + 1)}
    (hd : dropLast A = dropLast B) (hl : A (Fin.last ℓ) = B (Fin.last ℓ)) : A = B := by
  ext i
  refine Fin.lastCases hl (fun j => congrFun hd j) i

lemma vec_ext_first {ℓ : ℕ} {A B : Vec (ℓ + 1)}
    (h0 : A 0 = B 0) (hd : dropFirst A = dropFirst B) : A = B := by
  ext i
  refine Fin.cases h0 (fun j => congrFun hd j) i

lemma mem_wordsFinset {ℓ e : ℕ} {A : Vec ℓ} :
    A ∈ wordsFinset ℓ e ↔ vecSum A = e := by
  unfold wordsFinset
  simp only [mem_filter, Fintype.mem_piFinset, mem_range, and_iff_right_iff_imp]
  intro h i
  have hle : A i ≤ vecSum A := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
  omega

lemma mem_subVecs {ℓ : ℕ} {x u : Vec ℓ} :
    x ∈ subVecs u ↔ x ≤ u := by
  unfold subVecs
  simp only [Fintype.mem_piFinset, mem_range]
  exact ⟨fun h i => Nat.lt_succ_iff.mp (h i), fun h i => Nat.lt_succ_iff.mpr (h i)⟩

lemma mem_boundedMats {ℓ e : ℕ} {M : Fin ℓ → Fin ℓ → ℕ} :
    M ∈ boundedMats ℓ e ↔ ∀ i j, M i j ≤ e := by
  unfold boundedMats
  simp only [Fintype.mem_piFinset, mem_range]
  constructor
  · intro h i j; have := h i j; omega
  · intro h i j; have := h i j; omega

lemma pos₀_dropLast_inj {ℓ : ℕ} {pos₀ : Vec (ℓ + 1)} (hinj : Function.Injective pos₀) :
    Function.Injective (dropLast pos₀) :=
  fun _ _ h => Fin.castSucc_inj.mp (hinj h)

lemma pos₀_dropFirst_inj {ℓ : ℕ} {pos₀ : Vec (ℓ + 1)} (hinj : Function.Injective pos₀) :
    Function.Injective (dropFirst pos₀) :=
  fun _ _ h => Fin.succ_inj.mp (hinj h)

lemma pos₀_revVec_inj {ℓ : ℕ} {pos₀ : Vec ℓ} (hinj : Function.Injective pos₀) :
    Function.Injective (revVec pos₀) :=
  fun _ _ h => Fin.rev_injective (hinj h)

/-- Lexicographic induction on `(ℓ, A (Fin.last ℓ))` matching the recursion of `L`/`Ltilde`. -/
lemma vec_last_ind (P : ∀ ℓ, Vec ℓ → Prop)
    (h0 : ∀ A : Vec 0, P 0 A)
    (hzero : ∀ ℓ (A : Vec (ℓ + 1)), A (Fin.last ℓ) = 0 → P ℓ (dropLast A) → P (ℓ + 1) A)
    (hsucc : ∀ ℓ (A : Vec (ℓ + 1)), 0 < A (Fin.last ℓ) →
      (∀ B : Vec (ℓ + 1), B (Fin.last ℓ) < A (Fin.last ℓ) → P (ℓ + 1) B) → P (ℓ + 1) A) :
    ∀ ℓ (A : Vec ℓ), P ℓ A := by
  intro ℓ
  induction ℓ with
  | zero => exact h0
  | succ ℓ ihℓ =>
    intro A
    have hstrong : ∀ n (B : Vec (ℓ + 1)), B (Fin.last ℓ) = n → P (ℓ + 1) B := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ihn =>
        intro B hB
        cases n with
        | zero => exact hzero ℓ B hB (ihℓ (dropLast B))
        | succ m =>
          exact hsucc ℓ B (by omega) (fun B' hlt => ihn (B' (Fin.last ℓ)) (by omega) B' rfl)
    exact hstrong (A (Fin.last ℓ)) A rfl

/-- Lexicographic induction on `(ℓ, A 0)` matching the recursion of `R`/`Rtilde`. -/
lemma vec_first_ind (P : ∀ ℓ, Vec ℓ → Prop)
    (h0 : ∀ A : Vec 0, P 0 A)
    (hzero : ∀ ℓ (A : Vec (ℓ + 1)), A 0 = 0 → P ℓ (dropFirst A) → P (ℓ + 1) A)
    (hsucc : ∀ ℓ (A : Vec (ℓ + 1)), 0 < A 0 →
      (∀ B : Vec (ℓ + 1), B 0 < A 0 → P (ℓ + 1) B) → P (ℓ + 1) A) :
    ∀ ℓ (A : Vec ℓ), P ℓ A := by
  intro ℓ
  induction ℓ with
  | zero => exact h0
  | succ ℓ ihℓ =>
    intro A
    have hstrong : ∀ n (B : Vec (ℓ + 1)), B 0 = n → P (ℓ + 1) B := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ihn =>
        intro B hB
        cases n with
        | zero => exact hzero ℓ B hB (ihℓ (dropFirst B))
        | succ m =>
          exact hsucc ℓ B (by omega) (fun B' hlt => ihn (B' 0) (by omega) B' rfl)
    exact hstrong (A 0) A rfl

/-! ## Module M1: Core Primitives (`posLt`, `beats`, `raiseDinv`, `blockDinv`) & `alpha_comm` -/

def posLt {ℓ : ℕ} (pos₀ A : Vec ℓ) (i j : Fin ℓ) : Prop :=
  A i < A j ∨ (A i = A j ∧ pos₀ i < pos₀ j)

def beats {ℓ : ℕ} (pos₀ A : Vec ℓ) (i j : Fin ℓ) : Prop :=
  (pos₀ i < pos₀ j ∧ A j = A i) ∨ (pos₀ j < pos₀ i ∧ A j = A i + 1)

instance instDecidablePosLt {ℓ : ℕ} (pos₀ A : Vec ℓ) (i j : Fin ℓ) :
    Decidable (posLt pos₀ A i j) := by
  unfold posLt; infer_instance

instance instDecidableBeats {ℓ : ℕ} (pos₀ A : Vec ℓ) (i j : Fin ℓ) :
    Decidable (beats pos₀ A i j) := by
  unfold beats; infer_instance

def raiseDinv {ℓ : ℕ} (pos₀ A : Vec ℓ) (i : Fin ℓ) : ℕ :=
  (univ.filter fun k : Fin ℓ => i < k ∧ beats pos₀ A i k).card

def raiseDinvR {ℓ : ℕ} (pos₀ A : Vec ℓ) (i : Fin ℓ) : ℕ :=
  (univ.filter fun k : Fin ℓ => k < i ∧ beats pos₀ A i k).card

def blockDinv {ℓ : ℕ} (pos₀ A : Vec ℓ) (I : Finset (Fin ℓ)) : ℕ :=
  ((univ : Finset (Fin ℓ × Fin ℓ)).filter fun p =>
    p.1 ∈ I ∧ p.2 ∉ I ∧ p.1 < p.2 ∧ beats pos₀ A p.1 p.2).card

lemma beats_irrefl {ℓ : ℕ} (pos₀ A : Vec ℓ) (i : Fin ℓ) : ¬ beats pos₀ A i i := by
  unfold beats; omega

lemma beats_add_const {ℓ : ℕ} (pos₀ A : Vec ℓ) (c : ℕ) (i j : Fin ℓ) :
    beats pos₀ (fun k => A k + c) i j ↔ beats pos₀ A i j := by
  unfold beats; dsimp only; omega

lemma beats_add_ones {ℓ : ℕ} (pos₀ A : Vec ℓ) (i j : Fin ℓ) :
    beats pos₀ (A + ones ℓ) i j ↔ beats pos₀ A i j :=
  beats_add_const pos₀ A 1 i j

lemma beats_sub_ones {ℓ : ℕ} (pos₀ A : Vec ℓ) (hA : ones ℓ ≤ A) (i j : Fin ℓ) :
    beats pos₀ (A - ones ℓ) i j ↔ beats pos₀ A i j := by
  have hi : 1 ≤ A i := hA i; have hj : 1 ≤ A j := hA j
  unfold beats; simp only [Pi.sub_apply, ones_apply]; omega

lemma beats_incAt_right_iff {ℓ : ℕ} (pos₀ A : Vec ℓ) {i j : Fin ℓ} (hne : i ≠ j) :
    beats pos₀ (incAt A j) i j ↔ beats pos₀ A j i := by
  unfold beats
  simp only [incAt_apply, hne, ↓reduceIte, add_zero]
  omega

lemma beats_revVec {ℓ : ℕ} (pos₀ A : Vec ℓ) (i j : Fin ℓ) :
    beats (revVec pos₀) (revVec A) i j ↔ beats pos₀ A i.rev j.rev := Iff.rfl

lemma beats_dropLast {ℓ : ℕ} (pos₀ A : Vec (ℓ + 1)) (i j : Fin ℓ) :
    beats (dropLast pos₀) (dropLast A) i j ↔ beats pos₀ A i.castSucc j.castSucc := Iff.rfl

lemma beats_dropFirst {ℓ : ℕ} (pos₀ A : Vec (ℓ + 1)) (i j : Fin ℓ) :
    beats (dropFirst pos₀) (dropFirst A) i j ↔ beats pos₀ A i.succ j.succ := Iff.rfl

lemma raiseDinv_add_ones {ℓ : ℕ} (pos₀ A : Vec ℓ) (i : Fin ℓ) :
    raiseDinv pos₀ (A + ones ℓ) i = raiseDinv pos₀ A i := by
  unfold raiseDinv
  congr 1; ext k; simp [beats_add_ones]

lemma raiseDinv_sub_ones {ℓ : ℕ} (pos₀ A : Vec ℓ) (hA : ones ℓ ≤ A) (i : Fin ℓ) :
    raiseDinv pos₀ (A - ones ℓ) i = raiseDinv pos₀ A i := by
  unfold raiseDinv
  congr 1; ext k; simp [beats_sub_ones pos₀ A hA]

lemma raiseDinv_last {ℓ : ℕ} (pos₀ A : Vec (ℓ + 1)) :
    raiseDinv pos₀ A (Fin.last ℓ) = 0 := by
  unfold raiseDinv
  rw [card_eq_zero, filter_eq_empty_iff]
  intro k _ h
  exact not_lt.mpr (Fin.le_last k) h.1

lemma raiseDinvR_zero {ℓ : ℕ} (pos₀ A : Vec (ℓ + 1)) :
    raiseDinvR pos₀ A 0 = 0 := by
  unfold raiseDinvR
  rw [card_eq_zero, filter_eq_empty_iff]
  intro k _ h
  exact not_lt.mpr (Fin.zero_le k) h.1

lemma raiseDinv_revVec {ℓ : ℕ} (pos₀ A : Vec ℓ) (i : Fin ℓ) :
    raiseDinv (revVec pos₀) (revVec A) i = raiseDinvR pos₀ A i.rev := by
  unfold raiseDinv raiseDinvR
  refine card_bij (fun k _ => k.rev) (fun k hk => ?_) (fun a _ b _ h => Fin.rev_injective h)
    (fun k hk => ⟨k.rev, ?_, Fin.rev_rev k⟩)
  · simp only [mem_filter, mem_univ, true_and] at hk ⊢
    exact ⟨Fin.rev_lt_rev.mpr hk.1, hk.2⟩
  · simp only [mem_filter, mem_univ, true_and] at hk ⊢
    exact ⟨Fin.lt_rev_iff.mpr hk.1, by simpa [beats_revVec, Fin.rev_rev] using hk.2⟩

lemma blockDinv_empty {ℓ : ℕ} (pos₀ A : Vec ℓ) : blockDinv pos₀ A ∅ = 0 := by
  simp [blockDinv]

lemma blockDinv_singleton {ℓ : ℕ} (pos₀ A : Vec ℓ) (i : Fin ℓ) :
    blockDinv pos₀ A {i} = raiseDinv pos₀ A i := by
  unfold blockDinv raiseDinv
  refine card_bij (fun p _ => p.2) (fun p hp => ?_) (fun a ha b hb h => ?_) (fun k hk => ?_)
  · simp only [mem_filter, mem_univ, true_and, mem_singleton] at hp ⊢
    rcases hp with ⟨rfl, _, hlt, hb⟩
    exact ⟨hlt, hb⟩
  · simp only [mem_filter, mem_univ, true_and, mem_singleton] at ha hb
    exact Prod.ext (ha.1.trans hb.1.symm) h
  · simp only [mem_filter, mem_univ, true_and] at hk
    refine ⟨(i, k), ?_, rfl⟩
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨hk.1.ne', hk.1, hk.2⟩

lemma blockDinv_add_ones {ℓ : ℕ} (pos₀ A : Vec ℓ) (I : Finset (Fin ℓ)) :
    blockDinv pos₀ (A + ones ℓ) I = blockDinv pos₀ A I := by
  unfold blockDinv
  congr 1; ext p; simp [beats_add_ones]

/-- Duality of `blockDinv` under `Fin.rev` and complement: needed for Claim 6 (`eta_eq`). -/
lemma blockDinv_rev_compl {ℓ : ℕ} (pos₀ B : Vec ℓ) (I : Finset (Fin ℓ)) (hIB : ind I ≤ B) :
    blockDinv (revVec pos₀) (revVec B) ((univ \ I).map Fin.revPerm.toEmbedding) =
      blockDinv pos₀ (B - ind I) I := by
  unfold blockDinv
  refine card_bij (fun p _ => (p.2.rev, p.1.rev)) (fun p hp => ?_) (fun a _ b _ h => ?_)
    (fun q hq => ?_)
  · simp only [mem_filter, mem_univ, true_and, mem_map, mem_sdiff, Equiv.coe_toEmbedding,
      Fin.revPerm_apply] at hp ⊢
    rcases hp with ⟨⟨x, hxnot, hxr⟩, hnot2, hlt, hbt⟩
    have hp1 : p.1.rev ∉ I := by rw [← hxr, Fin.rev_rev]; exact hxnot
    have hp2 : p.2.rev ∈ I := by
      by_contra h
      exact hnot2 ⟨p.2.rev, h, Fin.rev_rev p.2⟩
    refine ⟨hp2, hp1, Fin.rev_lt_rev.mpr hlt, ?_⟩
    have hBi : 1 ≤ B p.2.rev := by simpa [hp2] using hIB p.2.rev
    unfold beats at hbt ⊢
    simp only [revVec_apply, Pi.sub_apply, ind_apply, hp2, hp1, ↓reduceIte, Nat.sub_zero] at hbt ⊢
    omega
  · have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    exact Prod.ext (Fin.rev_injective h2) (Fin.rev_injective h1)
  · simp only [mem_filter, mem_univ, true_and] at hq
    rcases hq with ⟨hq1, hq2, hlt, hbt⟩
    refine ⟨(q.2.rev, q.1.rev), ?_, by simp [Fin.rev_rev]⟩
    simp only [mem_filter, mem_univ, true_and, mem_map, mem_sdiff, Equiv.coe_toEmbedding,
      Fin.revPerm_apply]
    refine ⟨⟨q.2, hq2, rfl⟩, ?_, Fin.rev_lt_rev.mpr hlt, ?_⟩
    · rintro ⟨x, hxnot, hxr⟩
      have : x = q.1 := Fin.rev_injective hxr
      exact hxnot (this ▸ hq1)
    · have hBi : 1 ≤ B q.1 := by simpa [hq1] using hIB q.1
      unfold beats at hbt ⊢
      simp only [revVec_apply, Fin.rev_rev, Pi.sub_apply, ind_apply, hq1, hq2, ↓reduceIte,
        Nat.sub_zero] at hbt ⊢
      omega

/-- Auxiliary integer embedding `φ(i) = M * A i + pos₀ i` capturing `posLt` and `beats`. -/
private def posScale {ℓ : ℕ} (pos₀ : Vec ℓ) : ℕ := 1 + univ.sup pos₀

private def corePosVal {ℓ : ℕ} (pos₀ A : Vec ℓ) (i : Fin ℓ) : ℕ :=
  posScale pos₀ * A i + pos₀ i

private lemma pos₀_lt_posScale {ℓ : ℕ} (pos₀ : Vec ℓ) (i : Fin ℓ) :
    pos₀ i < posScale pos₀ := by
  unfold posScale
  have : pos₀ i ≤ univ.sup pos₀ := le_sup (mem_univ i)
  omega

private lemma corePosVal_injective {ℓ : ℕ} {pos₀ : Vec ℓ} (hinj : Function.Injective pos₀) (A : Vec ℓ) :
    Function.Injective (corePosVal pos₀ A) := by
  intro i j hij
  have hi := pos₀_lt_posScale pos₀ i
  have hj := pos₀_lt_posScale pos₀ j
  unfold corePosVal at hij
  have hA : A i = A j := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmul : posScale pos₀ * (A i + 1) ≤ posScale pos₀ * A j :=
        Nat.mul_le_mul_left _ hlt
      rw [mul_add, mul_one] at hmul
      omega
    · have hmul : posScale pos₀ * (A j + 1) ≤ posScale pos₀ * A i :=
        Nat.mul_le_mul_left _ hgt
      rw [mul_add, mul_one] at hmul
      omega
  have hp : pos₀ i = pos₀ j := by rw [hA] at hij; omega
  exact hinj hp

private lemma beats_iff_corePosVal {ℓ : ℕ} (pos₀ A : Vec ℓ) (i j : Fin ℓ) :
    beats pos₀ A i j ↔ corePosVal pos₀ A i < corePosVal pos₀ A j ∧
      corePosVal pos₀ A j < corePosVal pos₀ A i + posScale pos₀ := by
  have hi := pos₀_lt_posScale pos₀ i
  have hj := pos₀_lt_posScale pos₀ j
  unfold beats corePosVal
  constructor
  · rintro (⟨hlt, hA⟩ | ⟨hlt, hA⟩)
    · rw [hA]; constructor <;> omega
    · rw [hA, mul_add, mul_one]; constructor <;> omega
  · rintro ⟨h1, h2⟩
    have hge : A i ≤ A j := by
      by_contra hlt
      push_neg at hlt
      have hmul : posScale pos₀ * (A j + 1) ≤ posScale pos₀ * A i := Nat.mul_le_mul_left _ hlt
      rw [mul_add, mul_one] at hmul
      omega
    have hle : A j ≤ A i + 1 := by
      by_contra hgt
      push_neg at hgt
      have hmul : posScale pos₀ * (A i + 2) ≤ posScale pos₀ * A j := Nat.mul_le_mul_left _ hgt
      rw [mul_add, mul_two] at hmul
      omega
    rcases (show A j = A i ∨ A j = A i + 1 by omega) with hEq | hSucc
    · left; rw [hEq] at h1; exact ⟨by omega, hEq⟩
    · right; rw [hSucc, mul_add, mul_one] at h2; exact ⟨by omega, hSucc⟩

/-- Case 1 of `alpha_comm`: when `i ∈ I`, swapping `(I, {i})` and `({i}, I)` preserves total dinv. -/
private lemma alpha_dinv_mem {ℓ : ℕ} (pos₀ A : Vec ℓ) {I : Finset (Fin ℓ)} {i : Fin ℓ} (hi : i ∈ I) :
    blockDinv pos₀ A I + raiseDinv pos₀ (A + ind I) i =
      raiseDinv pos₀ A i + blockDinv pos₀ (A + unitVec i) I := by
  have h1 : ∀ u v : Fin ℓ, u < v →
      (if u ∈ I ∧ v ∉ I ∧ beats pos₀ A u v then 1 else 0) +
        (if u = i ∧ beats pos₀ (A + ind I) i v then 1 else 0) =
      (if u = i ∧ beats pos₀ A i v then 1 else 0) +
        (if u ∈ I ∧ v ∉ I ∧ beats pos₀ (A + unitVec i) u v then 1 else 0) := by
    intro u v huv
    by_cases hui : u = i
    · subst hui
      have hne : v ≠ u := huv.ne'
      by_cases hvI : v ∈ I
      · have hbi : beats pos₀ (A + ind I) u v ↔ beats pos₀ A u v := by
          unfold beats; simp [hi, hvI]
        simp [hi, hvI, hbi]
      · have hbi : beats pos₀ (A + ind I) u v ↔ beats pos₀ (A + unitVec u) u v := by
          unfold beats; simp [hi, hvI, hne]
        simp [hi, hvI, hbi, Nat.add_comm]
    · by_cases huI : u ∈ I <;> by_cases hvI : v ∈ I
      · simp [hui, huI, hvI]
      · have hvi : v ≠ i := fun h => hvI (h ▸ hi)
        have hbi : beats pos₀ (A + unitVec i) u v ↔ beats pos₀ A u v := by
          unfold beats; simp [hui, hvi]
        simp [hui, huI, hvI, hbi]
      · simp [hui, huI, hvI]
      · simp [hui, huI, hvI]
  let P := (univ : Finset (Fin ℓ × Fin ℓ)).filter (fun p => p.1 < p.2)
  have hb1 : blockDinv pos₀ A I = ∑ p ∈ P, if p.1 ∈ I ∧ p.2 ∉ I ∧ beats pos₀ A p.1 p.2 then 1 else 0 := by
    unfold blockDinv P
    rw [card_eq_sum_ones, ← sum_filter]
    congr 1; ext p; simp only [mem_filter, mem_univ, true_and]; tauto
  have hb2 : blockDinv pos₀ (A + unitVec i) I =
      ∑ p ∈ P, if p.1 ∈ I ∧ p.2 ∉ I ∧ beats pos₀ (A + unitVec i) p.1 p.2 then 1 else 0 := by
    unfold blockDinv P
    rw [card_eq_sum_ones, ← sum_filter]
    congr 1; ext p; simp only [mem_filter, mem_univ, true_and]; tauto
  have hr1 : raiseDinv pos₀ (A + ind I) i =
      ∑ p ∈ P, if p.1 = i ∧ beats pos₀ (A + ind I) i p.2 then 1 else 0 := by
    unfold raiseDinv P
    rw [card_eq_sum_ones, ← sum_filter]
    refine sum_bij (fun k _ => (i, k)) (fun k hk => ?_) (fun _ _ _ _ h => congrArg Prod.snd h)
      (fun p hp => ?_) (fun _ _ => rfl)
    · simp only [mem_filter, mem_univ, true_and] at hk ⊢; exact ⟨hk.1, hk.2⟩
    · simp only [mem_filter, mem_univ, true_and] at hp
      exact ⟨p.2, by simp only [mem_filter, mem_univ, true_and]; exact ⟨hp.2.1 ▸ hp.1, hp.2.2⟩,
        Prod.ext hp.2.1.symm rfl⟩
  have hr2 : raiseDinv pos₀ A i =
      ∑ p ∈ P, if p.1 = i ∧ beats pos₀ A i p.2 then 1 else 0 := by
    unfold raiseDinv P
    rw [card_eq_sum_ones, ← sum_filter]
    refine sum_bij (fun k _ => (i, k)) (fun k hk => ?_) (fun _ _ _ _ h => congrArg Prod.snd h)
      (fun p hp => ?_) (fun _ _ => rfl)
    · simp only [mem_filter, mem_univ, true_and] at hk ⊢; exact ⟨hk.1, hk.2⟩
    · simp only [mem_filter, mem_univ, true_and] at hp
      exact ⟨p.2, by simp only [mem_filter, mem_univ, true_and]; exact ⟨hp.2.1 ▸ hp.1, hp.2.2⟩,
        Prod.ext hp.2.1.symm rfl⟩
  rw [hb1, hb2, hr1, hr2, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun p hp => h1 p.1 p.2 (mem_filter.mp hp).2

/-- Case 2a of `alpha_comm`: decomposing dinv of `(S \ {i}, {i})` into `extDinv + leftClose i`. -/
private lemma alpha_dinv_not_mem_lhs {ℓ : ℕ} (pos₀ A : Vec ℓ) {S : Finset (Fin ℓ)} {i : Fin ℓ}
    (hi : i ∈ S) :
    blockDinv pos₀ A (S.erase i) + raiseDinv pos₀ (A + ind (S.erase i)) i =
      blockDinv pos₀ A S + (S.filter fun u => beats pos₀ A u i).card := by
  let ext (u v : Fin ℓ) : ℕ := if u ∈ S ∧ v ∉ S ∧ u < v ∧ beats pos₀ A u v then 1 else 0
  have hL : blockDinv pos₀ A (S.erase i) =
      ((univ : Finset (Fin ℓ × Fin ℓ)).filter fun p => p.1 ∈ S ∧ p.1 ≠ i ∧ p.2 ∉ S ∧ p.1 < p.2 ∧ beats pos₀ A p.1 p.2).card +
      (S.filter fun u => u < i ∧ beats pos₀ A u i).card := by
    unfold blockDinv
    have hdisj : Disjoint
        ((univ : Finset (Fin ℓ × Fin ℓ)).filter fun p => p.1 ∈ S ∧ p.1 ≠ i ∧ p.2 ∉ S ∧ p.1 < p.2 ∧ beats pos₀ A p.1 p.2)
        ((univ : Finset (Fin ℓ × Fin ℓ)).filter fun p => p.1 ∈ S ∧ p.2 = i ∧ p.1 < p.2 ∧ beats pos₀ A p.1 p.2) := by
      rw [disjoint_filter]; intro p _ h1 h2; exact h1.2.2.1 (h2.2.1 ▸ hi)
    have hunion :
        ((univ : Finset (Fin ℓ × Fin ℓ)).filter fun p => p.1 ∈ S.erase i ∧ p.2 ∉ S.erase i ∧ p.1 < p.2 ∧ beats pos₀ A p.1 p.2) =
        ((univ : Finset (Fin ℓ × Fin ℓ)).filter fun p => p.1 ∈ S ∧ p.1 ≠ i ∧ p.2 ∉ S ∧ p.1 < p.2 ∧ beats pos₀ A p.1 p.2) ∪
        ((univ : Finset (Fin ℓ × Fin ℓ)).filter fun p => p.1 ∈ S ∧ p.2 = i ∧ p.1 < p.2 ∧ beats pos₀ A p.1 p.2) := by
      ext p
      simp only [mem_union, mem_filter, mem_univ, true_and, mem_erase]
      constructor
      · rintro ⟨⟨hne, hp1⟩, hnot, hlt, hbt⟩
        by_cases hp2 : p.2 = i
        · right; exact ⟨hp1, hp2, hlt, hbt⟩
        · left; exact ⟨hp1, hne, fun h => hnot ⟨hp2, h⟩, hlt, hbt⟩
      · rintro (⟨hp1, hne, hp2, hlt, hbt⟩ | ⟨hp1, rfl, hlt, hbt⟩)
        · exact ⟨⟨hne, hp1⟩, fun h => hp2 h.2, hlt, hbt⟩
        · exact ⟨⟨hlt.ne, hp1⟩, fun h => h.1 rfl, hlt, hbt⟩
    rw [hunion, card_union_of_disjoint hdisj]
    congr 1
    refine card_bij (fun p _ => p.1) (fun p hp => ?_) (fun a ha b hb h => ?_) (fun u hu => ?_)
    · simp only [mem_filter, mem_univ, true_and] at hp ⊢
      rcases hp with ⟨hp1, rfl, hlt, hbt⟩; exact ⟨hp1, hlt, hbt⟩
    · simp only [mem_filter, mem_univ, true_and] at ha hb
      exact Prod.ext h (ha.2.1.trans hb.2.1.symm)
    · simp only [mem_filter] at hu
      exact ⟨(u, i), by simp only [mem_filter, mem_univ, true_and]; exact ⟨hu.1, hu.2.1, hu.2.2⟩, rfl⟩
  have hR : raiseDinv pos₀ (A + ind (S.erase i)) i =
      ((univ : Finset (Fin ℓ × Fin ℓ)).filter fun p => p.1 = i ∧ p.2 ∉ S ∧ p.1 < p.2 ∧ beats pos₀ A p.1 p.2).card +
      (S.filter fun v => i < v ∧ beats pos₀ A v i).card := by
    unfold raiseDinv
    have hdisj : Disjoint
        (univ.filter fun k : Fin ℓ => k ∉ S ∧ i < k ∧ beats pos₀ (A + ind (S.erase i)) i k)
        (univ.filter fun k : Fin ℓ => k ∈ S ∧ i < k ∧ beats pos₀ (A + ind (S.erase i)) i k) := by
      rw [disjoint_filter]; intro k _ h1 h2; exact h1.1 h2.1
    have hunion :
        (univ.filter fun k : Fin ℓ => i < k ∧ beats pos₀ (A + ind (S.erase i)) i k) =
        (univ.filter fun k : Fin ℓ => k ∉ S ∧ i < k ∧ beats pos₀ (A + ind (S.erase i)) i k) ∪
        (univ.filter fun k : Fin ℓ => k ∈ S ∧ i < k ∧ beats pos₀ (A + ind (S.erase i)) i k) := by
      ext k; simp only [mem_union, mem_filter, mem_univ, true_and]; tauto
    rw [hunion, card_union_of_disjoint hdisj]
    congr 1
    · refine card_bij (fun k _ => (i, k)) (fun k hk => ?_) (fun _ _ _ _ h => congrArg Prod.snd h)
        (fun p hp => ?_)
      · simp only [mem_filter, mem_univ, true_and] at hk ⊢
        rcases hk with ⟨hkS, hlt, hbt⟩
        have hbt' : beats pos₀ A i k := by
          unfold beats at hbt ⊢
          simp only [Pi.add_apply, ind_apply, mem_erase, ne_eq, not_true_eq_false, false_and, ↓reduceIte,
            hkS, and_false, add_zero] at hbt
          exact hbt
        exact ⟨hkS, hlt, hbt'⟩
      · simp only [mem_filter, mem_univ, true_and] at hp
        rcases hp with ⟨hp1, hkS, hlt, hbt⟩
        refine ⟨p.2, ?_, Prod.ext hp1.symm rfl⟩
        simp only [mem_filter, mem_univ, true_and]
        rw [hp1] at hlt hbt
        refine ⟨hkS, hlt, ?_⟩
        unfold beats at hbt ⊢
        simp only [Pi.add_apply, ind_apply, mem_erase, ne_eq, not_true_eq_false, false_and, ↓reduceIte,
          hkS, and_false, add_zero]
        exact hbt
    · congr 1; ext v
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨hvS, hlt, hbt⟩
        refine ⟨hvS, hlt, ?_⟩
        have hvi : v ∈ S.erase i := mem_erase.mpr ⟨hlt.ne', hvS⟩
        have hii : i ∉ S.erase i := notMem_erase i S
        unfold beats at hbt ⊢
        simp only [Pi.add_apply, ind_apply, hvi, hii, ↓reduceIte, add_zero] at hbt
        omega
      · rintro ⟨hvS, hlt, hbt⟩
        refine ⟨hvS, hlt, ?_⟩
        have hvi : v ∈ S.erase i := mem_erase.mpr ⟨hlt.ne', hvS⟩
        have hii : i ∉ S.erase i := notMem_erase i S
        unfold beats at hbt ⊢
        simp only [Pi.add_apply, ind_apply, hvi, hii, ↓reduceIte, add_zero]
        omega
  have hExt : blockDinv pos₀ A S =
      ((univ : Finset (Fin ℓ × Fin ℓ)).filter fun p => p.1 ∈ S ∧ p.1 ≠ i ∧ p.2 ∉ S ∧ p.1 < p.2 ∧ beats pos₀ A p.1 p.2).card +
      ((univ : Finset (Fin ℓ × Fin ℓ)).filter fun p => p.1 = i ∧ p.2 ∉ S ∧ p.1 < p.2 ∧ beats pos₀ A p.1 p.2).card := by
    unfold blockDinv
    rw [← card_union_of_disjoint]
    · congr 1; ext p; simp only [mem_union, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨hp1, hp2, hlt, hbt⟩
        by_cases hpi : p.1 = i
        · right; exact ⟨hpi, hp2, hlt, hbt⟩
        · left; exact ⟨hp1, hpi, hp2, hlt, hbt⟩
      · rintro (⟨hp1, _, hp2, hlt, hbt⟩ | ⟨rfl, hp2, hlt, hbt⟩)
        · exact ⟨hp1, hp2, hlt, hbt⟩
        · exact ⟨hi, hp2, hlt, hbt⟩
    · rw [disjoint_filter]; intro p _ h1 h2; exact h1.2.1 h2.1
  have hClose : (S.filter fun u => beats pos₀ A u i).card =
      (S.filter fun u => u < i ∧ beats pos₀ A u i).card +
      (S.filter fun v => i < v ∧ beats pos₀ A v i).card := by
    rw [← card_union_of_disjoint]
    · congr 1; ext u; simp only [mem_union, mem_filter]
      constructor
      · rintro ⟨huS, hbt⟩
        have hne : u ≠ i := fun h => beats_irrefl pos₀ A i (h ▸ hbt)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · left; exact ⟨huS, hlt, hbt⟩
        · right; exact ⟨huS, hgt, hbt⟩
      · rintro (⟨huS, _, hbt⟩ | ⟨huS, _, hbt⟩) <;> exact ⟨huS, hbt⟩
    · rw [disjoint_filter]; intro u _ h1 h2; exact not_lt.mpr h1.1.le h2.1
  rw [hL, hR, hExt, hClose]
  omega

/-- Case 2b of `alpha_comm`: decomposing dinv of `({i}, S \ {i})` into `extDinv + rightClose i`. -/
private lemma alpha_dinv_not_mem_rhs {ℓ : ℕ} (pos₀ A : Vec ℓ) {S : Finset (Fin ℓ)} {i : Fin ℓ}
    (hi : i ∈ S) :
    raiseDinv pos₀ A i + blockDinv pos₀ (A + unitVec i) (S.erase i) =
      blockDinv pos₀ A S + (S.filter fun v => beats pos₀ A i v).card := by
  have hR : raiseDinv pos₀ A i =
      ((univ : Finset (Fin ℓ × Fin ℓ)).filter fun p => p.1 = i ∧ p.2 ∉ S ∧ p.1 < p.2 ∧ beats pos₀ A p.1 p.2).card +
      (S.filter fun v => i < v ∧ beats pos₀ A i v).card := by
    unfold raiseDinv
    have hdisj : Disjoint
        (univ.filter fun k : Fin ℓ => k ∉ S ∧ i < k ∧ beats pos₀ A i k)
        (univ.filter fun k : Fin ℓ => k ∈ S ∧ i < k ∧ beats pos₀ A i k) := by
      rw [disjoint_filter]; intro k _ h1 h2; exact h1.1 h2.1
    have hunion :
        (univ.filter fun k : Fin ℓ => i < k ∧ beats pos₀ A i k) =
        (univ.filter fun k : Fin ℓ => k ∉ S ∧ i < k ∧ beats pos₀ A i k) ∪
        (univ.filter fun k : Fin ℓ => k ∈ S ∧ i < k ∧ beats pos₀ A i k) := by
      ext k; simp only [mem_union, mem_filter, mem_univ, true_and]; tauto
    rw [hunion, card_union_of_disjoint hdisj]
    congr 1
    · refine card_bij (fun k _ => (i, k)) (fun k hk => ?_) (fun _ _ _ _ h => congrArg Prod.snd h)
        (fun p hp => ?_)
      · simp only [mem_filter, mem_univ, true_and] at hk ⊢; exact ⟨hk.1, hk.2.1, hk.2.2⟩
      · simp only [mem_filter, mem_univ, true_and] at hp
        rcases hp with ⟨hp1, hp2, hlt, hbt⟩
        exact ⟨p.2, by simp only [mem_filter, mem_univ, true_and]; exact ⟨hp2, hp1 ▸ hlt, hp1 ▸ hbt⟩,
          Prod.ext hp1.symm rfl⟩
    · congr 1; ext v; simp only [mem_filter, mem_univ, true_and]
  have hB : blockDinv pos₀ (A + unitVec i) (S.erase i) =
      ((univ : Finset (Fin ℓ × Fin ℓ)).filter fun p => p.1 ∈ S ∧ p.1 ≠ i ∧ p.2 ∉ S ∧ p.1 < p.2 ∧ beats pos₀ A p.1 p.2).card +
      (S.filter fun u => u < i ∧ beats pos₀ A i u).card := by
    unfold blockDinv
    have hdisj : Disjoint
        ((univ : Finset (Fin ℓ × Fin ℓ)).filter fun p => p.1 ∈ S ∧ p.1 ≠ i ∧ p.2 ∉ S ∧ p.1 < p.2 ∧ beats pos₀ (A + unitVec i) p.1 p.2)
        ((univ : Finset (Fin ℓ × Fin ℓ)).filter fun p => p.1 ∈ S ∧ p.2 = i ∧ p.1 < p.2 ∧ beats pos₀ (A + unitVec i) p.1 p.2) := by
      rw [disjoint_filter]; intro p _ h1 h2; exact h1.2.2.1 (h2.2.1 ▸ hi)
    have hunion :
        ((univ : Finset (Fin ℓ × Fin ℓ)).filter fun p => p.1 ∈ S.erase i ∧ p.2 ∉ S.erase i ∧ p.1 < p.2 ∧ beats pos₀ (A + unitVec i) p.1 p.2) =
        ((univ : Finset (Fin ℓ × Fin ℓ)).filter fun p => p.1 ∈ S ∧ p.1 ≠ i ∧ p.2 ∉ S ∧ p.1 < p.2 ∧ beats pos₀ (A + unitVec i) p.1 p.2) ∪
        ((univ : Finset (Fin ℓ × Fin ℓ)).filter fun p => p.1 ∈ S ∧ p.2 = i ∧ p.1 < p.2 ∧ beats pos₀ (A + unitVec i) p.1 p.2) := by
      ext p; simp only [mem_union, mem_filter, mem_univ, true_and, mem_erase]
      constructor
      · rintro ⟨⟨hne, hp1⟩, hnot, hlt, hbt⟩
        by_cases hp2 : p.2 = i
        · right; exact ⟨hp1, hp2, hlt, hbt⟩
        · left; exact ⟨hp1, hne, fun h => hnot ⟨hp2, h⟩, hlt, hbt⟩
      · rintro (⟨hp1, hne, hp2, hlt, hbt⟩ | ⟨hp1, rfl, hlt, hbt⟩)
        · exact ⟨⟨hne, hp1⟩, fun h => hp2 h.2, hlt, hbt⟩
        · exact ⟨⟨hlt.ne, hp1⟩, fun h => h.1 rfl, hlt, hbt⟩
    rw [hunion, card_union_of_disjoint hdisj]
    congr 1
    · congr 1; ext p; simp only [mem_filter, mem_univ, true_and]
      constructor <;> rintro ⟨hp1, hne, hp2, hlt, hbt⟩ <;> refine ⟨hp1, hne, hp2, hlt, ?_⟩
      · have hne2 : p.2 ≠ i := fun h => hp2 (h ▸ hi)
        unfold beats at hbt ⊢; simp [hne, hne2] at hbt; exact hbt
      · have hne2 : p.2 ≠ i := fun h => hp2 (h ▸ hi)
        unfold beats at hbt ⊢; simp [hne, hne2]; exact hbt
    · refine card_bij (fun p _ => p.1) (fun p hp => ?_) (fun a ha b hb h => ?_) (fun u hu => ?_)
      · simp only [mem_filter, mem_univ, true_and] at hp ⊢
        rcases hp with ⟨hp1, rfl, hlt, hbt⟩
        exact ⟨hp1, hlt, (beats_incAt_right_iff pos₀ A hlt.ne).mp hbt⟩
      · simp only [mem_filter, mem_univ, true_and] at ha hb
        exact Prod.ext h (ha.2.1.trans hb.2.1.symm)
      · simp only [mem_filter] at hu
        exact ⟨(u, i), by
          simp only [mem_filter, mem_univ, true_and]
          exact ⟨hu.1, hu.2.1, (beats_incAt_right_iff pos₀ A hu.2.1.ne).mpr hu.2.2⟩, rfl⟩
  have hExt : blockDinv pos₀ A S =
      ((univ : Finset (Fin ℓ × Fin ℓ)).filter fun p => p.1 ∈ S ∧ p.1 ≠ i ∧ p.2 ∉ S ∧ p.1 < p.2 ∧ beats pos₀ A p.1 p.2).card +
      ((univ : Finset (Fin ℓ × Fin ℓ)).filter fun p => p.1 = i ∧ p.2 ∉ S ∧ p.1 < p.2 ∧ beats pos₀ A p.1 p.2).card := by
    unfold blockDinv
    rw [← card_union_of_disjoint]
    · congr 1; ext p; simp only [mem_union, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨hp1, hp2, hlt, hbt⟩
        by_cases hpi : p.1 = i
        · right; exact ⟨hpi, hp2, hlt, hbt⟩
        · left; exact ⟨hp1, hpi, hp2, hlt, hbt⟩
      · rintro (⟨hp1, _, hp2, hlt, hbt⟩ | ⟨rfl, hp2, hlt, hbt⟩)
        · exact ⟨hp1, hp2, hlt, hbt⟩
        · exact ⟨hi, hp2, hlt, hbt⟩
    · rw [disjoint_filter]; intro p _ h1 h2; exact h1.2.1 h2.1
  have hClose : (S.filter fun v => beats pos₀ A i v).card =
      (S.filter fun v => i < v ∧ beats pos₀ A i v).card +
      (S.filter fun u => u < i ∧ beats pos₀ A i u).card := by
    rw [← card_union_of_disjoint]
    · congr 1; ext u; simp only [mem_union, mem_filter]
      constructor
      · rintro ⟨huS, hbt⟩
        have hne : u ≠ i := fun h => beats_irrefl pos₀ A i (h ▸ hbt)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · right; exact ⟨huS, hlt, hbt⟩
        · left; exact ⟨huS, hgt, hbt⟩
      · rintro (⟨huS, _, hbt⟩ | ⟨huS, _, hbt⟩) <;> exact ⟨huS, hbt⟩
    · rw [disjoint_filter]; intro u _ h1 h2; exact not_lt.mpr h1.1.le h2.1
  rw [hR, hB, hExt, hClose]
  omega

/-- Key unit-interval cardinality identity: for any strictly increasing `e : Fin m → ℕ` and
window `M > 0`, the multiset of left-window counts equals the multiset of right-window counts. -/
private lemma window_left_right_poly {m : ℕ} (e : Fin m ↪o ℕ) (M : ℕ) (hM : 0 < M) :
    (∑ r : Fin m, Tvar ^ (univ.filter fun a : Fin m => a < r ∧ e r < e a + M).card) =
      ∑ l : Fin m, Tvar ^ (univ.filter fun b : Fin m => l < b ∧ e b < e l + M).card := by
  classical
  let Lc (r : Fin m) : ℕ := (univ.filter fun a : Fin m => a < r ∧ e r < e a + M).card
  let Rc (l : Fin m) : ℕ := (univ.filter fun b : Fin m => l < b ∧ e b < e l + M).card
  have hcard : ∀ d : ℕ, (univ.filter fun r : Fin m => Lc r = d).card =
      (univ.filter fun l : Fin m => Rc l = d).card := by
    intro d
    let U : Finset (Fin m) := univ.filter fun a : Fin m =>
      ∃ h : a.val + d < m, e ⟨a.val + d, h⟩ < e a + M
    let E : Finset (Fin m) := univ.filter fun a : Fin m =>
      ∃ h : a.val + d + 1 < m, e ⟨a.val + d + 1, h⟩ < e a + M
    have hEsub : E ⊆ U := by
      intro a ha
      simp only [E, U, mem_filter, mem_univ, true_and] at ha ⊢
      rcases ha with ⟨h, hlt⟩
      refine ⟨by omega, lt_of_le_of_lt ?_ hlt⟩
      exact e.monotone (show (⟨a.val + d, by omega⟩ : Fin m) ≤ ⟨a.val + d + 1, h⟩ by
        simp [Fin.le_def])
    have hRc_eq : ∀ l : Fin m, Rc l = d ↔ l ∈ U \ E := by
      intro l
      have h_mono : ∀ b₁ b₂ : Fin m, l < b₁ → b₁ ≤ b₂ → e b₂ < e l + M → e b₁ < e l + M :=
        fun b₁ b₂ _ hle h2 => lt_of_le_of_lt (e.monotone hle) h2
      have h_ge : d ≤ Rc l ↔ l ∈ U := by
        simp only [U, mem_filter, mem_univ, true_and]
        constructor
        · intro hd
          by_cases hd0 : d = 0
          · subst hd0; exact ⟨l.isLt, by simp; omega⟩
          · have hsub : (univ.filter fun b : Fin m => l < b ∧ e b < e l + M) ⊆
                Ioc l ⟨m - 1, by have := l.isLt; omega⟩ := by
              intro b hb; simp only [mem_filter, mem_univ, true_and, mem_Ioc] at hb ⊢
              exact ⟨hb.1, by simp [Fin.le_def]; omega⟩
            have hbound : Rc l ≤ m - 1 - l.val := by
              have hc := card_le_card hsub
              have hcardIoc : (Ioc l ⟨m - 1, by have := l.isLt; omega⟩).card = m - 1 - l.val := by
                rw [Fin.card_Ioc]
              simpa [Rc, hcardIoc] using hc
            have hld : l.val + d < m := by omega
            refine ⟨hld, ?_⟩
            by_contra hnot
            push_neg at hnot
            have hsub2 : (univ.filter fun b : Fin m => l < b ∧ e b < e l + M) ⊆
                Ioo l ⟨l.val + d, hld⟩ := by
              intro b hb
              simp only [mem_filter, mem_univ, true_and, mem_Ioo] at hb ⊢
              refine ⟨hb.1, ?_⟩
              by_contra hge2
              push_neg at hge2
              have := e.monotone hge2
              omega
            have hc := card_le_card hsub2
            have hIoo : (Ioo l ⟨l.val + d, hld⟩).card = d - 1 := by
              rw [Fin.card_Ioo]; simp
            have : Rc l ≤ d - 1 := by simpa [Rc, hIoo] using hc
            omega
        · rintro ⟨hld, hlt⟩
          have hsub : Ioc l ⟨l.val + d, hld⟩ ⊆
              (univ.filter fun b : Fin m => l < b ∧ e b < e l + M) := by
            intro b hb
            simp only [mem_Ioc, mem_filter, mem_univ, true_and] at hb ⊢
            exact ⟨hb.1, lt_of_le_of_lt (e.monotone hb.2) hlt⟩
          have hc := card_le_card hsub
          have hIoc : (Ioc l ⟨l.val + d, hld⟩).card = d := by
            rw [Fin.card_Ioc]; simp
          simpa [Rc, hIoc] using hc
      have h_gt : d + 1 ≤ Rc l ↔ l ∈ E := by
        simp only [E, mem_filter, mem_univ, true_and]
        constructor
        · intro hd
          have hsub : (univ.filter fun b : Fin m => l < b ∧ e b < e l + M) ⊆
              Ioc l ⟨m - 1, by have := l.isLt; omega⟩ := by
            intro b hb; simp only [mem_filter, mem_univ, true_and, mem_Ioc] at hb ⊢
            exact ⟨hb.1, by simp [Fin.le_def]; omega⟩
          have hbound : Rc l ≤ m - 1 - l.val := by
            have hc := card_le_card hsub
            have hcardIoc : (Ioc l ⟨m - 1, by have := l.isLt; omega⟩).card = m - 1 - l.val := by
              rw [Fin.card_Ioc]
            simpa [Rc, hcardIoc] using hc
          have hld : l.val + d + 1 < m := by omega
          refine ⟨hld, ?_⟩
          by_contra hnot
          push_neg at hnot
          have hsub2 : (univ.filter fun b : Fin m => l < b ∧ e b < e l + M) ⊆
              Ioo l ⟨l.val + d + 1, hld⟩ := by
            intro b hb
            simp only [mem_filter, mem_univ, true_and, mem_Ioo] at hb ⊢
            refine ⟨hb.1, ?_⟩
            by_contra hge2
            push_neg at hge2
            have := e.monotone hge2
            omega
          have hc := card_le_card hsub2
          have hIoo : (Ioo l ⟨l.val + d + 1, hld⟩).card = d := by
            rw [Fin.card_Ioo]; simp; try omega
          have : Rc l ≤ d := by simpa [Rc, hIoo] using hc
          omega
        · rintro ⟨hld, hlt⟩
          have hsub : Ioc l ⟨l.val + d + 1, hld⟩ ⊆
              (univ.filter fun b : Fin m => l < b ∧ e b < e l + M) := by
            intro b hb
            simp only [mem_Ioc, mem_filter, mem_univ, true_and] at hb ⊢
            exact ⟨hb.1, lt_of_le_of_lt (e.monotone hb.2) hlt⟩
          have hc := card_le_card hsub
          have hIoc : (Ioc l ⟨l.val + d + 1, hld⟩).card = d + 1 := by
            rw [Fin.card_Ioc]; simp; try omega
          simpa [Rc, hIoc] using hc
      rw [mem_sdiff, ← h_ge, ← h_gt]
      omega
    -- Left side: shift E by +1 inside U
    let E' : Finset (Fin m) := univ.filter fun a : Fin m =>
      ∃ h0 : 0 < a.val, ∃ h : a.val + d < m, e ⟨a.val + d, h⟩ < e ⟨a.val - 1, by omega⟩ + M
    have hE'sub : E' ⊆ U := by
      intro a ha
      simp only [E', U, mem_filter, mem_univ, true_and] at ha ⊢
      rcases ha with ⟨h0, h, hlt⟩
      refine ⟨h, lt_of_lt_of_le hlt ?_⟩
      have hle : e ⟨a.val - 1, by omega⟩ ≤ e a :=
        e.monotone (show (⟨a.val - 1, by omega⟩ : Fin m) ≤ a by simp [Fin.le_def])
      omega
    have hEE' : E.card = E'.card := by
      refine card_bij (fun a ha => ⟨a.val + 1, by
          simp only [E, mem_filter, mem_univ, true_and] at ha
          rcases ha with ⟨h, _⟩; omega⟩)
        (fun a ha => ?_) (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
        (fun b hb => ?_)
      · simp only [E, E', mem_filter, mem_univ, true_and] at ha ⊢
        rcases ha with ⟨h, hlt⟩
        refine ⟨by omega, by omega, ?_⟩
        have h1 : (⟨(⟨a.val + 1, by omega⟩ : Fin m).val + d, by dsimp; omega⟩ : Fin m) = ⟨a.val + d + 1, h⟩ :=
          Fin.ext (by dsimp; omega)
        have h2 : (⟨(⟨a.val + 1, by omega⟩ : Fin m).val - 1, by dsimp; omega⟩ : Fin m) = a :=
          Fin.ext (by dsimp)
        rwa [h1, h2]
      · simp only [E', mem_filter, mem_univ, true_and] at hb
        rcases hb with ⟨h0, h, hlt⟩
        refine ⟨⟨b.val - 1, by omega⟩, ?_, Fin.ext (by simp; omega)⟩
        simp only [E, mem_filter, mem_univ, true_and]
        refine ⟨by omega, ?_⟩
        have h1 : (⟨(⟨b.val - 1, by omega⟩ : Fin m).val + d + 1, by dsimp; omega⟩ : Fin m) = ⟨b.val + d, h⟩ :=
          Fin.ext (by dsimp; omega)
        rwa [h1]
    have hLc_card : (univ.filter fun r : Fin m => Lc r = d).card = (U \ E').card := by
      have hLc_ge : ∀ r : Fin m, d ≤ Lc r ↔
          ∃ h : d ≤ r.val, e r < e ⟨r.val - d, by omega⟩ + M := by
        intro r
        constructor
        · intro hd
          by_cases hd0 : d = 0
          · subst hd0; exact ⟨Nat.zero_le _, by simp; omega⟩
          · have hsub : (univ.filter fun a : Fin m => a < r ∧ e r < e a + M) ⊆ Iio r := by
              intro a ha; exact mem_Iio.mpr (mem_filter.mp ha).2.1
            have hbound : Lc r ≤ r.val := by
              have hc := card_le_card hsub
              simpa [Lc, Fin.card_Iio] using hc
            have hdr : d ≤ r.val := by omega
            refine ⟨hdr, ?_⟩
            by_contra hnot
            push_neg at hnot
            have hsub2 : (univ.filter fun a : Fin m => a < r ∧ e r < e a + M) ⊆
                Ioo ⟨r.val - d, by omega⟩ r := by
              intro a ha
              simp only [mem_filter, mem_univ, true_and, mem_Ioo] at ha ⊢
              refine ⟨?_, ha.1⟩
              by_contra hle2
              push_neg at hle2
              have := e.monotone hle2
              omega
            have hc := card_le_card hsub2
            have hIoo : (Ioo ⟨r.val - d, by omega⟩ r).card = d - 1 := by
              rw [Fin.card_Ioo]; simp; omega
            have : Lc r ≤ d - 1 := by simpa [Lc, hIoo] using hc
            omega
        · rintro ⟨hdr, hlt⟩
          have hsub : Ico ⟨r.val - d, by omega⟩ r ⊆
              (univ.filter fun a : Fin m => a < r ∧ e r < e a + M) := by
            intro a ha
            simp only [mem_Ico, mem_filter, mem_univ, true_and] at ha ⊢
            have hle := e.monotone ha.1
            exact ⟨ha.2, by omega⟩
          have hc := card_le_card hsub
          have hIco : (Ico ⟨r.val - d, by omega⟩ r).card = d := by
            rw [Fin.card_Ico]; simp; omega
          simpa [Lc, hIco] using hc
      have hLc_gt : ∀ r : Fin m, d + 1 ≤ Lc r ↔
          ∃ h : d + 1 ≤ r.val, e r < e ⟨r.val - (d + 1), by omega⟩ + M := by
        intro r
        constructor
        · intro hd
          have hsub : (univ.filter fun a : Fin m => a < r ∧ e r < e a + M) ⊆ Iio r := by
            intro a ha; exact mem_Iio.mpr (mem_filter.mp ha).2.1
          have hbound : Lc r ≤ r.val := by
            have hc := card_le_card hsub
            simpa [Lc, Fin.card_Iio] using hc
          have hdr : d + 1 ≤ r.val := by omega
          refine ⟨hdr, ?_⟩
          by_contra hnot
          push_neg at hnot
          have hsub2 : (univ.filter fun a : Fin m => a < r ∧ e r < e a + M) ⊆
              Ioo ⟨r.val - (d + 1), by omega⟩ r := by
            intro a ha
            simp only [mem_filter, mem_univ, true_and, mem_Ioo] at ha ⊢
            refine ⟨?_, ha.1⟩
            by_contra hle2
            push_neg at hle2
            have := e.monotone hle2
            omega
          have hc := card_le_card hsub2
          have hIoo : (Ioo ⟨r.val - (d + 1), by omega⟩ r).card = d := by
            rw [Fin.card_Ioo]; simp; omega
          have : Lc r ≤ d := by simpa [Lc, hIoo] using hc
          omega
        · rintro ⟨hdr, hlt⟩
          have hsub : Ico ⟨r.val - (d + 1), by omega⟩ r ⊆
              (univ.filter fun a : Fin m => a < r ∧ e r < e a + M) := by
            intro a ha
            simp only [mem_Ico, mem_filter, mem_univ, true_and] at ha ⊢
            have hle := e.monotone ha.1
            exact ⟨ha.2, by omega⟩
          have hc := card_le_card hsub
          have hIco : (Ico ⟨r.val - (d + 1), by omega⟩ r).card = d + 1 := by
            rw [Fin.card_Ico]; simp; omega
          simpa [Lc, hIco] using hc
      refine card_bij (fun r hr => ⟨r.val - d, by omega⟩) (fun r hr => ?_)
        (fun r₁ hr₁ r₂ hr₂ h => ?_) (fun a ha => ?_)
      · simp only [mem_filter, mem_univ, true_and] at hr
        have hge := (hLc_ge r).mp (by omega)
        have hngt : ¬ (d + 1 ≤ Lc r) := by omega
        rw [hLc_gt] at hngt
        rcases hge with ⟨hdr, hlt⟩
        rw [mem_sdiff]
        constructor
        · simp only [U, mem_filter, mem_univ, true_and]
          refine ⟨by omega, ?_⟩
          have h1 : (⟨(⟨r.val - d, by omega⟩ : Fin m).val + d, by dsimp; omega⟩ : Fin m) = r :=
            Fin.ext (by dsimp; omega)
          rwa [h1]
        · simp only [E', mem_filter, mem_univ, true_and]
          rintro ⟨h0, h2, hlt2⟩
          apply hngt
          refine ⟨by omega, ?_⟩
          have h1 : (⟨(⟨r.val - d, by omega⟩ : Fin m).val + d, h2⟩ : Fin m) = r :=
            Fin.ext (by dsimp; omega)
          have h2' : (⟨(⟨r.val - d, by omega⟩ : Fin m).val - 1, by dsimp; omega⟩ : Fin m) = ⟨r.val - (d + 1), by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rwa [h1, h2'] at hlt2
      · simp only [mem_filter, mem_univ, true_and] at hr₁ hr₂
        have h1 := ((hLc_ge r₁).mp (by omega)).1
        have h2 := ((hLc_ge r₂).mp (by omega)).1
        have hv := congrArg Fin.val h
        simp at hv
        exact Fin.ext (by omega)
      · rw [mem_sdiff] at ha
        simp only [U, E', mem_filter, mem_univ, true_and] at ha
        rcases ha with ⟨⟨h, hlt⟩, hnot⟩
        refine ⟨⟨a.val + d, h⟩, ?_, Fin.ext (by simp)⟩
        simp only [mem_filter, mem_univ, true_and]
        have hge : d ≤ Lc ⟨a.val + d, h⟩ := (hLc_ge _).mpr ⟨by dsimp; omega, by
          have h1 : (⟨(⟨a.val + d, h⟩ : Fin m).val - d, by dsimp; omega⟩ : Fin m) = a :=
            Fin.ext (by dsimp; omega)
          rwa [h1]⟩
        have hngt : ¬ (d + 1 ≤ Lc ⟨a.val + d, h⟩) := by
          rw [hLc_gt]; rintro ⟨hdr, hlt2⟩
          dsimp at hdr
          apply hnot
          refine ⟨by omega, h, ?_⟩
          have h1 : (⟨(⟨a.val + d, h⟩ : Fin m).val - (d + 1), by dsimp; omega⟩ : Fin m) = ⟨a.val - 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rwa [h1] at hlt2
        omega
    have hRc_card : (univ.filter fun l : Fin m => Rc l = d).card = (U \ E).card := by
      congr 1; ext l; simp [hRc_eq]
    rw [hLc_card, hRc_card, card_sdiff_of_subset hE'sub, card_sdiff_of_subset hEsub, hEE']
  have hL_group : (∑ r : Fin m, Tvar ^ Lc r) =
      ∑ d ∈ range m, ((univ.filter fun r : Fin m => Lc r = d).card : Poly) * Tvar ^ d := by
    rw [← sum_fiberwise_of_maps_to (g := Lc) (t := range m)]
    · refine sum_congr rfl fun d _ => ?_
      rw [sum_congr rfl fun r hr => by rw [(mem_filter.mp hr).2], sum_const, nsmul_eq_mul]
    · intro r _
      rw [mem_range]
      have hsub : (univ.filter fun a : Fin m => a < r ∧ e r < e a + M) ⊆ Iio r :=
        fun a ha => mem_Iio.mpr (mem_filter.mp ha).2.1
      have := card_le_card hsub
      rw [Fin.card_Iio] at this
      exact lt_of_le_of_lt this r.isLt
  have hR_group : (∑ l : Fin m, Tvar ^ Rc l) =
      ∑ d ∈ range m, ((univ.filter fun l : Fin m => Rc l = d).card : Poly) * Tvar ^ d := by
    rw [← sum_fiberwise_of_maps_to (g := Rc) (t := range m)]
    · refine sum_congr rfl fun d _ => ?_
      rw [sum_congr rfl fun l hl => by rw [(mem_filter.mp hl).2], sum_const, nsmul_eq_mul]
    · intro l _
      rw [mem_range]
      have hsub : (univ.filter fun b : Fin m => l < b ∧ e b < e l + M) ⊆ Ioi l :=
        fun b hb => mem_Ioi.mpr (mem_filter.mp hb).2.1
      have := card_le_card hsub
      have hlt : (Ioi l).card < m := by
        rw [Fin.card_Ioi]; omega
      exact lt_of_le_of_lt this hlt
  rw [hL_group, hR_group]
  exact sum_congr rfl fun d _ => by rw [hcard d]

/-- Case 2 of `alpha_comm`: for fixed `S`, summing over `i ∈ S` gives equal `t`-polynomials. -/
private lemma alpha_sum_not_mem {ℓ : ℕ} {pos₀ : Vec ℓ} (hinj : Function.Injective pos₀)
    (A : Vec ℓ) (S : Finset (Fin ℓ)) :
    (∑ i ∈ S, Tvar ^ (blockDinv pos₀ A (S.erase i) + raiseDinv pos₀ (A + ind (S.erase i)) i)) =
      ∑ i ∈ S, Tvar ^ (raiseDinv pos₀ A i + blockDinv pos₀ (A + unitVec i) (S.erase i)) := by
  have hL : (∑ i ∈ S, Tvar ^ (blockDinv pos₀ A (S.erase i) + raiseDinv pos₀ (A + ind (S.erase i)) i)) =
      Tvar ^ blockDinv pos₀ A S * ∑ i ∈ S, Tvar ^ (S.filter fun u => beats pos₀ A u i).card := by
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [alpha_dinv_not_mem_lhs pos₀ A hi, pow_add]
  have hR : (∑ i ∈ S, Tvar ^ (raiseDinv pos₀ A i + blockDinv pos₀ (A + unitVec i) (S.erase i))) =
      Tvar ^ blockDinv pos₀ A S * ∑ i ∈ S, Tvar ^ (S.filter fun v => beats pos₀ A i v).card := by
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [alpha_dinv_not_mem_rhs pos₀ A hi, pow_add]
  rw [hL, hR]
  congr 1
  let T := S.image (corePosVal pos₀ A)
  have hφinj := corePosVal_injective hinj A
  have hTcard : T.card = S.card := card_image_of_injective S hφinj
  let e : Fin S.card ↪o ℕ := T.orderEmbOfFin hTcard
  have hM : 0 < posScale pos₀ := by unfold posScale; omega
  have h_bij_val : ∀ r : Fin S.card, ∃! i ∈ S, corePosVal pos₀ A i = e r := by
    intro r
    have hmem : e r ∈ T := orderEmbOfFin_mem T hTcard r
    rcases mem_image.mp hmem with ⟨i, hiS, hiEq⟩
    exact ⟨i, ⟨hiS, hiEq⟩, fun j ⟨_, hjEq⟩ => hφinj (hjEq.trans hiEq.symm)⟩
  have hL_eq : (∑ i ∈ S, Tvar ^ (S.filter fun u => beats pos₀ A u i).card) =
      ∑ r : Fin S.card, Tvar ^ (univ.filter fun a : Fin S.card => a < r ∧ e r < e a + posScale pos₀).card := by
    refine sum_bij (fun i hi => (T.orderIsoOfFin hTcard).symm ⟨corePosVal pos₀ A i, mem_image_of_mem _ hi⟩)
      (fun _ _ => mem_univ _) (fun i₁ hi₁ i₂ hi₂ h => ?_) (fun r _ => ?_) (fun i hi => ?_)
    · have := congrArg (fun x => (T.orderIsoOfFin hTcard x).1) h
      simp only [OrderIso.apply_symm_apply] at this
      exact hφinj this
    · rcases h_bij_val r with ⟨i, ⟨hiS, hiEq⟩, _⟩
      refine ⟨i, hiS, ?_⟩
      apply (T.orderIsoOfFin hTcard).injective
      apply Subtype.ext; simpa [e] using hiEq
    · let r := (T.orderIsoOfFin hTcard).symm ⟨corePosVal pos₀ A i, mem_image_of_mem _ hi⟩
      have her : e r = corePosVal pos₀ A i := by
        change (T.orderIsoOfFin hTcard r).1 = corePosVal pos₀ A i
        simp [r]
      congr 1
      refine card_bij (fun u hu => (T.orderIsoOfFin hTcard).symm ⟨corePosVal pos₀ A u, mem_image_of_mem _ (mem_filter.mp hu).1⟩)
        (fun u hu => ?_) (fun u₁ _ u₂ _ h => ?_) (fun a ha => ?_)
      · simp only [mem_filter, mem_univ, true_and] at hu ⊢
        have hb := (beats_iff_corePosVal pos₀ A u i).mp hu.2
        let a := (T.orderIsoOfFin hTcard).symm ⟨corePosVal pos₀ A u, mem_image_of_mem _ hu.1⟩
        have hea : e a = corePosVal pos₀ A u := by change (T.orderIsoOfFin hTcard a).1 = _; simp [a]
        exact ⟨e.lt_iff_lt.mp (by rw [hea, her]; exact hb.1), by rw [hea, her]; exact hb.2⟩
      · have := congrArg (fun x => (T.orderIsoOfFin hTcard x).1) h
        simp only [OrderIso.apply_symm_apply] at this
        exact hφinj this
      · simp only [mem_filter, mem_univ, true_and] at ha
        rcases h_bij_val a with ⟨u, ⟨huS, huEq⟩, _⟩
        refine ⟨u, ?_, ?_⟩
        · rw [mem_filter]
          refine ⟨huS, (beats_iff_corePosVal pos₀ A u i).mpr ?_⟩
          rw [huEq, ← her]
          exact ⟨e.strictMono ha.1, ha.2⟩
        · apply (T.orderIsoOfFin hTcard).injective
          apply Subtype.ext; simpa [e] using huEq
  have hR_eq : (∑ i ∈ S, Tvar ^ (S.filter fun v => beats pos₀ A i v).card) =
      ∑ l : Fin S.card, Tvar ^ (univ.filter fun b : Fin S.card => l < b ∧ e b < e l + posScale pos₀).card := by
    refine sum_bij (fun i hi => (T.orderIsoOfFin hTcard).symm ⟨corePosVal pos₀ A i, mem_image_of_mem _ hi⟩)
      (fun _ _ => mem_univ _) (fun i₁ hi₁ i₂ hi₂ h => ?_) (fun l _ => ?_) (fun i hi => ?_)
    · have := congrArg (fun x => (T.orderIsoOfFin hTcard x).1) h
      simp only [OrderIso.apply_symm_apply] at this
      exact hφinj this
    · rcases h_bij_val l with ⟨i, ⟨hiS, hiEq⟩, _⟩
      refine ⟨i, hiS, ?_⟩
      apply (T.orderIsoOfFin hTcard).injective
      apply Subtype.ext; simpa [e] using hiEq
    · let l := (T.orderIsoOfFin hTcard).symm ⟨corePosVal pos₀ A i, mem_image_of_mem _ hi⟩
      have hel : e l = corePosVal pos₀ A i := by
        change (T.orderIsoOfFin hTcard l).1 = corePosVal pos₀ A i
        simp [l]
      congr 1
      refine card_bij (fun v hv => (T.orderIsoOfFin hTcard).symm ⟨corePosVal pos₀ A v, mem_image_of_mem _ (mem_filter.mp hv).1⟩)
        (fun v hv => ?_) (fun v₁ _ v₂ _ h => ?_) (fun b hb => ?_)
      · simp only [mem_filter, mem_univ, true_and] at hv ⊢
        have hb := (beats_iff_corePosVal pos₀ A i v).mp hv.2
        let b := (T.orderIsoOfFin hTcard).symm ⟨corePosVal pos₀ A v, mem_image_of_mem _ hv.1⟩
        have heb : e b = corePosVal pos₀ A v := by change (T.orderIsoOfFin hTcard b).1 = _; simp [b]
        exact ⟨e.lt_iff_lt.mp (by rw [hel, heb]; exact hb.1), by rw [hel, heb]; exact hb.2⟩
      · have := congrArg (fun x => (T.orderIsoOfFin hTcard x).1) h
        simp only [OrderIso.apply_symm_apply] at this
        exact hφinj this
      · simp only [mem_filter, mem_univ, true_and] at hb
        rcases h_bij_val b with ⟨v, ⟨hvS, hvEq⟩, _⟩
        refine ⟨v, ?_, ?_⟩
        · rw [mem_filter]
          refine ⟨hvS, (beats_iff_corePosVal pos₀ A i v).mpr ?_⟩
          rw [hvEq, ← hel]
          exact ⟨e.strictMono hb.1, hb.2⟩
        · apply (T.orderIsoOfFin hTcard).injective
          apply Subtype.ext; simpa [e] using hvEq
  rw [hL_eq, hR_eq]
  exact window_left_right_poly e (posScale pos₀) hM

/-- **Module M1 Main Theorem (`alpha_comm`)**:
Commutation of a block of arbitrary size `I` with a singleton `{i}` in generating-function form. -/
theorem alpha_comm {ℓ : ℕ} {pos₀ : Vec ℓ} (hinj : Function.Injective pos₀)
    (A : Vec ℓ) (f : Vec ℓ → Poly) :
    (∑ I : Finset (Fin ℓ), ∑ i : Fin ℓ,
        Tvar ^ (blockDinv pos₀ A I + raiseDinv pos₀ (A + ind I) i) * f (A + ind I + unitVec i)) =
      ∑ i : Fin ℓ, ∑ I : Finset (Fin ℓ),
        Tvar ^ (raiseDinv pos₀ A i + blockDinv pos₀ (A + unitVec i) I) * f (A + unitVec i + ind I) := by
  -- Split each side into `i ∈ I` and `i ∉ I`
  have hsplitL : (∑ I : Finset (Fin ℓ), ∑ i : Fin ℓ,
      Tvar ^ (blockDinv pos₀ A I + raiseDinv pos₀ (A + ind I) i) * f (A + ind I + unitVec i)) =
      (∑ I : Finset (Fin ℓ), ∑ i ∈ I,
        Tvar ^ (blockDinv pos₀ A I + raiseDinv pos₀ (A + ind I) i) * f (A + ind I + unitVec i)) +
      (∑ I : Finset (Fin ℓ), ∑ i ∈ univ.filter (· ∉ I),
        Tvar ^ (blockDinv pos₀ A I + raiseDinv pos₀ (A + ind I) i) * f (A + ind I + unitVec i)) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun I _ => ?_
    rw [← sum_filter_add_sum_filter_not univ (· ∈ I)]
    congr 1
    congr 1; ext i; simp
  have hsplitR : (∑ i : Fin ℓ, ∑ I : Finset (Fin ℓ),
      Tvar ^ (raiseDinv pos₀ A i + blockDinv pos₀ (A + unitVec i) I) * f (A + unitVec i + ind I)) =
      (∑ I : Finset (Fin ℓ), ∑ i ∈ I,
        Tvar ^ (raiseDinv pos₀ A i + blockDinv pos₀ (A + unitVec i) I) * f (A + unitVec i + ind I)) +
      (∑ I : Finset (Fin ℓ), ∑ i ∈ univ.filter (· ∉ I),
        Tvar ^ (raiseDinv pos₀ A i + blockDinv pos₀ (A + unitVec i) I) * f (A + unitVec i + ind I)) := by
    rw [sum_comm, ← sum_add_distrib]
    refine sum_congr rfl fun I _ => ?_
    rw [← sum_filter_add_sum_filter_not univ (· ∈ I)]
    congr 1
    congr 1; ext i; simp
  rw [hsplitL, hsplitR]
  refine congrArg₂ (· + ·) ?_ ?_
  · -- Part 1: `i ∈ I` matches term by term
    refine sum_congr rfl fun I _ => sum_congr rfl fun i hi => ?_
    rw [alpha_dinv_mem pos₀ A hi, show A + ind I + unitVec i = A + unitVec i + ind I by
      ext j; simp; omega]
  · -- Part 2: `i ∉ I`, re-index by `S = insert i I` (so `I = S.erase i`)
    have hL2 : (∑ I : Finset (Fin ℓ), ∑ i ∈ univ.filter (· ∉ I),
        Tvar ^ (blockDinv pos₀ A I + raiseDinv pos₀ (A + ind I) i) * f (A + ind I + unitVec i)) =
        ∑ S : Finset (Fin ℓ), (∑ i ∈ S,
          Tvar ^ (blockDinv pos₀ A (S.erase i) + raiseDinv pos₀ (A + ind (S.erase i)) i)) *
          f (A + ind S) := by
      simp_rw [sum_mul]
      rw [sum_sigma', sum_sigma']
      refine sum_bij (fun p _ => ⟨insert p.2 p.1, p.2⟩) (fun p _ => ?_) (fun p₁ hp₁ p₂ hp₂ h => ?_)
        (fun q hq => ?_) (fun p hp => ?_)
      · simp
      · simp only [mem_sigma, mem_univ, true_and, mem_filter] at hp₁ hp₂
        have h2 : p₁.2 = p₂.2 := congrArg Sigma.snd h
        have h1 : insert p₁.2 p₁.1 = insert p₂.2 p₂.1 := congrArg Sigma.fst h
        have hI : p₁.1 = p₂.1 := by
          rw [← erase_insert hp₁, ← erase_insert hp₂, h1, h2]
        exact Sigma.ext hI (heq_of_eq h2)
      · simp only [mem_sigma, mem_univ, true_and] at hq
        refine ⟨⟨q.1.erase q.2, q.2⟩, ?_, ?_⟩
        · simp [notMem_erase]
        · exact Sigma.ext (insert_erase hq) HEq.rfl
      · simp only [mem_sigma, mem_univ, true_and, mem_filter] at hp
        rw [erase_insert hp, ind_insert hp, add_assoc]
    have hR2 : (∑ I : Finset (Fin ℓ), ∑ i ∈ univ.filter (· ∉ I),
        Tvar ^ (raiseDinv pos₀ A i + blockDinv pos₀ (A + unitVec i) I) * f (A + unitVec i + ind I)) =
        ∑ S : Finset (Fin ℓ), (∑ i ∈ S,
          Tvar ^ (raiseDinv pos₀ A i + blockDinv pos₀ (A + unitVec i) (S.erase i))) *
          f (A + ind S) := by
      simp_rw [sum_mul]
      rw [sum_sigma', sum_sigma']
      refine sum_bij (fun p _ => ⟨insert p.2 p.1, p.2⟩) (fun p _ => ?_) (fun p₁ hp₁ p₂ hp₂ h => ?_)
        (fun q hq => ?_) (fun p hp => ?_)
      · simp
      · simp only [mem_sigma, mem_univ, true_and, mem_filter] at hp₁ hp₂
        have h2 : p₁.2 = p₂.2 := congrArg Sigma.snd h
        have h1 : insert p₁.2 p₁.1 = insert p₂.2 p₂.1 := congrArg Sigma.fst h
        have hI : p₁.1 = p₂.1 := by
          rw [← erase_insert hp₁, ← erase_insert hp₂, h1, h2]
        exact Sigma.ext hI (heq_of_eq h2)
      · simp only [mem_sigma, mem_univ, true_and] at hq
        refine ⟨⟨q.1.erase q.2, q.2⟩, ?_, ?_⟩
        · simp [notMem_erase]
        · exact Sigma.ext (insert_erase hq) HEq.rfl
      · simp only [mem_sigma, mem_univ, true_and, mem_filter] at hp
        rw [erase_insert hp, ind_insert hp]
        have hadd : A + unitVec p.2 + ind p.1 = A + (ind p.1 + unitVec p.2) := by
          ext j; simp; omega
        rw [hadd]
    rw [hL2, hR2]
    exact sum_congr rfl fun S _ => by rw [alpha_sum_not_mem hinj A S]

/-! ## Module M2: Recursive `L`, `Ltilde`, `R`, `Rtilde` and Claim $\gamma$ (`gamma_eq`) -/

def zeroCount {ℓ : ℕ} (C : Vec ℓ) : ℕ := (univ.filter fun k : Fin ℓ => C k = 0).card

noncomputable def tNum (h : ℕ) : Poly := ∑ m ∈ range h, Tvar ^ m

lemma tNum_zero : tNum 0 = 0 := by simp [tNum]

lemma tNum_one : tNum 1 = 1 := by simp [tNum]

lemma tNum_succ (h : ℕ) : tNum (h + 1) = 1 + Tvar * tNum h := by
  unfold tNum
  rw [sum_range_succ', pow_zero, add_comm]
  congr 1
  rw [mul_sum]
  exact sum_congr rfl fun m _ => by rw [pow_succ']

/-- Structural helper for `L` in dimension `ℓ + 1`, recursing on `n = A (Fin.last ℓ)`. -/
private noncomputable def LAux {ℓ : ℕ} (Lprev : Vec ℓ → Vec ℓ → Vec ℓ → Poly)
    (pos₀ : Vec (ℓ + 1)) : ℕ → Vec (ℓ + 1) → Vec (ℓ + 1) → Poly
  | 0, A, u =>
    if u (Fin.last ℓ) = 0 then Lprev (dropLast pos₀) (dropLast A) (dropLast u) else 0
  | n + 1, A, u =>
    let C := decAt A (Fin.last ℓ)
    (∑ v : Fin (ℓ + 1), if 0 < u v then LAux Lprev pos₀ n C (decAt u v) else 0) -
      ∑ v : Fin ℓ, Tvar ^ (raiseDinv pos₀ C v.castSucc) *
        LAux Lprev pos₀ n (incAt C v.castSucc) u

/-- Bar-free left expansion polynomial `L ℓ pos₀ A u ∈ ℤ[t]` (pure structural recursion). -/
noncomputable def L : (ℓ : ℕ) → Vec ℓ → Vec ℓ → Vec ℓ → Poly
  | 0, _, _, _ => 1
  | ℓ + 1, pos₀, A, u => LAux (L ℓ) pos₀ (A (Fin.last ℓ)) A u

/-- Structural helper for `Ltilde` in dimension `ℓ + 1`, recursing on `n = A (Fin.last ℓ)`. -/
private noncomputable def LtildeAux {ℓ : ℕ} (Lprev : Vec ℓ → Vec ℓ → Vec ℓ → Poly)
    (pos₀ : Vec (ℓ + 1)) : ℕ → Vec (ℓ + 1) → Vec (ℓ + 1) → Poly
  | 0, A, u =>
    if u (Fin.last ℓ) = 0 then Lprev (dropLast pos₀) (dropLast A) (dropLast u) else 0
  | n + 1, A, u =>
    let C := decAt A (Fin.last ℓ)
    (∑ v : Fin (ℓ + 1), if 0 < u v then LtildeAux Lprev pos₀ n C (decAt u v) else 0) -
      (∑ v : Fin ℓ, Tvar ^ (raiseDinv pos₀ C v.castSucc) *
        LtildeAux Lprev pos₀ n (incAt C v.castSucc) u) +
      tNum (zeroCount C) * LtildeAux Lprev pos₀ n C u

/-- Left expansion polynomial with bars allowed `Ltilde ℓ pos₀ A u ∈ ℤ[t]` (pure structural recursion). -/
noncomputable def Ltilde : (ℓ : ℕ) → Vec ℓ → Vec ℓ → Vec ℓ → Poly
  | 0, _, _, _ => 1
  | ℓ + 1, pos₀, A, u => LtildeAux (Ltilde ℓ) pos₀ (A (Fin.last ℓ)) A u

/-- Bar-free right expansion polynomial `R`, defined by `Fin.rev` duality from `L`. -/
noncomputable def R (ℓ : ℕ) (pos₀ A v : Vec ℓ) : Poly :=
  L ℓ (revVec pos₀) (revVec A) (revVec v)

/-- Right expansion polynomial with bars `Rtilde`, defined by `Fin.rev` duality from `Ltilde`. -/
noncomputable def Rtilde (ℓ : ℕ) (pos₀ A v : Vec ℓ) : Poly :=
  Ltilde ℓ (revVec pos₀) (revVec A) (revVec v)

lemma L_zero (pos₀ A u : Vec 0) : L 0 pos₀ A u = 1 := rfl

lemma L_of_last_zero {ℓ : ℕ} (pos₀ A u : Vec (ℓ + 1)) (hA : A (Fin.last ℓ) = 0) :
    L (ℓ + 1) pos₀ A u =
      if u (Fin.last ℓ) = 0 then L ℓ (dropLast pos₀) (dropLast A) (dropLast u) else 0 := by
  simp only [L, hA, LAux]

lemma L_of_last_pos {ℓ : ℕ} (pos₀ A u : Vec (ℓ + 1)) (hA : 0 < A (Fin.last ℓ)) :
    L (ℓ + 1) pos₀ A u =
      (∑ v : Fin (ℓ + 1), if 0 < u v then L (ℓ + 1) pos₀ (decAt A (Fin.last ℓ)) (decAt u v) else 0) -
        ∑ v : Fin ℓ, Tvar ^ (raiseDinv pos₀ (decAt A (Fin.last ℓ)) v.castSucc) *
          L (ℓ + 1) pos₀ (incAt (decAt A (Fin.last ℓ)) v.castSucc) u := by
  cases hn : A (Fin.last ℓ) with
  | zero => omega
  | succ n =>
    have hC : decAt A (Fin.last ℓ) (Fin.last ℓ) = n := by simp [decAt, hn]
    have hinc : ∀ v : Fin ℓ, incAt (decAt A (Fin.last ℓ)) v.castSucc (Fin.last ℓ) = n := fun v => by
      have hne : (Fin.last ℓ : Fin (ℓ + 1)) ≠ v.castSucc := (Fin.castSucc_lt_last v).ne'
      simp [incAt, decAt, hne, hn]
    simp only [L, hn, LAux, hC, hinc]

lemma Ltilde_zero (pos₀ A u : Vec 0) : Ltilde 0 pos₀ A u = 1 := rfl

lemma Ltilde_of_last_zero {ℓ : ℕ} (pos₀ A u : Vec (ℓ + 1)) (hA : A (Fin.last ℓ) = 0) :
    Ltilde (ℓ + 1) pos₀ A u =
      if u (Fin.last ℓ) = 0 then Ltilde ℓ (dropLast pos₀) (dropLast A) (dropLast u) else 0 := by
  simp only [Ltilde, hA, LtildeAux]

lemma Ltilde_of_last_pos {ℓ : ℕ} (pos₀ A u : Vec (ℓ + 1)) (hA : 0 < A (Fin.last ℓ)) :
    Ltilde (ℓ + 1) pos₀ A u =
      (∑ v : Fin (ℓ + 1), if 0 < u v then Ltilde (ℓ + 1) pos₀ (decAt A (Fin.last ℓ)) (decAt u v) else 0) -
        (∑ v : Fin ℓ, Tvar ^ (raiseDinv pos₀ (decAt A (Fin.last ℓ)) v.castSucc) *
          Ltilde (ℓ + 1) pos₀ (incAt (decAt A (Fin.last ℓ)) v.castSucc) u) +
        tNum (zeroCount (decAt A (Fin.last ℓ))) * Ltilde (ℓ + 1) pos₀ (decAt A (Fin.last ℓ)) u := by
  cases hn : A (Fin.last ℓ) with
  | zero => omega
  | succ n =>
    have hC : decAt A (Fin.last ℓ) (Fin.last ℓ) = n := by simp [decAt, hn]
    have hinc : ∀ v : Fin ℓ, incAt (decAt A (Fin.last ℓ)) v.castSucc (Fin.last ℓ) = n := fun v => by
      have hne : (Fin.last ℓ : Fin (ℓ + 1)) ≠ v.castSucc := (Fin.castSucc_lt_last v).ne'
      simp [incAt, decAt, hne, hn]
    simp only [Ltilde, hn, LtildeAux, hC, hinc]

lemma R_zero (pos₀ A v : Vec 0) : R 0 pos₀ A v = 1 := L_zero _ _ _

lemma R_of_first_zero {ℓ : ℕ} (pos₀ A v : Vec (ℓ + 1)) (hA : A 0 = 0) :
    R (ℓ + 1) pos₀ A v =
      if v 0 = 0 then R ℓ (dropFirst pos₀) (dropFirst A) (dropFirst v) else 0 := by
  unfold R
  rw [L_of_last_zero _ _ _ (by simp [Fin.rev_last, hA])]
  simp only [revVec_apply, Fin.rev_last, dropLast_revVec]

lemma R_of_first_pos {ℓ : ℕ} (pos₀ A v : Vec (ℓ + 1)) (hA : 0 < A 0) :
    R (ℓ + 1) pos₀ A v =
      (∑ w : Fin (ℓ + 1), if 0 < v w then R (ℓ + 1) pos₀ (decAt A 0) (decAt v w) else 0) -
        ∑ w : Fin ℓ, Tvar ^ (raiseDinvR pos₀ (decAt A 0) w.succ) *
          R (ℓ + 1) pos₀ (incAt (decAt A 0) w.succ) v := by
  unfold R
  rw [L_of_last_pos _ _ _ (by simp [Fin.rev_last, hA])]
  have hC : decAt (revVec A) (Fin.last ℓ) = revVec (decAt A 0) := by
    rw [revVec_decAt, Fin.rev_zero]
  rw [hC]
  refine congrArg₂ (· - ·) ?_ ?_
  · refine sum_bij (fun w _ => w.rev) (fun _ _ => mem_univ _)
      (fun _ _ _ _ h => Fin.rev_injective h) (fun w _ => ⟨w.rev, mem_univ _, Fin.rev_rev w⟩) ?_
    intro w _
    simp only [revVec_apply, revVec_decAt, Fin.rev_rev]
  · refine sum_bij (fun w _ => w.rev) (fun _ _ => mem_univ _)
      (fun _ _ _ _ h => Fin.rev_injective h) (fun w _ => ⟨w.rev, mem_univ _, Fin.rev_rev w⟩) ?_
    intro w _
    rw [raiseDinv_revVec, Fin.rev_castSucc, revVec_incAt, Fin.rev_succ, Fin.rev_rev]

lemma Rtilde_zero (pos₀ A v : Vec 0) : Rtilde 0 pos₀ A v = 1 := Ltilde_zero _ _ _

lemma Rtilde_of_first_zero {ℓ : ℕ} (pos₀ A v : Vec (ℓ + 1)) (hA : A 0 = 0) :
    Rtilde (ℓ + 1) pos₀ A v =
      if v 0 = 0 then Rtilde ℓ (dropFirst pos₀) (dropFirst A) (dropFirst v) else 0 := by
  unfold Rtilde
  rw [Ltilde_of_last_zero _ _ _ (by simp [Fin.rev_last, hA])]
  simp only [revVec_apply, Fin.rev_last, dropLast_revVec]

lemma zeroCount_revVec {ℓ : ℕ} (C : Vec ℓ) : zeroCount (revVec C) = zeroCount C := by
  unfold zeroCount
  refine card_bij (fun k _ => k.rev) (fun k hk => ?_) (fun _ _ _ _ h => Fin.rev_injective h)
    (fun k hk => ⟨k.rev, mem_filter.mpr ⟨mem_univ _, by
      rw [revVec_apply, Fin.rev_rev]; exact (mem_filter.mp hk).2⟩, Fin.rev_rev k⟩)
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hk).2⟩

lemma Rtilde_of_first_pos {ℓ : ℕ} (pos₀ A v : Vec (ℓ + 1)) (hA : 0 < A 0) :
    Rtilde (ℓ + 1) pos₀ A v =
      (∑ w : Fin (ℓ + 1), if 0 < v w then Rtilde (ℓ + 1) pos₀ (decAt A 0) (decAt v w) else 0) -
        (∑ w : Fin ℓ, Tvar ^ (raiseDinvR pos₀ (decAt A 0) w.succ) *
          Rtilde (ℓ + 1) pos₀ (incAt (decAt A 0) w.succ) v) +
        tNum (zeroCount (decAt A 0)) * Rtilde (ℓ + 1) pos₀ (decAt A 0) v := by
  unfold Rtilde
  rw [Ltilde_of_last_pos _ _ _ (by simp [Fin.rev_last, hA])]
  have hC : decAt (revVec A) (Fin.last ℓ) = revVec (decAt A 0) := by
    rw [revVec_decAt, Fin.rev_zero]
  rw [hC, zeroCount_revVec]
  refine congrArg (· + _) (congrArg₂ (· - ·) ?_ ?_)
  · refine sum_bij (fun w _ => w.rev) (fun _ _ => mem_univ _)
      (fun _ _ _ _ h => Fin.rev_injective h) (fun w _ => ⟨w.rev, mem_univ _, Fin.rev_rev w⟩) ?_
    intro w _
    simp only [revVec_apply, revVec_decAt, Fin.rev_rev]
  · refine sum_bij (fun w _ => w.rev) (fun _ _ => mem_univ _)
      (fun _ _ _ _ h => Fin.rev_injective h) (fun w _ => ⟨w.rev, mem_univ _, Fin.rev_rev w⟩) ?_
    intro w _
    rw [raiseDinv_revVec, Fin.rev_castSucc, revVec_incAt, Fin.rev_succ, Fin.rev_rev]

lemma L_eq_zero_of_sum_ne {ℓ : ℕ} (pos₀ A u : Vec ℓ) (hne : vecSum u ≠ vecSum A) :
    L ℓ pos₀ A u = 0 := by
  revert pos₀ u hne
  refine vec_last_ind (fun ℓ A => ∀ pos₀ u, vecSum u ≠ vecSum A → L ℓ pos₀ A u = 0)
    (fun A pos₀ u hne => (hne (by simp [vecSum])).elim)
    (fun ℓ A hA ih pos₀ u hne => ?_)
    (fun ℓ A hA ih pos₀ u hne => ?_) ℓ A
  · rw [L_of_last_zero pos₀ A u hA]
    split_ifs with hu
    · exact ih (dropLast pos₀) (dropLast u) (by
        have h1 := vecSum_succ u; have h2 := vecSum_succ A; omega)
    · rfl
  · rw [L_of_last_pos pos₀ A u hA]
    have hsumC : vecSum (decAt A (Fin.last ℓ)) + 1 = vecSum A := vecSum_decAt A (Fin.last ℓ) hA
    have hs1 : (∑ v : Fin (ℓ + 1), if 0 < u v then L (ℓ + 1) pos₀ (decAt A (Fin.last ℓ)) (decAt u v) else 0) = 0 := by
      refine sum_eq_zero fun v _ => ?_
      split_ifs with huv
      · exact ih (decAt A (Fin.last ℓ)) (by simp [decAt]; omega) pos₀ (decAt u v) (by
          have := vecSum_decAt u v huv; omega)
      · rfl
    have hs2 : (∑ v : Fin ℓ, Tvar ^ (raiseDinv pos₀ (decAt A (Fin.last ℓ)) v.castSucc) *
        L (ℓ + 1) pos₀ (incAt (decAt A (Fin.last ℓ)) v.castSucc) u) = 0 := by
      refine sum_eq_zero fun v _ => ?_
      have hneL : (Fin.last ℓ : Fin (ℓ + 1)) ≠ v.castSucc := (Fin.castSucc_lt_last v).ne'
      have hsumInc : vecSum (incAt (decAt A (Fin.last ℓ)) v.castSucc) = vecSum A := by
        rw [vecSum_incAt]; omega
      rw [ih (incAt (decAt A (Fin.last ℓ)) v.castSucc) (by simp [incAt, decAt, hneL]; omega)
        pos₀ u (by omega), mul_zero]
    rw [hs1, hs2, sub_self]

lemma Ltilde_eq_zero_of_sum_gt {ℓ : ℕ} (pos₀ A u : Vec ℓ) (hgt : vecSum A < vecSum u) :
    Ltilde ℓ pos₀ A u = 0 := by
  revert pos₀ u hgt
  refine vec_last_ind (fun ℓ A => ∀ pos₀ u, vecSum A < vecSum u → Ltilde ℓ pos₀ A u = 0)
    (fun A pos₀ u hgt => by simp [vecSum] at hgt)
    (fun ℓ A hA ih pos₀ u hgt => ?_)
    (fun ℓ A hA ih pos₀ u hgt => ?_) ℓ A
  · rw [Ltilde_of_last_zero pos₀ A u hA]
    split_ifs with hu
    · exact ih (dropLast pos₀) (dropLast u) (by
        have h1 := vecSum_succ u; have h2 := vecSum_succ A; omega)
    · rfl
  · rw [Ltilde_of_last_pos pos₀ A u hA]
    have hsumC : vecSum (decAt A (Fin.last ℓ)) + 1 = vecSum A := vecSum_decAt A (Fin.last ℓ) hA
    have hs1 : (∑ v : Fin (ℓ + 1), if 0 < u v then Ltilde (ℓ + 1) pos₀ (decAt A (Fin.last ℓ)) (decAt u v) else 0) = 0 := by
      refine sum_eq_zero fun v _ => ?_
      split_ifs with huv
      · exact ih (decAt A (Fin.last ℓ)) (by simp [decAt]; omega) pos₀ (decAt u v) (by
          have := vecSum_decAt u v huv; omega)
      · rfl
    have hs2 : (∑ v : Fin ℓ, Tvar ^ (raiseDinv pos₀ (decAt A (Fin.last ℓ)) v.castSucc) *
        Ltilde (ℓ + 1) pos₀ (incAt (decAt A (Fin.last ℓ)) v.castSucc) u) = 0 := by
      refine sum_eq_zero fun v _ => ?_
      have hneL : (Fin.last ℓ : Fin (ℓ + 1)) ≠ v.castSucc := (Fin.castSucc_lt_last v).ne'
      have hsumInc : vecSum (incAt (decAt A (Fin.last ℓ)) v.castSucc) = vecSum A := by
        rw [vecSum_incAt]; omega
      rw [ih (incAt (decAt A (Fin.last ℓ)) v.castSucc) (by simp [incAt, decAt, hneL]; omega)
        pos₀ u (by omega), mul_zero]
    have hs3 : Ltilde (ℓ + 1) pos₀ (decAt A (Fin.last ℓ)) u = 0 :=
      ih (decAt A (Fin.last ℓ)) (by simp [decAt]; omega) pos₀ u (by omega)
    rw [hs1, hs2, hs3, mul_zero, sub_self, add_zero]

lemma R_eq_zero_of_sum_ne {ℓ : ℕ} (pos₀ A v : Vec ℓ) (hne : vecSum v ≠ vecSum A) :
    R ℓ pos₀ A v = 0 :=
  L_eq_zero_of_sum_ne _ _ _ (by rwa [vecSum_revVec, vecSum_revVec])

lemma Rtilde_eq_zero_of_sum_gt {ℓ : ℕ} (pos₀ A v : Vec ℓ) (hgt : vecSum A < vecSum v) :
    Rtilde ℓ pos₀ A v = 0 :=
  Ltilde_eq_zero_of_sum_gt _ _ _ (by rwa [vecSum_revVec, vecSum_revVec])

/-- Key zero-set dinv identity for `gamma_eq`: removing `i ∈ Z(C)` from a covering block `I'`
and raising `i` afterwards shifts dinv by `#{k ∈ Z(C) | pos₀ k < pos₀ i}`. -/
private lemma gamma_zero_dinv {ℓ : ℕ} (pos₀ C : Vec ℓ) {I' : Finset (Fin ℓ)}
    (hcov : ones ℓ ≤ C + ind I') {i : Fin ℓ} (hCi : C i = 0) :
    blockDinv pos₀ C (I'.erase i) + raiseDinv pos₀ (C + ind (I'.erase i)) i =
      blockDinv pos₀ C I' + (univ.filter fun k : Fin ℓ => C k = 0 ∧ pos₀ k < pos₀ i).card := by
  have hiI' : i ∈ I' := by
    have := hcov i; simp only [ones_apply, Pi.add_apply, ind_apply, hCi, zero_add] at this
    by_contra h; simp [h] at this
  rw [alpha_dinv_not_mem_lhs pos₀ C hiI']
  congr 1; congr 1; ext k
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨_, hbt⟩
    unfold beats at hbt
    rw [hCi] at hbt
    rcases hbt with ⟨hlt, hCk⟩ | ⟨_, hEq⟩
    · exact ⟨hCk.symm, hlt⟩
    · omega
  · rintro ⟨hCk, hlt⟩
    have hkI' : k ∈ I' := by
      have := hcov k; simp only [ones_apply, Pi.add_apply, ind_apply, hCk, zero_add] at this
      by_contra h; simp [h] at this
    exact ⟨hkI', Or.inl ⟨hlt, by omega⟩⟩

/-- Summing `t ^ #{k ∈ Z(C) | pos₀ k < pos₀ i}` over `i ∈ Z(C)` equals `tNum (zeroCount C)`. -/
private lemma sum_zero_rank_eq_tNum {ℓ : ℕ} {pos₀ : Vec ℓ} (hinj : Function.Injective pos₀)
    (C : Vec ℓ) :
    (∑ i ∈ univ.filter (fun k : Fin ℓ => C k = 0),
        Tvar ^ (univ.filter fun k : Fin ℓ => C k = 0 ∧ pos₀ k < pos₀ i).card) =
      tNum (zeroCount C) := by
  let Z := univ.filter fun k : Fin ℓ => C k = 0
  let T := Z.image pos₀
  have hTcard : T.card = Z.card := card_image_of_injective Z hinj
  let e : Fin Z.card ↪o ℕ := T.orderEmbOfFin hTcard
  unfold tNum zeroCount
  change (∑ i ∈ Z, Tvar ^ (univ.filter fun k : Fin ℓ => C k = 0 ∧ pos₀ k < pos₀ i).card) =
    ∑ m ∈ range Z.card, Tvar ^ m
  refine sum_bij (fun i hi => ((T.orderIsoOfFin hTcard).symm ⟨pos₀ i, mem_image_of_mem _ hi⟩).val)
    (fun i hi => mem_range.mpr ((T.orderIsoOfFin hTcard).symm ⟨pos₀ i, mem_image_of_mem _ hi⟩).isLt)
    (fun i₁ hi₁ i₂ hi₂ h => ?_) (fun m hm => ?_) (fun i hi => ?_)
  · have hEq : (T.orderIsoOfFin hTcard).symm ⟨pos₀ i₁, mem_image_of_mem _ hi₁⟩ =
        (T.orderIsoOfFin hTcard).symm ⟨pos₀ i₂, mem_image_of_mem _ hi₂⟩ := Fin.ext h
    have := congrArg (fun x => (T.orderIsoOfFin hTcard x).1) hEq
    simp only [OrderIso.apply_symm_apply] at this
    exact hinj this
  · let r : Fin Z.card := ⟨m, mem_range.mp hm⟩
    have hmem : e r ∈ T := orderEmbOfFin_mem T hTcard r
    rcases mem_image.mp hmem with ⟨i, hiZ, hiEq⟩
    refine ⟨i, hiZ, ?_⟩
    have : (T.orderIsoOfFin hTcard).symm ⟨pos₀ i, mem_image_of_mem _ hiZ⟩ = r := by
      apply (T.orderIsoOfFin hTcard).injective
      apply Subtype.ext; simpa [e] using hiEq
    simp [this, r]
  · let r := (T.orderIsoOfFin hTcard).symm ⟨pos₀ i, mem_image_of_mem _ hi⟩
    have her : e r = pos₀ i := by change (T.orderIsoOfFin hTcard r).1 = _; simp [r]
    congr 1
    have hcard : (univ.filter fun k : Fin ℓ => C k = 0 ∧ pos₀ k < pos₀ i).card = (Iio r).card := by
      refine card_bij (fun k hk => (T.orderIsoOfFin hTcard).symm ⟨pos₀ k, mem_image_of_mem _ (by
          simp only [Z, mem_filter, mem_univ, true_and] at hk ⊢; exact hk.1)⟩)
        (fun k hk => ?_) (fun k₁ _ k₂ _ h => ?_) (fun a ha => ?_)
      · simp only [mem_filter, mem_univ, true_and] at hk
        let a := (T.orderIsoOfFin hTcard).symm ⟨pos₀ k, mem_image_of_mem _ (by
          simp only [Z, mem_filter, mem_univ, true_and]; exact hk.1)⟩
        have hea : e a = pos₀ k := by change (T.orderIsoOfFin hTcard a).1 = _; simp [a]
        exact mem_Iio.mpr (e.lt_iff_lt.mp (by rw [hea, her]; exact hk.2))
      · have := congrArg (fun x => (T.orderIsoOfFin hTcard x).1) h
        simp only [OrderIso.apply_symm_apply] at this
        exact hinj this
      · have ha' := mem_Iio.mp ha
        have hmem : e a ∈ T := orderEmbOfFin_mem T hTcard a
        rcases mem_image.mp hmem with ⟨k, hkZ, hkEq⟩
        refine ⟨k, ?_, ?_⟩
        · simp only [Z, mem_filter, mem_univ, true_and] at hkZ ⊢
          exact ⟨hkZ, by rw [hkEq, ← her]; exact e.strictMono ha'⟩
        · apply (T.orderIsoOfFin hTcard).injective
          apply Subtype.ext; simpa [e] using hkEq
    rw [hcard, Fin.card_Iio]

/-- Inserting `Fin.last ℓ` into a shifted block preserves `blockDinv`. -/
private lemma blockDinv_insert_last {ℓ : ℕ} (pos₀ A : Vec (ℓ + 1)) (I' : Finset (Fin ℓ)) :
    blockDinv pos₀ A (insert (Fin.last ℓ) (I'.map Fin.castSuccEmb)) =
      blockDinv (dropLast pos₀) (dropLast A) I' := by
  let I := insert (Fin.last ℓ) (I'.map Fin.castSuccEmb)
  symm
  unfold blockDinv
  refine card_bij (fun p _ => (p.1.castSucc, p.2.castSucc)) (fun p hp => ?_)
    (fun a _ b _ h => Prod.ext (Fin.castSucc_inj.mp (congrArg Prod.fst h))
      (Fin.castSucc_inj.mp (congrArg Prod.snd h)))
    (fun q hq => ?_)
  · simp only [mem_filter, mem_univ, true_and] at hp ⊢
    rcases hp with ⟨hp1, hp2, hlt, hbt⟩
    refine ⟨?_, ?_, Fin.castSucc_lt_castSucc_iff.mpr hlt, hbt⟩
    · simp [I, hp1]
    · simp [I, hp2, (Fin.castSucc_lt_last p.2).ne]
  · simp only [mem_filter, mem_univ, true_and] at hq
    rcases hq with ⟨hq1, hq2, hlt, hbt⟩
    have hq2ne : q.2 ≠ Fin.last ℓ := fun h => hq2 (by simp [I, h])
    have hq1ne : q.1 ≠ Fin.last ℓ := (lt_of_lt_of_le hlt (Fin.le_last _)).ne
    let a : Fin ℓ := q.1.castPred hq1ne
    let b : Fin ℓ := q.2.castPred hq2ne
    have ha : a.castSucc = q.1 := Fin.castSucc_castPred q.1 hq1ne
    have hb : b.castSucc = q.2 := Fin.castSucc_castPred q.2 hq2ne
    refine ⟨(a, b), ?_, Prod.ext ha hb⟩
    simp only [mem_filter, mem_univ, true_and]
    rw [← ha] at hq1 hlt hbt
    rw [← hb] at hq2 hlt hbt
    refine ⟨?_, ?_, Fin.castSucc_lt_castSucc_iff.mp hlt, hbt⟩
    · simpa [I, (Fin.castSucc_lt_last a).ne] using hq1
    · intro hbI; exact hq2 (by simp [I, hbI])

/-- **Module M2 Main Theorem (`gamma_eq`)**:
Expressing `Ltilde` as a block-action sum over bar-free `L`. -/
theorem gamma_eq {ℓ : ℕ} {pos₀ : Vec ℓ} (hinj : Function.Injective pos₀) (A u : Vec ℓ) :
    Ltilde ℓ pos₀ A u =
      ∑ I ∈ (univ : Finset (Finset (Fin ℓ))).filter (fun I => ones ℓ ≤ A + ind I),
        Tvar ^ blockDinv pos₀ A I * L ℓ pos₀ (A + ind I - ones ℓ) u := by
  revert pos₀ hinj u
  refine vec_last_ind
    (fun ℓ A => ∀ {pos₀ : Vec ℓ}, Function.Injective pos₀ → ∀ u : Vec ℓ,
      Ltilde ℓ pos₀ A u =
        ∑ I ∈ (univ : Finset (Finset (Fin ℓ))).filter (fun I => ones ℓ ≤ A + ind I),
          Tvar ^ blockDinv pos₀ A I * L ℓ pos₀ (A + ind I - ones ℓ) u)
    (fun A pos₀ _ u => by
      rw [Ltilde_zero]
      have h1 : ((univ : Finset (Finset (Fin 0))).filter (fun I => ones 0 ≤ A + ind I)) = {∅} := by
        ext I; simp only [mem_filter, mem_univ, true_and, mem_singleton]
        constructor
        · intro _; ext i; exact Fin.elim0 i
        · rintro rfl i; exact Fin.elim0 i
      rw [h1, sum_singleton, blockDinv_empty, pow_zero, one_mul, L_zero])
    (fun ℓ A hA ih pos₀ hinj u => ?_)
    (fun ℓ A hA ih pos₀ hinj u => ?_) ℓ A
  · -- Case `A (Fin.last ℓ) = 0`: every covering block `I` must contain `Fin.last ℓ`
    rw [Ltilde_of_last_zero pos₀ A u hA]
    have hlast_mem : ∀ I : Finset (Fin (ℓ + 1)), ones (ℓ + 1) ≤ A + ind I → Fin.last ℓ ∈ I := by
      intro I hI
      have := hI (Fin.last ℓ)
      simp only [ones_apply, Pi.add_apply, ind_apply, hA, zero_add] at this
      by_contra h; simp [h] at this
    by_cases hu : u (Fin.last ℓ) = 0
    · rw [if_pos hu, ih (pos₀_dropLast_inj hinj) (dropLast u)]
      refine sum_bij (fun I' _ => insert (Fin.last ℓ) (I'.map Fin.castSuccEmb))
        (fun I' hI' => ?_) (fun I₁ _ I₂ _ h => ?_) (fun I hI => ?_) (fun I' hI' => ?_)
      · simp only [mem_filter, mem_univ, true_and] at hI' ⊢
        intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [ones, ind]
        · have := hI' j
          simpa [ones, ind, dropLast, (Fin.castSucc_lt_last j).ne] using this
      · ext j
        have hmem : j.castSucc ∈ insert (Fin.last ℓ) (I₁.map Fin.castSuccEmb) ↔
            j.castSucc ∈ insert (Fin.last ℓ) (I₂.map Fin.castSuccEmb) := by rw [h]
        simpa [(Fin.castSucc_lt_last j).ne] using hmem
      · simp only [mem_filter, mem_univ, true_and] at hI
        have hlI := hlast_mem I hI
        let I' : Finset (Fin ℓ) := univ.filter fun j : Fin ℓ => j.castSucc ∈ I
        refine ⟨I', ?_, ?_⟩
        · simp only [mem_filter, mem_univ, true_and]
          intro j
          have := hI j.castSucc
          simpa [I', ones, ind, dropLast] using this
        · ext i
          refine Fin.lastCases (by simp [hlI]) (fun j => ?_) i
          simp [I', (Fin.castSucc_lt_last j).ne]
      · simp only [mem_filter, mem_univ, true_and] at hI'
        let I := insert (Fin.last ℓ) (I'.map Fin.castSuccEmb)
        have hzero : (A + ind I - ones (ℓ + 1)) (Fin.last ℓ) = 0 := by
          simp [I, hA]
        rw [L_of_last_zero pos₀ _ u hzero, if_pos hu]
        have hdrop : dropLast (A + ind I - ones (ℓ + 1)) = dropLast A + ind I' - ones ℓ := by
          ext j; simp [I, dropLast, (Fin.castSucc_lt_last j).ne]
        rw [hdrop, blockDinv_insert_last]
    · rw [if_neg hu]
      symm
      refine sum_eq_zero fun I hI => ?_
      have hcov := (mem_filter.mp hI).2
      have hlI := hlast_mem I hcov
      have hzero : (A + ind I - ones (ℓ + 1)) (Fin.last ℓ) = 0 := by
        simp [hA, hlI]
      rw [L_of_last_zero pos₀ _ u hzero, if_neg hu, mul_zero]
  · -- Case `0 < A (Fin.last ℓ)`: apply `alpha_comm` to `C = decAt A (Fin.last ℓ)`
    let C := decAt A (Fin.last ℓ)
    have hClt : C (Fin.last ℓ) < A (Fin.last ℓ) := by simp [C, decAt]; omega
    have hCA : C + unitVec (Fin.last ℓ) = A := by
      ext j
      by_cases hj : j = Fin.last ℓ
      · subst hj; simp [C, decAt]; omega
      · simp [C, decAt, hj]
    let f : Vec (ℓ + 1) → Poly := fun X =>
      if ones (ℓ + 1) ≤ X then L (ℓ + 1) pos₀ (X - ones (ℓ + 1)) u else 0
    have hα := alpha_comm hinj C f
    -- Evaluate RHS of `hα` (= G(A) + ∑_{v < last} t^{raiseDinv C v} * Ltilde (incAt C v) u)
    have hR : (∑ i : Fin (ℓ + 1), ∑ I : Finset (Fin (ℓ + 1)),
        Tvar ^ (raiseDinv pos₀ C i + blockDinv pos₀ (C + unitVec i) I) * f (C + unitVec i + ind I)) =
        (∑ I ∈ (univ : Finset (Finset (Fin (ℓ + 1)))).filter (fun I => ones (ℓ + 1) ≤ A + ind I),
          Tvar ^ blockDinv pos₀ A I * L (ℓ + 1) pos₀ (A + ind I - ones (ℓ + 1)) u) +
        ∑ v : Fin ℓ, Tvar ^ raiseDinv pos₀ C v.castSucc *
          Ltilde (ℓ + 1) pos₀ (incAt C v.castSucc) u := by
      rw [Fin.sum_univ_castSucc, add_comm]
      refine congrArg₂ (· + ·) ?_ ?_
      · rw [hCA, raiseDinv_last, sum_filter]
        refine sum_congr rfl fun I _ => ?_
        simp only [zero_add, f, mul_ite, mul_zero]
      · refine sum_congr rfl fun v _ => ?_
        have hne : (Fin.last ℓ : Fin (ℓ + 1)) ≠ v.castSucc := (Fin.castSucc_lt_last v).ne'
        have hltv : incAt C v.castSucc (Fin.last ℓ) < A (Fin.last ℓ) := by
          simp [incAt, C, decAt, hne]; omega
        rw [ih (incAt C v.castSucc) hltv hinj u, mul_sum, sum_filter]
        refine sum_congr rfl fun I _ => ?_
        simp only [incAt, f, pow_add, mul_assoc, mul_ite, mul_zero]
        by_cases hcovI : ones (ℓ + 1) ≤ C + unitVec v.castSucc + ind I <;> simp [hcovI]
    -- Evaluate LHS of `hα` by splitting `I` on `ones ≤ C + ind I`
    have hL : (∑ I : Finset (Fin (ℓ + 1)), ∑ i : Fin (ℓ + 1),
        Tvar ^ (blockDinv pos₀ C I + raiseDinv pos₀ (C + ind I) i) * f (C + ind I + unitVec i)) =
        (∑ v : Fin (ℓ + 1), if 0 < u v then Ltilde (ℓ + 1) pos₀ C (decAt u v) else 0) +
        tNum (zeroCount C) * Ltilde (ℓ + 1) pos₀ C u := by
      rw [← sum_filter_add_sum_filter_not univ (fun I : Finset (Fin (ℓ + 1)) => ones (ℓ + 1) ≤ C + ind I)]
      refine congrArg₂ (· + ·) ?_ ?_
      · -- Part A: `ones ≤ C + ind I`
        have hA_inner : ∀ I ∈ (univ : Finset (Finset (Fin (ℓ + 1)))).filter
            (fun I => ones (ℓ + 1) ≤ C + ind I),
            (∑ i : Fin (ℓ + 1), Tvar ^ (blockDinv pos₀ C I + raiseDinv pos₀ (C + ind I) i) *
              f (C + ind I + unitVec i)) =
            Tvar ^ blockDinv pos₀ C I *
              ∑ v : Fin (ℓ + 1), if 0 < u v then
                L (ℓ + 1) pos₀ (C + ind I - ones (ℓ + 1)) (decAt u v) else 0 := by
          intro I hI
          have hcov : ones (ℓ + 1) ≤ C + ind I := (mem_filter.mp hI).2
          let B := C + ind I - ones (ℓ + 1)
          have hB_add : B + ones (ℓ + 1) = C + ind I := by
            ext j; exact Nat.sub_add_cancel (hcov j)
          rw [Fin.sum_univ_castSucc, raiseDinv_last, add_zero]
          have hcov_last : ones (ℓ + 1) ≤ C + ind I + unitVec (Fin.last ℓ) :=
            le_trans hcov (le_self_add)
          have hsub_last : C + ind I + unitVec (Fin.last ℓ) - ones (ℓ + 1) = incAt B (Fin.last ℓ) := by
            ext j
            have hj : 1 ≤ C j + ind I j := hcov j
            simp only [B, incAt_apply, Pi.add_apply, Pi.sub_apply, ones_apply, unitVec_apply]
            omega
          have hpos_last : 0 < incAt B (Fin.last ℓ) (Fin.last ℓ) := by simp [incAt]
          have hdec_last : decAt (incAt B (Fin.last ℓ)) (Fin.last ℓ) = B := by
            ext j; by_cases hj : j = Fin.last ℓ <;> simp [decAt, incAt, hj]
          have hterm_last : Tvar ^ blockDinv pos₀ C I * f (C + ind I + unitVec (Fin.last ℓ)) =
              Tvar ^ blockDinv pos₀ C I *
                ((∑ v : Fin (ℓ + 1), if 0 < u v then L (ℓ + 1) pos₀ B (decAt u v) else 0) -
                 ∑ v : Fin ℓ, Tvar ^ raiseDinv pos₀ B v.castSucc *
                   L (ℓ + 1) pos₀ (incAt B v.castSucc) u) := by
            simp only [f, if_pos hcov_last, hsub_last]
            rw [L_of_last_pos pos₀ _ u hpos_last, hdec_last]
          have hterm_cast : (∑ v : Fin ℓ,
              Tvar ^ (blockDinv pos₀ C I + raiseDinv pos₀ (C + ind I) v.castSucc) *
                f (C + ind I + unitVec v.castSucc)) =
              Tvar ^ blockDinv pos₀ C I *
                ∑ v : Fin ℓ, Tvar ^ raiseDinv pos₀ B v.castSucc *
                  L (ℓ + 1) pos₀ (incAt B v.castSucc) u := by
            rw [mul_sum]
            refine sum_congr rfl fun v _ => ?_
            have hcov_v : ones (ℓ + 1) ≤ C + ind I + unitVec v.castSucc := le_trans hcov le_self_add
            have hsub_v : C + ind I + unitVec v.castSucc - ones (ℓ + 1) = incAt B v.castSucc := by
              ext j; have hj : 1 ≤ C j + ind I j := hcov j
              simp only [B, incAt_apply, Pi.add_apply, Pi.sub_apply, ones_apply, unitVec_apply]
              omega
            have hrb : raiseDinv pos₀ (C + ind I) v.castSucc = raiseDinv pos₀ B v.castSucc :=
              (raiseDinv_sub_ones pos₀ (C + ind I) hcov v.castSucc).symm
            simp only [f, if_pos hcov_v, hsub_v, hrb, pow_add, mul_assoc]
          rw [hterm_last, hterm_cast]
          ring
        rw [sum_congr rfl hA_inner]
        simp_rw [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun v _ => ?_
        by_cases huv : 0 < u v
        · simp only [if_pos huv]
          exact (ih C hClt hinj (decAt u v)).symm
        · simp only [if_neg huv, mul_zero, sum_const_zero]
      · -- Part B: `¬ ones ≤ C + ind I`, re-index by `(I', i)` with `ones ≤ C + ind I'` and `C i = 0`
        have hB_filt :
            (∑ I ∈ (univ : Finset (Finset (Fin (ℓ + 1)))).filter (fun I => ¬ ones (ℓ + 1) ≤ C + ind I),
              ∑ i : Fin (ℓ + 1),
                Tvar ^ (blockDinv pos₀ C I + raiseDinv pos₀ (C + ind I) i) * f (C + ind I + unitVec i)) =
            (∑ I' ∈ (univ : Finset (Finset (Fin (ℓ + 1)))).filter (fun I' => ones (ℓ + 1) ≤ C + ind I'),
              ∑ i ∈ univ.filter (fun k : Fin (ℓ + 1) => C k = 0),
                Tvar ^ (blockDinv pos₀ C (I'.erase i) + raiseDinv pos₀ (C + ind (I'.erase i)) i) *
                  L (ℓ + 1) pos₀ (C + ind I' - ones (ℓ + 1)) u) := by
          -- Filter LHS inner sum to `ones ≤ C + ind I + unitVec i`
          have hfilt_lhs :
              (∑ I ∈ (univ : Finset (Finset (Fin (ℓ + 1)))).filter (fun I => ¬ ones (ℓ + 1) ≤ C + ind I),
                ∑ i : Fin (ℓ + 1),
                  Tvar ^ (blockDinv pos₀ C I + raiseDinv pos₀ (C + ind I) i) * f (C + ind I + unitVec i)) =
              ∑ I ∈ (univ : Finset (Finset (Fin (ℓ + 1)))).filter (fun I => ¬ ones (ℓ + 1) ≤ C + ind I),
                ∑ i ∈ univ.filter (fun i : Fin (ℓ + 1) => ones (ℓ + 1) ≤ C + ind I + unitVec i),
                  Tvar ^ (blockDinv pos₀ C I + raiseDinv pos₀ (C + ind I) i) *
                    L (ℓ + 1) pos₀ (C + ind I + unitVec i - ones (ℓ + 1)) u := by
            refine sum_congr rfl fun I _ => ?_
            rw [sum_filter]
            refine sum_congr rfl fun i _ => ?_
            simp only [f, mul_ite, mul_zero]
          rw [hfilt_lhs, sum_sigma', sum_sigma']
          refine sum_bij (fun p _ => ⟨insert p.2 p.1, p.2⟩) (fun p hp => ?_)
            (fun p₁ hp₁ p₂ hp₂ h => ?_) (fun q hq => ?_) (fun p hp => ?_)
          · simp only [mem_sigma, mem_filter, mem_univ, true_and] at hp ⊢
            rcases hp with ⟨hnot, hcov⟩
            have hCi0 : C p.2 = 0 ∧ p.2 ∉ p.1 := by
              by_contra h
              apply hnot
              intro j
              by_cases hj : j = p.2
              · subst hj
                by_cases hC0 : C p.2 = 0
                · have hjI : p.2 ∈ p.1 := by tauto
                  simp [ones, ind, hjI]
                · simp only [ones_apply, Pi.add_apply]; omega
              · have := hcov j; simpa [hj] using this
            refine ⟨?_, hCi0.1⟩
            rw [ind_insert hCi0.2, ← add_assoc]
            exact hcov
          · simp only [mem_sigma, mem_filter, mem_univ, true_and] at hp₁ hp₂
            have h2 : p₁.2 = p₂.2 := congrArg Sigma.snd h
            have h1 : insert p₁.2 p₁.1 = insert p₂.2 p₂.1 := congrArg Sigma.fst h
            have hp1not : p₁.2 ∉ p₁.1 := by
              intro hmem; apply hp₁.1; intro j
              by_cases hj : j = p₁.2
              · subst hj; simp [ones, ind, hmem]
              · have := hp₁.2 j; simpa [hj] using this
            have hp2not : p₂.2 ∉ p₂.1 := by
              intro hmem; apply hp₂.1; intro j
              by_cases hj : j = p₂.2
              · subst hj; simp [ones, ind, hmem]
              · have := hp₂.2 j; simpa [hj] using this
            have hI : p₁.1 = p₂.1 := by
              rw [← erase_insert hp1not, ← erase_insert hp2not, h1, h2]
            exact Sigma.ext hI (heq_of_eq h2)
          · simp only [mem_sigma, mem_filter, mem_univ, true_and] at hq
            rcases hq with ⟨hcov, hCq⟩
            have hqmem : q.2 ∈ q.1 := by
              have := hcov q.2
              simp only [ones_apply, Pi.add_apply, ind_apply, hCq, zero_add] at this
              by_contra h; simp [h] at this
            refine ⟨⟨q.1.erase q.2, q.2⟩, ?_, Sigma.ext (insert_erase hqmem) HEq.rfl⟩
            simp only [mem_sigma, mem_filter, mem_univ, true_and]
            refine ⟨?_, ?_⟩
            · intro hle
              have := hle q.2
              simp [ones, ind, hCq] at this
            · rw [add_assoc, ind_erase_add hqmem]; exact hcov
          · simp only [mem_sigma, mem_filter, mem_univ, true_and] at hp
            have hpnot : p.2 ∉ p.1 := by
              intro hmem; apply hp.1; intro j
              by_cases hj : j = p.2
              · subst hj; simp [ones, ind, hmem]
              · have := hp.2 j; simpa [hj] using this
            rw [erase_insert hpnot, ind_insert hpnot, add_assoc]
        rw [hB_filt]
        have hB_simp :
            (∑ I' ∈ (univ : Finset (Finset (Fin (ℓ + 1)))).filter (fun I' => ones (ℓ + 1) ≤ C + ind I'),
              ∑ i ∈ univ.filter (fun k : Fin (ℓ + 1) => C k = 0),
                Tvar ^ (blockDinv pos₀ C (I'.erase i) + raiseDinv pos₀ (C + ind (I'.erase i)) i) *
                  L (ℓ + 1) pos₀ (C + ind I' - ones (ℓ + 1)) u) =
            (∑ i ∈ univ.filter (fun k : Fin (ℓ + 1) => C k = 0),
              Tvar ^ (univ.filter fun k : Fin (ℓ + 1) => C k = 0 ∧ pos₀ k < pos₀ i).card) *
            (∑ I' ∈ (univ : Finset (Finset (Fin (ℓ + 1)))).filter (fun I' => ones (ℓ + 1) ≤ C + ind I'),
              Tvar ^ blockDinv pos₀ C I' * L (ℓ + 1) pos₀ (C + ind I' - ones (ℓ + 1)) u) := by
          rw [mul_sum]
          refine sum_congr rfl fun I' hI' => ?_
          rw [sum_mul]
          refine sum_congr rfl fun i hi => ?_
          rw [gamma_zero_dinv pos₀ C (mem_filter.mp hI').2 (mem_filter.mp hi).2, pow_add]
          ring
        rw [hB_simp, sum_zero_rank_eq_tNum hinj C, ← ih C hClt hinj u]
    rw [Ltilde_of_last_pos pos₀ A u hA]
    change (∑ v : Fin (ℓ + 1), if 0 < u v then Ltilde (ℓ + 1) pos₀ C (decAt u v) else 0) -
      (∑ v : Fin ℓ, Tvar ^ raiseDinv pos₀ C v.castSucc *
        Ltilde (ℓ + 1) pos₀ (incAt C v.castSucc) u) +
      tNum (zeroCount C) * Ltilde (ℓ + 1) pos₀ C u = _
    rw [hL, hR] at hα
    linear_combination hα

/-! ## Module M3: Algebraic Switch (`Ltilde_add_ones`), Claim $\phi$ (`phi_eq`), and Claim $\eta$ (`eta_eq`) -/

/-- Helper: when `C (Fin.last ℓ) = 0` and all smaller coordinates are `≥ 1`,
`raiseDinv pos₀ C v.castSucc` ignores `Fin.last ℓ`. -/
private lemma raiseDinv_dropLast_of_last_zero {ℓ : ℕ} (pos₀ C : Vec (ℓ + 1))
    (hlast : C (Fin.last ℓ) = 0) (v : Fin ℓ) (hv : 1 ≤ C v.castSucc) :
    raiseDinv pos₀ C v.castSucc = raiseDinv (dropLast pos₀) (dropLast C) v := by
  unfold raiseDinv
  symm
  refine card_bij (fun k _ => k.castSucc) (fun k hk => ?_)
    (fun _ _ _ _ h => Fin.castSucc_inj.mp h) (fun k hk => ?_)
  · simp only [mem_filter, mem_univ, true_and] at hk ⊢
    exact ⟨Fin.castSucc_lt_castSucc_iff.mpr hk.1, hk.2⟩
  · simp only [mem_filter, mem_univ, true_and] at hk
    have hkne : k ≠ Fin.last ℓ := by
      rintro rfl
      unfold beats at hk
      rw [hlast] at hk
      omega
    refine ⟨k.castPred hkne, ?_, Fin.castSucc_castPred k hkne⟩
    simp only [mem_filter, mem_univ, true_and]
    have hkeq := Fin.castSucc_castPred k hkne
    rw [← hkeq] at hk
    exact ⟨Fin.castSucc_lt_castSucc_iff.mp hk.1, hk.2⟩

/-- **Module M3a (Algebraic Left Switch)**:
`Ltilde ℓ pos₀ (A + 1) u = ∑_{J ≤ u} L ℓ pos₀ A (u - 1_J)`. -/
theorem Ltilde_add_ones {ℓ : ℕ} (pos₀ A u : Vec ℓ) :
    Ltilde ℓ pos₀ (A + ones ℓ) u =
      ∑ J ∈ (univ : Finset (Finset (Fin ℓ))).filter (fun J => ind J ≤ u),
        L ℓ pos₀ A (u - ind J) := by
  revert pos₀ u
  refine vec_last_ind
    (fun ℓ A => ∀ pos₀ u : Vec ℓ,
      Ltilde ℓ pos₀ (A + ones ℓ) u =
        ∑ J ∈ (univ : Finset (Finset (Fin ℓ))).filter (fun J => ind J ≤ u),
          L ℓ pos₀ A (u - ind J))
    (fun A pos₀ u => by
      rw [Ltilde_zero]
      have h1 : ((univ : Finset (Finset (Fin 0))).filter (fun J => ind J ≤ u)) = {∅} := by
        ext J; simp only [mem_filter, mem_univ, true_and, mem_singleton]
        constructor
        · intro _; ext i; exact Fin.elim0 i
        · rintro rfl i; exact Fin.elim0 i
      rw [h1, sum_singleton, L_zero])
    (fun ℓ A hA ih pos₀ u => ?_)
    (fun ℓ A hA ih pos₀ u => ?_) ℓ A
  · -- Case `A (Fin.last ℓ) = 0`: `(A + 1) last = 1`, all smaller coords of `C` are `≥ 1`
    let A1 := A + ones (ℓ + 1)
    have hA1pos : 0 < A1 (Fin.last ℓ) := by simp [A1, hA]
    let C := decAt A1 (Fin.last ℓ)
    have hClast : C (Fin.last ℓ) = 0 := by simp [C, A1, hA]
    have hCdrop : dropLast C = dropLast A + ones ℓ := by
      ext j; simp [C, A1, dropLast, (Fin.castSucc_lt_last j).ne]
    have hCpos : ∀ v : Fin ℓ, 1 ≤ C v.castSucc := by
      intro v; change 1 ≤ dropLast C v; rw [hCdrop]; simp
    have hzc : zeroCount C = 1 := by
      unfold zeroCount
      have hset : (univ.filter fun k : Fin (ℓ + 1) => C k = 0) = {Fin.last ℓ} := by
        ext k; simp only [mem_filter, mem_univ, true_and, mem_singleton]
        refine Fin.lastCases (by simp [hClast]) (fun j => ?_) k
        have := hCpos j
        simp [(Fin.castSucc_lt_last j).ne]; omega
      rw [hset, card_singleton]
    -- One-step algebraic cancellation of all `v < Fin.last ℓ` terms
    have hcancel :
        (∑ v : Fin ℓ, if 0 < u v.castSucc then Ltilde (ℓ + 1) pos₀ C (decAt u v.castSucc) else 0) -
        (∑ v : Fin ℓ, Tvar ^ raiseDinv pos₀ C v.castSucc *
          Ltilde (ℓ + 1) pos₀ (incAt C v.castSucc) u) = 0 := by
      cases ℓ with
      | zero => simp
      | succ ℓ' =>
        by_cases hu : u (Fin.last (ℓ' + 1)) = 0
        · have hs1 : (∑ v : Fin (ℓ' + 1),
              if 0 < u v.castSucc then Ltilde (ℓ' + 2) pos₀ C (decAt u v.castSucc) else 0) =
              ∑ v : Fin (ℓ' + 1), if 0 < dropLast u v then
                Ltilde (ℓ' + 1) (dropLast pos₀) (dropLast C) (decAt (dropLast u) v) else 0 := by
            refine sum_congr rfl fun v _ => ?_
            rw [dropLast_apply]
            split_ifs with huv
            · rw [Ltilde_of_last_zero pos₀ C _ hClast]
              have hu' : decAt u v.castSucc (Fin.last (ℓ' + 1)) = 0 := by
                simp [decAt, (Fin.castSucc_lt_last v).ne', hu]
              rw [if_pos hu', dropLast_decAt_castSucc]
            · rfl
          have hs2 : (∑ v : Fin (ℓ' + 1),
              Tvar ^ raiseDinv pos₀ C v.castSucc * Ltilde (ℓ' + 2) pos₀ (incAt C v.castSucc) u) =
              ∑ v : Fin (ℓ' + 1),
                Tvar ^ raiseDinv (dropLast pos₀) (dropLast C) v *
                  Ltilde (ℓ' + 1) (dropLast pos₀) (incAt (dropLast C) v) (dropLast u) := by
            refine sum_congr rfl fun v _ => ?_
            have hinc0 : incAt C v.castSucc (Fin.last (ℓ' + 1)) = 0 := by
              simp [incAt, (Fin.castSucc_lt_last v).ne', hClast]
            rw [Ltilde_of_last_zero pos₀ _ u hinc0, if_pos hu, dropLast_incAt_castSucc,
              raiseDinv_dropLast_of_last_zero pos₀ C hClast v (hCpos v)]
          rw [hs1, hs2, Fin.sum_univ_castSucc (f := fun v : Fin (ℓ' + 1) =>
            Tvar ^ raiseDinv (dropLast pos₀) (dropLast C) v *
              Ltilde (ℓ' + 1) (dropLast pos₀) (incAt (dropLast C) v) (dropLast u))]
          rw [raiseDinv_last, pow_zero, one_mul]
          have hpos' : 0 < incAt (dropLast C) (Fin.last ℓ') (Fin.last ℓ') := by simp [incAt]
          have hdec' : decAt (incAt (dropLast C) (Fin.last ℓ')) (Fin.last ℓ') = dropLast C := by
            ext j; by_cases hj : j = Fin.last ℓ' <;> simp [decAt, incAt, hj]
          have hzc' : zeroCount (dropLast C) = 0 := by
            unfold zeroCount
            rw [card_eq_zero, filter_eq_empty_iff]
            intro k _; have := hCpos k; change C k.castSucc ≠ 0; omega
          rw [Ltilde_of_last_pos (dropLast pos₀) _ (dropLast u) hpos', hdec', hzc', tNum_zero,
            zero_mul, add_zero]
          ring
        · have hs1 : (∑ v : Fin (ℓ' + 1),
              if 0 < u v.castSucc then Ltilde (ℓ' + 2) pos₀ C (decAt u v.castSucc) else 0) = 0 := by
            refine sum_eq_zero fun v _ => ?_
            split_ifs with huv
            · rw [Ltilde_of_last_zero pos₀ C _ hClast]
              have hu' : decAt u v.castSucc (Fin.last (ℓ' + 1)) ≠ 0 := by
                simp [decAt, (Fin.castSucc_lt_last v).ne', hu]
              rw [if_neg hu']
            · rfl
          have hs2 : (∑ v : Fin (ℓ' + 1),
              Tvar ^ raiseDinv pos₀ C v.castSucc * Ltilde (ℓ' + 2) pos₀ (incAt C v.castSucc) u) = 0 := by
            refine sum_eq_zero fun v _ => ?_
            have hinc0 : incAt C v.castSucc (Fin.last (ℓ' + 1)) = 0 := by
              simp [incAt, (Fin.castSucc_lt_last v).ne', hClast]
            rw [Ltilde_of_last_zero pos₀ _ u hinc0, if_neg hu, mul_zero]
          rw [hs1, hs2, sub_self]
    have hLtilde_step : Ltilde (ℓ + 1) pos₀ A1 u =
        (if 0 < u (Fin.last ℓ) then Ltilde (ℓ + 1) pos₀ C (decAt u (Fin.last ℓ)) else 0) +
        Ltilde (ℓ + 1) pos₀ C u := by
      rw [Ltilde_of_last_pos pos₀ A1 u hA1pos]
      change (∑ v : Fin (ℓ + 1), if 0 < u v then Ltilde (ℓ + 1) pos₀ C (decAt u v) else 0) -
        (∑ v : Fin ℓ, Tvar ^ raiseDinv pos₀ C v.castSucc *
          Ltilde (ℓ + 1) pos₀ (incAt C v.castSucc) u) +
        tNum (zeroCount C) * Ltilde (ℓ + 1) pos₀ C u = _
      rw [Fin.sum_univ_castSucc, hzc, tNum_one, one_mul]
      linear_combination hcancel
    -- Split RHS sum over `J` by `Fin.last ℓ ∈ J` vs `Fin.last ℓ ∉ J`
    have hRHS_split :
        (∑ J ∈ (univ : Finset (Finset (Fin (ℓ + 1)))).filter (fun J => ind J ≤ u),
          L (ℓ + 1) pos₀ A (u - ind J)) =
        (∑ J ∈ (univ : Finset (Finset (Fin (ℓ + 1)))).filter (fun J => ind J ≤ u ∧ Fin.last ℓ ∈ J),
          L (ℓ + 1) pos₀ A (u - ind J)) +
        (∑ J ∈ (univ : Finset (Finset (Fin (ℓ + 1)))).filter (fun J => ind J ≤ u ∧ Fin.last ℓ ∉ J),
          L (ℓ + 1) pos₀ A (u - ind J)) := by
      rw [← sum_filter_add_sum_filter_not _ (fun J => Fin.last ℓ ∈ J)]
      congr 1 <;> congr 1 <;> ext J <;> simp [and_assoc]
    rw [show A + ones (ℓ + 1) = A1 from rfl, hLtilde_step, hRHS_split]
    refine congrArg₂ (· + ·) ?_ ?_
    · -- Term with `Fin.last ℓ ∈ J`
      by_cases hu1 : u (Fin.last ℓ) = 1
      · have hposu : 0 < u (Fin.last ℓ) := by omega
        rw [if_pos hposu, Ltilde_of_last_zero pos₀ C _ hClast]
        have hdec0 : decAt u (Fin.last ℓ) (Fin.last ℓ) = 0 := by simp [decAt, hu1]
        rw [if_pos hdec0, hCdrop, dropLast_decAt_last, ih (dropLast pos₀) (dropLast u)]
        refine sum_bij (fun J' _ => insert (Fin.last ℓ) (J'.map Fin.castSuccEmb))
          (fun J' hJ' => ?_) (fun J₁ _ J₂ _ h => ?_) (fun J hJ => ?_) (fun J' hJ' => ?_)
        · simp only [mem_filter, mem_univ, true_and] at hJ' ⊢
          refine ⟨fun i => Fin.lastCases (by simp [hu1]) (fun j => ?_) i, by simp⟩
          simpa [dropLast, (Fin.castSucc_lt_last j).ne] using hJ' j
        · ext j
          have hmem : j.castSucc ∈ insert (Fin.last ℓ) (J₁.map Fin.castSuccEmb) ↔
              j.castSucc ∈ insert (Fin.last ℓ) (J₂.map Fin.castSuccEmb) := by rw [h]
          simpa [(Fin.castSucc_lt_last j).ne] using hmem
        · simp only [mem_filter, mem_univ, true_and] at hJ
          let J' : Finset (Fin ℓ) := univ.filter fun j : Fin ℓ => j.castSucc ∈ J
          refine ⟨J', ?_, ?_⟩
          · simp only [mem_filter, mem_univ, true_and]
            intro j; simpa [J', dropLast] using hJ.1 j.castSucc
          · ext i
            refine Fin.lastCases (by simp [hJ.2]) (fun j => ?_) i
            simp [J', (Fin.castSucc_lt_last j).ne]
        · let J := insert (Fin.last ℓ) (J'.map Fin.castSuccEmb)
          rw [L_of_last_zero pos₀ A (u - ind J) hA]
          have hsub0 : (u - ind J) (Fin.last ℓ) = 0 := by simp [J, hu1]
          rw [if_pos hsub0]
          congr 1; ext j; simp [J, dropLast, (Fin.castSucc_lt_last j).ne]
      · have hL0 : (if 0 < u (Fin.last ℓ) then Ltilde (ℓ + 1) pos₀ C (decAt u (Fin.last ℓ)) else 0) = 0 := by
          split_ifs with hposu
          · rw [Ltilde_of_last_zero pos₀ C _ hClast]
            have hne0 : decAt u (Fin.last ℓ) (Fin.last ℓ) ≠ 0 := by simp [decAt]; omega
            rw [if_neg hne0]
          · rfl
        rw [hL0]; symm
        refine sum_eq_zero fun J hJ => ?_
        rcases (mem_filter.mp hJ).2 with ⟨hJu, hmem⟩
        rw [L_of_last_zero pos₀ A (u - ind J) hA]
        have h1 : 1 ≤ u (Fin.last ℓ) := by simpa [hmem] using hJu (Fin.last ℓ)
        have hne0 : (u - ind J) (Fin.last ℓ) ≠ 0 := by simp [hmem]; omega
        rw [if_neg hne0]
    · -- Term with `Fin.last ℓ ∉ J`
      by_cases hu0 : u (Fin.last ℓ) = 0
      · rw [Ltilde_of_last_zero pos₀ C u hClast, if_pos hu0, hCdrop, ih (dropLast pos₀) (dropLast u)]
        refine sum_bij (fun J' _ => J'.map Fin.castSuccEmb)
          (fun J' hJ' => ?_) (fun J₁ _ J₂ _ h => ?_) (fun J hJ => ?_) (fun J' hJ' => ?_)
        · simp only [mem_filter, mem_univ, true_and] at hJ' ⊢
          refine ⟨fun i => Fin.lastCases (by simp) (fun j => ?_) i, by simp⟩
          simpa [dropLast] using hJ' j
        · ext j
          have hmem : j.castSucc ∈ J₁.map Fin.castSuccEmb ↔ j.castSucc ∈ J₂.map Fin.castSuccEmb := by rw [h]
          simpa using hmem
        · simp only [mem_filter, mem_univ, true_and] at hJ
          let J' : Finset (Fin ℓ) := univ.filter fun j : Fin ℓ => j.castSucc ∈ J
          refine ⟨J', ?_, ?_⟩
          · simp only [mem_filter, mem_univ, true_and]
            intro j; simpa [J', dropLast] using hJ.1 j.castSucc
          · ext i
            refine Fin.lastCases (by simp [hJ.2]) (fun j => ?_) i
            simp [J']
        · let J := J'.map Fin.castSuccEmb
          rw [L_of_last_zero pos₀ A (u - ind J) hA]
          have hsub0 : (u - ind J) (Fin.last ℓ) = 0 := by simp [J, hu0]
          rw [if_pos hsub0]
          congr 1; ext j; simp [J, dropLast]
      · rw [Ltilde_of_last_zero pos₀ C u hClast, if_neg hu0]; symm
        refine sum_eq_zero fun J hJ => ?_
        rcases (mem_filter.mp hJ).2 with ⟨_, hnot⟩
        rw [L_of_last_zero pos₀ A (u - ind J) hA]
        have hne0 : (u - ind J) (Fin.last ℓ) ≠ 0 := by simp [hnot, hu0]
        rw [if_neg hne0]
  · -- Case `0 < A (Fin.last ℓ)`: `C = decAt A last + ones` has `zeroCount C = 0`
    let C := decAt A (Fin.last ℓ)
    have hClt : C (Fin.last ℓ) < A (Fin.last ℓ) := by simp [C, decAt]; omega
    have hA1pos : 0 < (A + ones (ℓ + 1)) (Fin.last ℓ) := by simp
    have hdec1 : decAt (A + ones (ℓ + 1)) (Fin.last ℓ) = C + ones (ℓ + 1) := by
      ext j; by_cases hj : j = Fin.last ℓ <;> simp [C, decAt, hj]; omega
    have hzc : zeroCount (C + ones (ℓ + 1)) = 0 := by
      unfold zeroCount
      rw [card_eq_zero, filter_eq_empty_iff]
      intro k _; simp
    rw [Ltilde_of_last_pos pos₀ (A + ones (ℓ + 1)) u hA1pos, hdec1, hzc, tNum_zero, zero_mul, add_zero]
    -- Rewrite each term on LHS via IH
    have hs1 : (∑ v : Fin (ℓ + 1), if 0 < u v then
        Ltilde (ℓ + 1) pos₀ (C + ones (ℓ + 1)) (decAt u v) else 0) =
        ∑ J ∈ (univ : Finset (Finset (Fin (ℓ + 1)))).filter (fun J => ind J ≤ u),
          ∑ v : Fin (ℓ + 1), if 0 < (u - ind J) v then
            L (ℓ + 1) pos₀ C (decAt (u - ind J) v) else 0 := by
      have h1 : ∀ v : Fin (ℓ + 1),
          (if 0 < u v then Ltilde (ℓ + 1) pos₀ (C + ones (ℓ + 1)) (decAt u v) else 0) =
          ∑ J : Finset (Fin (ℓ + 1)),
            if ind J ≤ u ∧ 0 < (u - ind J) v then L (ℓ + 1) pos₀ C (decAt (u - ind J) v) else 0 := by
        intro v
        split_ifs with huv
        · rw [ih C hClt pos₀ (decAt u v), sum_filter]
          refine sum_congr rfl fun J _ => ?_
          have hiff : ind J ≤ decAt u v ↔ ind J ≤ u ∧ 0 < (u - ind J) v := by
            constructor
            · intro hle
              refine ⟨fun j => ?_, ?_⟩
              · have hlj : ind J j ≤ decAt u v j := hle j
                by_cases hj : j = v <;> simp [decAt, hj] at hlj ⊢ <;> omega
              · have hlv : ind J v ≤ decAt u v v := hle v
                simp [decAt] at hlv ⊢; omega
            · rintro ⟨hle, hpos⟩ j
              have hlj : ind J j ≤ u j := hle j
              by_cases hj : j = v
              · subst hj; simp [decAt] at hpos ⊢; omega
              · simpa [decAt, hj] using hlj
          by_cases hc : ind J ≤ decAt u v
          · rw [if_pos hc, if_pos (hiff.mp hc)]
            congr 1; ext j
            by_cases hj : j = v <;> simp [decAt, hj] <;> omega
          · rw [if_neg hc, if_neg (mt hiff.mpr hc)]
        · symm; refine sum_eq_zero fun J _ => ?_
          rw [if_neg]; rintro ⟨_, hpos⟩; simp at hpos; omega
      simp_rw [h1]
      rw [sum_comm, sum_filter]
      refine sum_congr rfl fun J _ => ?_
      by_cases hJu : ind J ≤ u
      · simp [hJu]
      · simp [hJu]
    have hs2 : (∑ v : Fin ℓ, Tvar ^ raiseDinv pos₀ (C + ones (ℓ + 1)) v.castSucc *
        Ltilde (ℓ + 1) pos₀ (incAt (C + ones (ℓ + 1)) v.castSucc) u) =
        ∑ J ∈ (univ : Finset (Finset (Fin (ℓ + 1)))).filter (fun J => ind J ≤ u),
          ∑ v : Fin ℓ, Tvar ^ raiseDinv pos₀ C v.castSucc *
            L (ℓ + 1) pos₀ (incAt C v.castSucc) (u - ind J) := by
      have h2 : ∀ v : Fin ℓ,
          Tvar ^ raiseDinv pos₀ (C + ones (ℓ + 1)) v.castSucc *
            Ltilde (ℓ + 1) pos₀ (incAt (C + ones (ℓ + 1)) v.castSucc) u =
          ∑ J ∈ (univ : Finset (Finset (Fin (ℓ + 1)))).filter (fun J => ind J ≤ u),
            Tvar ^ raiseDinv pos₀ C v.castSucc * L (ℓ + 1) pos₀ (incAt C v.castSucc) (u - ind J) := by
        intro v
        have hne : (Fin.last ℓ : Fin (ℓ + 1)) ≠ v.castSucc := (Fin.castSucc_lt_last v).ne'
        have hltv : incAt C v.castSucc (Fin.last ℓ) < A (Fin.last ℓ) := by
          simp [incAt, C, decAt, hne]; omega
        have hinc : incAt (C + ones (ℓ + 1)) v.castSucc = incAt C v.castSucc + ones (ℓ + 1) := by
          ext j; simp [incAt]; omega
        rw [raiseDinv_add_ones, hinc, ih (incAt C v.castSucc) hltv pos₀ u, mul_sum]
      simp_rw [h2]
      rw [sum_comm]
    rw [hs1, hs2, ← sum_sub_distrib]
    refine sum_congr rfl fun J _ => ?_
    rw [L_of_last_pos pos₀ A (u - ind J) hA]

/-- **Module M3b (`phi_eq`)**:
Intertwining of the `k`-block operator with `k`-subset shifts on `L` (exact interface for `SymLine.lean`). -/
theorem phi_eq {ℓ : ℕ} {pos₀ : Vec ℓ} (hinj : Function.Injective pos₀)
    (A u : Vec ℓ) (k : ℕ) :
    (∑ I ∈ (univ : Finset (Fin ℓ)).powersetCard k,
        Tvar ^ blockDinv pos₀ A I * L ℓ pos₀ (A + ind I) u) =
      ∑ J ∈ (univ : Finset (Fin ℓ)).powersetCard k,
        if ind J ≤ u then L ℓ pos₀ A (u - ind J) else 0 := by
  by_cases hsum : vecSum u = vecSum A + k
  · have hgam := gamma_eq hinj (A + ones ℓ) u
    have hsw := Ltilde_add_ones pos₀ A u
    have heq := hgam.symm.trans hsw
    have hL' : (∑ I ∈ (univ : Finset (Finset (Fin ℓ))).filter (fun I => ones ℓ ≤ A + ones ℓ + ind I),
        Tvar ^ blockDinv pos₀ (A + ones ℓ) I * L ℓ pos₀ (A + ones ℓ + ind I - ones ℓ) u) =
        ∑ I ∈ (univ : Finset (Fin ℓ)).powersetCard k,
          Tvar ^ blockDinv pos₀ A I * L ℓ pos₀ (A + ind I) u := by
      have hall : (univ : Finset (Finset (Fin ℓ))).filter (fun I => ones ℓ ≤ A + ones ℓ + ind I) = univ := by
        ext I; simp only [mem_filter, mem_univ, true_and, iff_true]; intro j; simp; omega
      rw [hall]
      have hsimp : ∀ I : Finset (Fin ℓ),
          Tvar ^ blockDinv pos₀ (A + ones ℓ) I * L ℓ pos₀ (A + ones ℓ + ind I - ones ℓ) u =
            Tvar ^ blockDinv pos₀ A I * L ℓ pos₀ (A + ind I) u := by
        intro I
        have hsub : A + ones ℓ + ind I - ones ℓ = A + ind I := by ext j; simp
        rw [blockDinv_add_ones, hsub]
      simp_rw [hsimp]
      symm
      refine sum_subset (subset_univ _) fun I _ hI => ?_
      rw [mem_powersetCard] at hI
      have hne : I.card ≠ k := fun hc => hI ⟨subset_univ I, hc⟩
      rw [L_eq_zero_of_sum_ne pos₀ (A + ind I) u (by rw [vecSum_add, vecSum_ind]; omega), mul_zero]
    have hR' : (∑ J ∈ (univ : Finset (Finset (Fin ℓ))).filter (fun J => ind J ≤ u),
        L ℓ pos₀ A (u - ind J)) =
        ∑ J ∈ (univ : Finset (Fin ℓ)).powersetCard k,
          if ind J ≤ u then L ℓ pos₀ A (u - ind J) else 0 := by
      rw [sum_filter]
      symm
      refine sum_subset (subset_univ _) fun J _ hJ => ?_
      rw [mem_powersetCard] at hJ
      have hne : J.card ≠ k := fun hc => hJ ⟨subset_univ J, hc⟩
      split_ifs with hJu
      · have hsub := vecSum_sub hJu
        rw [vecSum_ind] at hsub
        exact L_eq_zero_of_sum_ne pos₀ A (u - ind J) (by omega)
      · rfl
    rw [← hL', ← hR']
    exact heq
  · -- When `vecSum u ≠ vecSum A + k`, both sides vanish term-by-term
    have hL0 : (∑ I ∈ (univ : Finset (Fin ℓ)).powersetCard k,
        Tvar ^ blockDinv pos₀ A I * L ℓ pos₀ (A + ind I) u) = 0 := by
      refine sum_eq_zero fun I hI => ?_
      have hc := (mem_powersetCard.mp hI).2
      rw [L_eq_zero_of_sum_ne pos₀ (A + ind I) u (by rw [vecSum_add, vecSum_ind, hc]; exact hsum), mul_zero]
    have hR0 : (∑ J ∈ (univ : Finset (Fin ℓ)).powersetCard k,
        if ind J ≤ u then L ℓ pos₀ A (u - ind J) else 0) = 0 := by
      refine sum_eq_zero fun J hJ => ?_
      have hc := (mem_powersetCard.mp hJ).2
      split_ifs with hJu
      · have hsub := vecSum_sub hJu
        rw [vecSum_ind, hc] at hsub
        exact L_eq_zero_of_sum_ne pos₀ A (u - ind J) (by omega)
      · rfl
    rw [hL0, hR0]

/-- **Module M3c (`eta_eq`)**:
Dual block expansion of `Rtilde` via `Fin.rev` and complement. -/
theorem eta_eq {ℓ : ℕ} {pos₀ : Vec ℓ} (hinj : Function.Injective pos₀) (B v : Vec ℓ) :
    Rtilde ℓ pos₀ B v =
      ∑ I ∈ (univ : Finset (Finset (Fin ℓ))).filter (fun I => ind I ≤ B),
        Tvar ^ blockDinv pos₀ (B - ind I) I * R ℓ pos₀ (B - ind I) v := by
  unfold Rtilde
  rw [gamma_eq (pos₀_revVec_inj hinj) (revVec B) (revVec v)]
  symm
  refine sum_bij (fun I _ => (univ \ I).map Fin.revPerm.toEmbedding)
    (fun I hI => ?_) (fun I₁ _ I₂ _ h => ?_) (fun I' hI' => ?_) (fun I hI => ?_)
  · simp only [mem_filter, mem_univ, true_and] at hI ⊢
    intro i
    have hBi := hI i.rev
    by_cases hmem : i.rev ∈ I
    · simp only [ones_apply, Pi.add_apply, revVec_apply, ind_apply, hmem, ↓reduceIte] at hBi ⊢
      omega
    · have hmap : i ∈ (univ \ I).map Fin.revPerm.toEmbedding := by
        rw [mem_map]; exact ⟨i.rev, mem_sdiff.mpr ⟨mem_univ _, hmem⟩, by simp [Fin.rev_rev]⟩
      simp [ones, ind, hmap, hmem]
  · ext i
    have hmem : i.rev ∈ (univ \ I₁).map Fin.revPerm.toEmbedding ↔
        i.rev ∈ (univ \ I₂).map Fin.revPerm.toEmbedding := by rw [h]
    simp only [mem_map, mem_sdiff, mem_univ, true_and, Equiv.coe_toEmbedding, Fin.revPerm_apply] at hmem
    have h1 : (∃ a, a ∉ I₁ ∧ a.rev = i.rev) ↔ i ∉ I₁ :=
      ⟨fun ⟨a, ha, heq⟩ => Fin.rev_injective heq ▸ ha, fun hi => ⟨i, hi, rfl⟩⟩
    have h2 : (∃ a, a ∉ I₂ ∧ a.rev = i.rev) ↔ i ∉ I₂ :=
      ⟨fun ⟨a, ha, heq⟩ => Fin.rev_injective heq ▸ ha, fun hi => ⟨i, hi, rfl⟩⟩
    rw [h1, h2] at hmem
    tauto
  · simp only [mem_filter, mem_univ, true_and] at hI'
    let I : Finset (Fin ℓ) := univ \ (I'.map Fin.revPerm.toEmbedding)
    refine ⟨I, ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and]
      intro i
      by_cases hiI : i ∈ I
      · have hnot : i.rev ∉ I' := by
          intro hmem
          have : i ∈ I'.map Fin.revPerm.toEmbedding := by
            rw [mem_map]; exact ⟨i.rev, hmem, by simp [Fin.rev_rev]⟩
          exact (mem_sdiff.mp hiI).2 this
        have hBi := hI' i.rev
        simp only [ones_apply, Pi.add_apply, revVec_apply, Fin.rev_rev, ind_apply, hnot, ↓reduceIte,
          add_zero] at hBi
        simpa [hiI] using hBi
      · simp [hiI]
    · ext j
      simp only [I, mem_map, mem_sdiff, mem_univ, true_and, Equiv.coe_toEmbedding, Fin.revPerm_apply]
      constructor
      · rintro ⟨a, ha, rfl⟩
        by_contra hnot
        exact ha fun ⟨b, hb, hbeq⟩ => hnot (by rw [← hbeq, Fin.rev_rev]; exact hb)
      · intro hj
        refine ⟨j.rev, ?_, Fin.rev_rev j⟩
        intro hnot
        exact hnot ⟨j, hj, rfl⟩
  · simp only [mem_filter, mem_univ, true_and] at hI
    rw [blockDinv_rev_compl pos₀ B I hI]
    unfold R
    congr 2
    ext j
    have hBj := hI j.rev
    by_cases hj : j.rev ∈ I
    · have hnot : j ∉ (univ \ I).map Fin.revPerm.toEmbedding := by
        rw [mem_map]; rintro ⟨a, ha, haeq⟩
        simp only [Equiv.coe_toEmbedding, Fin.revPerm_apply] at haeq
        have : a = j.rev := by rw [← Fin.rev_rev a, haeq]
        exact (mem_sdiff.mp ha).2 (this ▸ hj)
      simp only [revVec_apply, Pi.sub_apply, Pi.add_apply, ind_apply, ones_apply, hj, hnot,
        ↓reduceIte, add_zero] at hBj ⊢
    · have hmem : j ∈ (univ \ I).map Fin.revPerm.toEmbedding := by
        rw [mem_map]; exact ⟨j.rev, mem_sdiff.mpr ⟨mem_univ _, hj⟩, by simp [Fin.rev_rev]⟩
      simp only [revVec_apply, Pi.sub_apply, Pi.add_apply, ind_apply, ones_apply, hj, hmem,
        ↓reduceIte, Nat.sub_zero, Nat.add_sub_cancel]

/-! ## Module M4: Arrays `K`, `T` (`wK`, `wT`), `Rhat` Cancellation, and Claim $\zeta$ (`zeta_eq`) -/

noncomputable def wK (s : ℕ) : Poly := if s = 0 then 1 else 1 - Tvar

noncomputable def wT (s : ℕ) : Poly := if s = 0 then 1 else Tvar ^ s - Tvar ^ (s - 1)

def isKMat {ℓ : ℕ} (u v : Vec ℓ) (b : Fin ℓ → Fin ℓ → ℕ) : Prop :=
  (∀ i j, j < i → b i j = 0) ∧
  (∀ i, ∑ j : Fin ℓ, b i j = u i) ∧
  (∀ j, ∑ i : Fin ℓ, b i j = v j)

def isTMat {ℓ : ℕ} (u v : Vec ℓ) (a : Fin ℓ → Fin ℓ → ℕ) : Prop :=
  (∀ i j, j ≤ i → a i j = 0) ∧
  (∀ i, v i + ∑ j : Fin ℓ, a i j = u i + ∑ k : Fin ℓ, a k i)

instance instDecidableIsKMat {ℓ : ℕ} (u v : Vec ℓ) (b : Fin ℓ → Fin ℓ → ℕ) :
    Decidable (isKMat u v b) := by unfold isKMat; infer_instance

instance instDecidableIsTMat {ℓ : ℕ} (u v : Vec ℓ) (a : Fin ℓ → Fin ℓ → ℕ) :
    Decidable (isTMat u v a) := by unfold isTMat; infer_instance

noncomputable def K (ℓ : ℕ) (u v : Vec ℓ) : Poly :=
  ∑ b ∈ (boundedMats ℓ (vecSum u)).filter (isKMat u v),
    ∏ i : Fin ℓ, ∏ j : Fin ℓ, if i < j then wK (b i j) else 1

noncomputable def T (ℓ : ℕ) (u v : Vec ℓ) : Poly :=
  ∑ a ∈ (boundedMats ℓ (vecSum u)).filter (isTMat u v),
    ∏ i : Fin ℓ, ∏ j : Fin ℓ, if i < j then wT (a i j) else 1

lemma isKMat_bound {ℓ : ℕ} {u v : Vec ℓ} {b : Fin ℓ → Fin ℓ → ℕ} (hb : isKMat u v b) :
    ∀ i j, b i j ≤ vecSum u := by
  intro i j
  have h1 : b i j ≤ ∑ j' : Fin ℓ, b i j' := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ j)
  have h2 : u i ≤ vecSum u := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
  rw [hb.2.1 i] at h1
  exact h1.trans h2

lemma isKMat_sum_eq {ℓ : ℕ} {u v : Vec ℓ} {b : Fin ℓ → Fin ℓ → ℕ} (hb : isKMat u v b) :
    vecSum u = vecSum v := by
  unfold vecSum
  calc
    (∑ i : Fin ℓ, u i) = ∑ i : Fin ℓ, ∑ j : Fin ℓ, b i j := sum_congr rfl fun i _ => (hb.2.1 i).symm
    _ = ∑ j : Fin ℓ, ∑ i : Fin ℓ, b i j := sum_comm
    _ = ∑ j : Fin ℓ, v j := sum_congr rfl fun j _ => hb.2.2 j

lemma isTMat_sum_eq {ℓ : ℕ} {u v : Vec ℓ} {a : Fin ℓ → Fin ℓ → ℕ} (ha : isTMat u v a) :
    vecSum v = vecSum u := by
  have hsum : ∑ i : Fin ℓ, (v i + ∑ j : Fin ℓ, a i j) =
      ∑ i : Fin ℓ, (u i + ∑ k : Fin ℓ, a k i) :=
    sum_congr rfl fun i _ => ha.2 i
  rw [sum_add_distrib, sum_add_distrib] at hsum
  have hcomm : (∑ i : Fin ℓ, ∑ j : Fin ℓ, a i j) = ∑ i : Fin ℓ, ∑ k : Fin ℓ, a k i := sum_comm
  unfold vecSum
  omega

lemma isTMat_bound {ℓ : ℕ} {u v : Vec ℓ} {a : Fin ℓ → Fin ℓ → ℕ} (ha : isTMat u v a) :
    ∀ i j, a i j ≤ vecSum u := by
  intro i j
  by_cases hij : i < j
  · have hcut : ∑ r ∈ Iic i, (v r + ∑ c : Fin ℓ, a r c) =
        ∑ r ∈ Iic i, (u r + ∑ k : Fin ℓ, a k r) :=
      sum_congr rfl fun r _ => ha.2 r
    rw [sum_add_distrib, sum_add_distrib] at hcut
    have hsplit : ∀ r : Fin ℓ, (∑ c : Fin ℓ, a r c) =
        (∑ c ∈ Iic i, a r c) + ∑ c ∈ Ioi i, a r c := by
      intro r
      rw [← sum_union (disjoint_left.mpr fun x hx1 hx2 => not_lt.mpr (mem_Iic.mp hx1) (mem_Ioi.mp hx2))]
      congr 1; ext x; simp only [mem_univ, mem_union, mem_Iic, mem_Ioi, true_iff]; exact le_or_gt x i
    have hright : ∀ r ∈ Iic i, (∑ k : Fin ℓ, a k r) = ∑ k ∈ Iic i, a k r := by
      intro r hr
      symm; refine sum_subset (subset_univ _) fun k _ hk => ?_
      have hgt : i < k := not_le.mp (fun h => hk (mem_Iic.mpr h))
      exact ha.1 k r (le_trans (mem_Iic.mp hr) hgt.le)
    simp_rw [hsplit] at hcut
    rw [sum_add_distrib] at hcut
    rw [sum_congr rfl hright] at hcut
    have hcomm : (∑ r ∈ Iic i, ∑ c ∈ Iic i, a r c) = ∑ r ∈ Iic i, ∑ k ∈ Iic i, a k r := sum_comm
    have hP : ∑ r ∈ Iic i, ∑ c ∈ Ioi i, a r c ≤ ∑ r ∈ Iic i, u r := by omega
    have h1 : a i j ≤ ∑ c ∈ Ioi i, a i c := single_le_sum (fun _ _ => Nat.zero_le _) (mem_Ioi.mpr hij)
    have h2 : (∑ c ∈ Ioi i, a i c) ≤ ∑ r ∈ Iic i, ∑ c ∈ Ioi i, a r c :=
      single_le_sum (f := fun r => ∑ c ∈ Ioi i, a r c) (fun _ _ => Nat.zero_le _) (mem_Iic.mpr le_rfl)
    have h3 : (∑ r ∈ Iic i, u r) ≤ vecSum u := sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    exact le_trans h1 (le_trans h2 (le_trans hP h3))
  · rw [ha.1 i j (not_lt.mp hij)]; exact Nat.zero_le _

/-- Product expansion of `∏ i, wK (c i)` as `∑_{J ≤ c} (-T)^|J|`. -/
private lemma prod_wK_eq_sum {ℓ : ℕ} (c : Vec ℓ) :
    (∏ i : Fin ℓ, wK (c i)) =
      ∑ J ∈ (univ : Finset (Finset (Fin ℓ))).filter (fun J => ind J ≤ c), (-Tvar) ^ J.card := by
  have hterm : ∀ i : Fin ℓ, wK (c i) = 1 + if 1 ≤ c i then -Tvar else 0 := by
    intro i; unfold wK; split_ifs <;> first | omega | ring
  simp_rw [hterm]
  rw [prod_one_add, powerset_univ, sum_filter]
  refine sum_congr rfl fun J _ => ?_
  by_cases hJc : ind J ≤ c
  · rw [if_pos hJc]
    have h1 : ∀ i ∈ J, (if 1 ≤ c i then (-Tvar : Poly) else 0) = -Tvar := by
      intro i hi; rw [if_pos (by simpa [hi] using hJc i)]
    rw [prod_congr rfl h1, prod_const]
  · rw [if_neg hJc]
    have hex : ∃ i ∈ J, ¬ (1 ≤ c i) := by
      by_contra hall; push_neg at hall
      apply hJc; intro i; by_cases hi : i ∈ J
      · simpa [hi] using hall i hi
      · simp [hi]
    rcases hex with ⟨i, hiJ, hnot⟩
    exact prod_eq_zero hiJ (if_neg hnot)

/-- Column recursion for `K`: peeling off the last column `Fin.last ℓ`. -/
lemma K_succ {ℓ : ℕ} (u v : Vec (ℓ + 1)) (huv : vecSum u = vecSum v) :
    K (ℓ + 1) u v =
      ∑ x ∈ (subVecs u).filter (fun x => x (Fin.last ℓ) = u (Fin.last ℓ)),
        ∑ J ∈ (univ : Finset (Finset (Fin ℓ))).filter
            (fun J => dropLast x + ind J ≤ dropLast u ∧ vecSum x + J.card = v (Fin.last ℓ)),
          (-Tvar) ^ J.card * K ℓ (dropLast u - dropLast x - ind J) (dropLast v) := by
  -- Step 1: Decompose `K (ℓ+1) u v` by choosing off-diagonal last column `c ≤ dropLast u`
  -- with `vecSum c + u last = v last` and top-left `ℓ × ℓ` matrix `b'`.
  have hstep1 : K (ℓ + 1) u v =
      ∑ c ∈ (subVecs (dropLast u)).filter (fun c => vecSum c + u (Fin.last ℓ) = v (Fin.last ℓ)),
        (∏ i : Fin ℓ, wK (c i)) * K ℓ (dropLast u - c) (dropLast v) := by
    unfold K
    simp_rw [mul_sum]
    rw [sum_sigma']
    refine sum_bij
      (fun b hb => ⟨fun i => b i.castSucc (Fin.last ℓ), fun i j => b i.castSucc j.castSucc⟩)
      (fun b hb => ?_) (fun b₁ hb₁ b₂ hb₂ h => ?_) (fun q hq => ?_) (fun b hb => ?_)
    · simp only [mem_filter, mem_boundedMats, mem_sigma, mem_subVecs] at hb ⊢
      rcases hb with ⟨_, hlow, hrow, hcol⟩
      have hlast_diag : b (Fin.last ℓ) (Fin.last ℓ) = u (Fin.last ℓ) := by
        have hr := hrow (Fin.last ℓ)
        rw [Fin.sum_univ_castSucc] at hr
        have hz : ∑ j : Fin ℓ, b (Fin.last ℓ) j.castSucc = 0 :=
          sum_eq_zero fun j _ => hlow (Fin.last ℓ) j.castSucc (Fin.castSucc_lt_last j)
        omega
      have hc_le : (fun i : Fin ℓ => b i.castSucc (Fin.last ℓ)) ≤ dropLast u := by
        intro i
        have hr := hrow i.castSucc
        rw [Fin.sum_univ_castSucc] at hr
        simp only [dropLast_apply]; omega
      have hc_sum : vecSum (fun i : Fin ℓ => b i.castSucc (Fin.last ℓ)) + u (Fin.last ℓ) = v (Fin.last ℓ) := by
        have hc := hcol (Fin.last ℓ)
        rw [Fin.sum_univ_castSucc, hlast_diag] at hc
        exact hc
      have hb'_K : isKMat (dropLast u - fun i => b i.castSucc (Fin.last ℓ)) (dropLast v)
          (fun i j => b i.castSucc j.castSucc) := by
        refine ⟨fun i j hij => hlow i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij),
          fun i => ?_, fun j => ?_⟩
        · have hr := hrow i.castSucc; rw [Fin.sum_univ_castSucc] at hr
          simp only [Pi.sub_apply, dropLast_apply]; omega
        · have hc := hcol j.castSucc; rw [Fin.sum_univ_castSucc] at hc
          have hz : b (Fin.last ℓ) j.castSucc = 0 := hlow (Fin.last ℓ) j.castSucc (Fin.castSucc_lt_last j)
          simp only [dropLast_apply]; omega
      exact ⟨⟨hc_le, hc_sum⟩, isKMat_bound hb'_K, hb'_K⟩
    · simp only [mem_filter, mem_boundedMats] at hb₁ hb₂
      have hc_eq : (fun i : Fin ℓ => b₁ i.castSucc (Fin.last ℓ)) = fun i => b₂ i.castSucc (Fin.last ℓ) :=
        congrArg Sigma.fst h
      have hb'_eq : (fun i j : Fin ℓ => b₁ i.castSucc j.castSucc) = fun i j => b₂ i.castSucc j.castSucc :=
        congrArg Sigma.snd h
      funext i j
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · refine Fin.lastCases ?_ (fun j' => ?_) j
        · have h1 := hb₁.2.2.1 (Fin.last ℓ); have h2 := hb₂.2.2.1 (Fin.last ℓ)
          rw [Fin.sum_univ_castSucc] at h1 h2
          have hz1 : ∑ k : Fin ℓ, b₁ (Fin.last ℓ) k.castSucc = 0 :=
            sum_eq_zero fun k _ => hb₁.2.1 _ _ (Fin.castSucc_lt_last k)
          have hz2 : ∑ k : Fin ℓ, b₂ (Fin.last ℓ) k.castSucc = 0 :=
            sum_eq_zero fun k _ => hb₂.2.1 _ _ (Fin.castSucc_lt_last k)
          omega
        · rw [hb₁.2.1 _ _ (Fin.castSucc_lt_last j'), hb₂.2.1 _ _ (Fin.castSucc_lt_last j')]
      · refine Fin.lastCases (congrFun hc_eq i') (fun j' => congrFun (congrFun hb'_eq i') j') j
    · simp only [mem_sigma, mem_filter, mem_subVecs, mem_boundedMats] at hq
      rcases hq with ⟨⟨hc_le, hc_sum⟩, _, hb'_low, hb'_row, hb'_col⟩
      let b : Fin (ℓ + 1) → Fin (ℓ + 1) → ℕ := fun i j =>
        Fin.lastCases (Fin.lastCases (u (Fin.last ℓ)) (fun _ => 0) j)
          (fun i' => Fin.lastCases (q.1 i') (fun j' => q.2 i' j') j) i
      have hb_K : isKMat u v b := by
        refine ⟨fun i j hij => ?_, fun i => ?_, fun j => ?_⟩
        · induction i using Fin.lastCases with
          | last =>
            induction j using Fin.lastCases with
            | last => exact absurd hij (lt_irrefl _)
            | cast j' => simp [b]
          | cast i' =>
            induction j using Fin.lastCases with
            | last => exact absurd hij (not_lt.mpr (Fin.le_last _))
            | cast j' =>
              simp only [b, Fin.lastCases_castSucc]
              exact hb'_low i' j' (Fin.castSucc_lt_castSucc_iff.mp hij)
        · refine Fin.lastCases ?_ (fun i' => ?_) i
          · rw [Fin.sum_univ_castSucc]; simp [b]
          · rw [Fin.sum_univ_castSucc]; simp only [b, Fin.lastCases_castSucc, Fin.lastCases_last]
            rw [hb'_row i']; have hci : q.1 i' ≤ dropLast u i' := hc_le i'
            simp only [Pi.sub_apply, dropLast_apply] at hci ⊢; omega
        · refine Fin.lastCases ?_ (fun j' => ?_) j
          · rw [Fin.sum_univ_castSucc]; simp only [b, Fin.lastCases_castSucc, Fin.lastCases_last]
            exact hc_sum
          · rw [Fin.sum_univ_castSucc]; simp only [b, Fin.lastCases_castSucc, Fin.lastCases_last, add_zero]
            exact hb'_col j'
      refine ⟨b, mem_filter.mpr ⟨mem_boundedMats.mpr (isKMat_bound hb_K), hb_K⟩, ?_⟩
      exact Sigma.ext (by ext i; simp [b]) (heq_of_eq (by ext i j; simp [b]))
    · rw [Fin.prod_univ_castSucc]
      have hlast_prod : (∏ j : Fin (ℓ + 1), if Fin.last ℓ < j then wK (b (Fin.last ℓ) j) else 1) = 1 :=
        prod_eq_one fun j _ => if_neg (not_lt.mpr (Fin.le_last j))
      rw [hlast_prod, mul_one]
      simp_rw [Fin.prod_univ_castSucc]
      rw [prod_mul_distrib, mul_comm]
      refine congrArg₂ (· * ·) ?_ ?_
      · refine prod_congr rfl fun i _ => ?_
        rw [if_pos (Fin.castSucc_lt_last i)]
      · refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
        simp [Fin.castSucc_lt_castSucc_iff]
  -- Step 2: Expand `∏ i, wK (c i)` via `prod_wK_eq_sum` and re-index `(c, J) ↔ (x, J)` with `dropLast x = c - ind J`
  rw [hstep1]
  simp_rw [prod_wK_eq_sum, sum_mul]
  rw [sum_sigma', sum_sigma']
  refine sum_bij
    (fun p _ => ⟨snocVec (p.1 - ind p.2) (u (Fin.last ℓ)), p.2⟩)
    (fun p hp => ?_) (fun p₁ hp₁ p₂ hp₂ h => ?_) (fun q hq => ?_) (fun p hp => ?_)
  · simp only [mem_sigma, mem_filter, mem_subVecs, mem_univ, true_and] at hp ⊢
    rcases hp with ⟨⟨hc_le, hc_sum⟩, hJc⟩
    have hsnoc_last : snocVec (p.1 - ind p.2) (u (Fin.last ℓ)) (Fin.last ℓ) = u (Fin.last ℓ) := by
      simp [snocVec]
    have hsnoc_drop : dropLast (snocVec (p.1 - ind p.2) (u (Fin.last ℓ))) = p.1 - ind p.2 := by
      ext j; simp [snocVec, dropLast]
    have hle_u : snocVec (p.1 - ind p.2) (u (Fin.last ℓ)) ≤ u := by
      intro i; refine Fin.lastCases (by simp [snocVec]) (fun j => ?_) i
      have hcj : p.1 j ≤ dropLast u j := hc_le j
      simp only [snocVec, Fin.snoc_castSucc, Pi.sub_apply, dropLast_apply] at hcj ⊢; omega
    have hadd_back : p.1 - ind p.2 + ind p.2 = p.1 := by ext j; exact Nat.sub_add_cancel (hJc j)
    have hsum_x : vecSum (snocVec (p.1 - ind p.2) (u (Fin.last ℓ))) + p.2.card = v (Fin.last ℓ) := by
      rw [vecSum_succ, hsnoc_drop, hsnoc_last]
      have hsub := vecSum_sub hJc
      rw [vecSum_ind] at hsub
      omega
    exact ⟨⟨hle_u, hsnoc_last⟩, by rw [hsnoc_drop, hadd_back]; exact hc_le, hsum_x⟩
  · simp only [mem_sigma, mem_filter, mem_subVecs, mem_univ, true_and] at hp₁ hp₂
    have hJ : p₁.2 = p₂.2 := congrArg Sigma.snd h
    have hx : snocVec (p₁.1 - ind p₁.2) (u (Fin.last ℓ)) = snocVec (p₂.1 - ind p₂.2) (u (Fin.last ℓ)) :=
      congrArg Sigma.fst h
    have hc : p₁.1 = p₂.1 := by
      ext j
      have hdrop : (p₁.1 - ind p₁.2) j = (p₂.1 - ind p₂.2) j := by
        have := congrFun hx j.castSucc; simpa [snocVec] using this
      have h1 : ind p₁.2 j ≤ p₁.1 j := hp₁.2 j
      have h2 : ind p₂.2 j ≤ p₂.1 j := hp₂.2 j
      rw [hJ] at hdrop h1
      simp only [Pi.sub_apply] at hdrop; omega
    exact Sigma.ext hc (heq_of_eq hJ)
  · simp only [mem_sigma, mem_filter, mem_subVecs, mem_univ, true_and] at hq
    rcases hq with ⟨⟨hx_le, hx_last⟩, hcle, hsum_x⟩
    let c := dropLast q.1 + ind q.2
    have hsum_c : vecSum c + u (Fin.last ℓ) = v (Fin.last ℓ) := by
      rw [vecSum_succ, hx_last] at hsum_x
      simp only [c, vecSum_add, vecSum_ind]; omega
    refine ⟨⟨c, q.2⟩, ?_, ?_⟩
    · simp only [mem_sigma, mem_filter, mem_subVecs, mem_univ, true_and]
      exact ⟨⟨hcle, hsum_c⟩, fun j => by simp [c]⟩
    · refine Sigma.ext ?_ HEq.rfl
      refine vec_ext_last ?_ (by simp [snocVec, hx_last])
      ext j; simp [c, snocVec, dropLast]
  · simp only [mem_sigma, mem_filter, mem_subVecs, mem_univ, true_and] at hp
    have hsnoc_drop : dropLast (snocVec (p.1 - ind p.2) (u (Fin.last ℓ))) = p.1 - ind p.2 := by
      ext j; simp [snocVec, dropLast]
    rw [hsnoc_drop]
    have hsub_eq : dropLast u - (p.1 - ind p.2) - ind p.2 = dropLast u - p.1 := by
      ext j; have := hp.2 j; simp only [Pi.sub_apply] at *; omega
    rw [hsub_eq]

/-- Alternating bar-removal sum `Rhat` for Step 3 of `zeta_eq`. -/
noncomputable def Rhat (ℓ : ℕ) (pos₀ B w : Vec (ℓ + 1)) : Poly :=
  ∑ k ∈ range (w (Fin.last ℓ) + 1),
    (-1 : Poly) ^ k * Rtilde (ℓ + 1) pos₀ B (w - k • unitVec (Fin.last ℓ))

private lemma sub_smul_last_apply {ℓ : ℕ} (w : Vec (ℓ + 1)) (k : ℕ) (i : Fin (ℓ + 1)) :
    (w - k • unitVec (Fin.last ℓ)) i = if i = Fin.last ℓ then w (Fin.last ℓ) - k else w i := by
  by_cases hi : i = Fin.last ℓ <;> simp [hi, unitVec]

private lemma vecSum_sub_smul_last {ℓ : ℕ} (w : Vec (ℓ + 1)) (k : ℕ) (hk : k ≤ w (Fin.last ℓ)) :
    vecSum (w - k • unitVec (Fin.last ℓ)) + k = vecSum w := by
  have hle : k • unitVec (Fin.last ℓ) ≤ w := fun i => by
    by_cases hi : i = Fin.last ℓ
    · subst hi; simpa [unitVec] using hk
    · simp [hi, unitVec]
  have h := vecSum_sub hle
  have hksum : vecSum (k • unitVec (Fin.last ℓ)) = k := by
    unfold vecSum; simp [unitVec]
  omega

/-- **Module M4a (`Rhat_eq`)**:
Exact evaluation of `Rhat`: vanishes when `B last > 0`, and equals `(-t)^{w last} * Rtilde_ℓ` when `B last = 0`. -/
theorem Rhat_eq {ℓ : ℕ} (pos₀ B w : Vec (ℓ + 1)) (hsum : vecSum B = vecSum w) :
    Rhat ℓ pos₀ B w =
      if B (Fin.last ℓ) = 0 then
        (-Tvar) ^ (w (Fin.last ℓ)) * Rtilde ℓ (dropLast pos₀) (dropLast B) (dropLast w)
      else 0 := by
  -- Induction on `ℓ`, then strong induction on `B 0`
  induction ℓ with
  | zero =>
    have hstrong : ∀ n (B w : Vec 1), B 0 = n → vecSum B = vecSum w →
        Rhat 0 pos₀ B w = if B (Fin.last 0) = 0 then
          (-Tvar) ^ (w (Fin.last 0)) * Rtilde 0 (dropLast pos₀) (dropLast B) (dropLast w) else 0 := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ihn =>
        intro B w hB0 hsum
        have hw0 : w 0 = n := by
          have : vecSum B = B 0 := by simp [vecSum]
          have : vecSum w = w 0 := by simp [vecSum]
          omega
        cases n with
        | zero =>
          unfold Rhat
          simp [Fin.last, hw0, hB0, Rtilde_of_first_zero, Rtilde_zero]
        | succ m =>
          have hBpos : 0 < B 0 := by omega
          have hlast_ne : B (Fin.last 0) ≠ 0 := by simpa [Fin.last] using hBpos.ne'
          rw [if_neg hlast_ne]
          -- Expand each term of `Rhat` at row 0 (`C = decAt B 0`, so `C 0 = m`)
          let C := decAt B 0
          have hC0 : C 0 = m := by simp [C, decAt, hB0]
          have hsum_R : ∀ k ∈ range (w (Fin.last 0) + 1),
              Rtilde 1 pos₀ B (w - k • unitVec (Fin.last 0)) =
                (if k < m + 1 then Rtilde 1 pos₀ C (decAt (w - k • unitVec (Fin.last 0)) 0) else 0) +
                tNum (zeroCount C) * Rtilde 1 pos₀ C (w - k • unitVec (Fin.last 0)) := by
            intro k hk
            rw [Rtilde_of_first_pos pos₀ B _ hBpos, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
            simp only [Fin.sum_univ_zero, sub_zero, sub_smul_last_apply,
              show (0 : Fin 1) = Fin.last 0 from rfl, ↓reduceIte,
              show w (Fin.last 0) = m + 1 from hw0, Nat.sub_pos_iff_lt]
            rfl
          unfold Rhat
          rw [sum_congr rfl fun k hk => by rw [hsum_R k hk, mul_add], sum_add_distrib]
          have hfirst : (∑ k ∈ range (w (Fin.last 0) + 1), (-1 : Poly) ^ k *
              if k < m + 1 then Rtilde 1 pos₀ C (decAt (w - k • unitVec (Fin.last 0)) 0) else 0) =
              Rhat 0 pos₀ C (decAt w 0) := by
            have hwlast : w (Fin.last 0) = m + 1 := hw0
            rw [hwlast, sum_range_succ, if_neg (lt_irrefl _), mul_zero, add_zero]
            unfold Rhat
            have hdec : decAt w 0 (Fin.last 0) = m := by simp [Fin.last, decAt, hw0]
            rw [hdec]
            refine sum_congr rfl fun k hk => ?_
            rw [if_pos (mem_range.mp hk)]
            congr 2; ext i; fin_cases i
            simp [Fin.last, decAt, unitVec]; omega
          have hsecond : (∑ k ∈ range (w (Fin.last 0) + 1), (-1 : Poly) ^ k *
              (tNum (zeroCount C) * Rtilde 1 pos₀ C (w - k • unitVec (Fin.last 0)))) =
              - tNum (zeroCount C) * Rhat 0 pos₀ C (decAt w 0) := by
            have hwlast : w (Fin.last 0) = m + 1 := hw0
            rw [hwlast, sum_range_succ']
            have hk0 : Rtilde 1 pos₀ C (w - 0 • unitVec (Fin.last 0)) = 0 := by
              apply Rtilde_eq_zero_of_sum_gt
              simp only [zero_smul, tsub_zero]
              have : vecSum C = m := by simp [vecSum, hC0]
              have : vecSum w = m + 1 := by simp [vecSum, hw0]
              omega
            rw [hk0, mul_zero, mul_zero, add_zero]
            unfold Rhat
            have hdec : decAt w 0 (Fin.last 0) = m := by simp [Fin.last, decAt, hw0]
            rw [hdec, mul_sum]
            refine sum_congr rfl fun k _ => ?_
            have hvec : w - (k + 1) • unitVec (Fin.last 0) = decAt w 0 - k • unitVec (Fin.last 0) := by
              ext i; fin_cases i; simp [Fin.last, decAt, unitVec]; omega
            rw [hvec, pow_succ]
            ring
          rw [hfirst, hsecond]
          cases m with
          | zero =>
            have hzc : zeroCount C = 1 := by
              unfold zeroCount
              have : univ.filter (fun k : Fin 1 => C k = 0) = {0} := by
                ext i; fin_cases i; simp [hC0]
              rw [this, card_singleton]
            rw [hzc, tNum_one]; ring
          | succ m' =>
            have hCih : Rhat 0 pos₀ C (decAt w 0) = 0 := by
              have := ihn (m' + 1) (by omega) C (decAt w 0) hC0 (by
                have h1 : vecSum C = m' + 1 := by simp [vecSum, hC0]
                have h2 : vecSum (decAt w 0) = m' + 1 := by simp [vecSum, decAt, hw0]
                omega)
              simpa [Fin.last, hC0] using this
            rw [hCih]; ring
    exact hstrong (B 0) B w rfl hsum
  | succ ℓ ihℓ =>
    -- Induction on `B 0` for dimension `ℓ + 2` (so `0 < Fin.last (ℓ + 1)`)
    have hstrong : ∀ n (pos₀ B w : Vec (ℓ + 2)), B 0 = n → vecSum B = vecSum w →
        Rhat (ℓ + 1) pos₀ B w = if B (Fin.last (ℓ + 1)) = 0 then
          (-Tvar) ^ (w (Fin.last (ℓ + 1))) * Rtilde (ℓ + 1) (dropLast pos₀) (dropLast B) (dropLast w)
        else 0 := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ihn =>
        intro pos₀ B w hB0 hsum
        cases n with
        | zero =>
          -- `B 0 = 0`: drop coordinate 0!
          have hne0 : (0 : Fin (ℓ + 2)) ≠ Fin.last (ℓ + 1) := by
            intro h; have := congrArg Fin.val h; simp at this
          by_cases hw0 : w 0 = 0
          · have hdrop : Rhat (ℓ + 1) pos₀ B w = Rhat ℓ (dropFirst pos₀) (dropFirst B) (dropFirst w) := by
              unfold Rhat
              have hlast_eq : w (Fin.last (ℓ + 1)) = dropFirst w (Fin.last ℓ) := rfl
              rw [hlast_eq]
              refine sum_congr rfl fun k _ => ?_
              rw [Rtilde_of_first_zero pos₀ B _ hB0]
              have hwk0 : (w - k • unitVec (Fin.last (ℓ + 1))) 0 = 0 := by
                rw [sub_smul_last_apply, if_neg hne0, hw0]
              rw [if_pos hwk0]
              congr 2
              ext j
              simp only [dropFirst_apply, sub_smul_last_apply]
              have hiff : j.succ = Fin.last (ℓ + 1) ↔ j = Fin.last ℓ := by
                constructor
                · intro h; exact Fin.succ_injective _ h
                · rintro rfl; rfl
              simp [hiff]
            rw [hdrop, ihℓ (dropFirst pos₀) (dropFirst B) (dropFirst w) (by
              have h1 := vecSum_succ_first B; have h2 := vecSum_succ_first w; omega)]
            have hBl : B (Fin.last (ℓ + 1)) = dropFirst B (Fin.last ℓ) := rfl
            have hwl : w (Fin.last (ℓ + 1)) = dropFirst w (Fin.last ℓ) := rfl
            rw [hBl, hwl]
            split_ifs with hBl0
            · congr 1
              rw [Rtilde_of_first_zero (dropLast pos₀) (dropLast B) (dropLast w) hB0,
                show dropLast w 0 = w 0 from rfl, if_pos hw0]
              rfl
            · rfl
          · have hL0 : Rhat (ℓ + 1) pos₀ B w = 0 := by
              unfold Rhat
              refine sum_eq_zero fun k _ => ?_
              rw [Rtilde_of_first_zero pos₀ B _ hB0]
              have hwk0 : (w - k • unitVec (Fin.last (ℓ + 1))) 0 ≠ 0 := by
                rw [sub_smul_last_apply, if_neg hne0]; exact hw0
              rw [if_neg hwk0, mul_zero]
            rw [hL0]
            split_ifs with hBl0
            · rw [Rtilde_of_first_zero (dropLast pos₀) (dropLast B) (dropLast w) hB0,
                show dropLast w 0 = w 0 from rfl, if_neg hw0, mul_zero]
            · rfl
        | succ m =>
          -- `B 0 = m + 1 > 0`: expand `Rtilde` at row 0 (`C = decAt B 0`, `C 0 = m < m + 1`)
          let C := decAt B 0
          have hBpos : 0 < B 0 := by omega
          have hC0 : C 0 = m := by simp [C, decAt, hB0]
          have hClt : m < m + 1 := Nat.lt_succ_self m
          have hsumC : vecSum C + 1 = vecSum w := by
            have hCB : vecSum C + 1 = vecSum B := vecSum_decAt B 0 hBpos
            omega
          have h0ne : (0 : Fin (ℓ + 2)) ≠ Fin.last (ℓ + 1) := by
            intro h; have := congrArg Fin.val h; simp at this
          have hClast : C (Fin.last (ℓ + 1)) = B (Fin.last (ℓ + 1)) := by
            simp [C, decAt, h0ne.symm]
          -- Expand `Rhat` by splitting the one-step recursion of `Rtilde` at each `k`
          have hexp : Rhat (ℓ + 1) pos₀ B w =
              (∑ v : Fin (ℓ + 1), if 0 < w v.castSucc then Rhat (ℓ + 1) pos₀ C (decAt w v.castSucc) else 0) +
              (if 0 < w (Fin.last (ℓ + 1)) then Rhat (ℓ + 1) pos₀ C (decAt w (Fin.last (ℓ + 1))) else 0) -
              (∑ v : Fin ℓ, Tvar ^ raiseDinvR pos₀ C v.castSucc.succ *
                Rhat (ℓ + 1) pos₀ (incAt C v.castSucc.succ) w) -
              Tvar ^ raiseDinvR pos₀ C (Fin.last (ℓ + 1)) *
                Rhat (ℓ + 1) pos₀ (incAt C (Fin.last (ℓ + 1))) w -
              (if 0 < w (Fin.last (ℓ + 1)) then
                tNum (zeroCount C) * Rhat (ℓ + 1) pos₀ C (decAt w (Fin.last (ℓ + 1))) else 0) := by
            unfold Rhat
            have hstep : ∀ k ∈ range (w (Fin.last (ℓ + 1)) + 1),
                (-1 : Poly) ^ k * Rtilde (ℓ + 2) pos₀ B (w - k • unitVec (Fin.last (ℓ + 1))) =
                  (∑ v : Fin (ℓ + 1), (-1 : Poly) ^ k *
                    if 0 < w v.castSucc then
                      Rtilde (ℓ + 2) pos₀ C (decAt w v.castSucc - k • unitVec (Fin.last (ℓ + 1))) else 0) +
                  ((-1 : Poly) ^ k *
                    if k < w (Fin.last (ℓ + 1)) then
                      Rtilde (ℓ + 2) pos₀ C (decAt w (Fin.last (ℓ + 1)) - k • unitVec (Fin.last (ℓ + 1))) else 0) -
                  (∑ v : Fin ℓ, (-1 : Poly) ^ k *
                    (Tvar ^ raiseDinvR pos₀ C v.castSucc.succ *
                      Rtilde (ℓ + 2) pos₀ (incAt C v.castSucc.succ) (w - k • unitVec (Fin.last (ℓ + 1))))) -
                  ((-1 : Poly) ^ k *
                    (Tvar ^ raiseDinvR pos₀ C (Fin.last (ℓ + 1)) *
                      Rtilde (ℓ + 2) pos₀ (incAt C (Fin.last (ℓ + 1))) (w - k • unitVec (Fin.last (ℓ + 1))))) +
                  ((-1 : Poly) ^ k *
                    (tNum (zeroCount C) * Rtilde (ℓ + 2) pos₀ C (w - k • unitVec (Fin.last (ℓ + 1))))) := by
              intro k _
              rw [Rtilde_of_first_pos pos₀ B _ hBpos]
              rw [Fin.sum_univ_castSucc (f := fun v : Fin (ℓ + 2) =>
                if 0 < (w - k • unitVec (Fin.last (ℓ + 1))) v then
                  Rtilde (ℓ + 2) pos₀ C (decAt (w - k • unitVec (Fin.last (ℓ + 1))) v) else 0)]
              rw [Fin.sum_univ_castSucc (f := fun v : Fin (ℓ + 1) =>
                Tvar ^ raiseDinvR pos₀ C v.succ *
                  Rtilde (ℓ + 2) pos₀ (incAt C v.succ) (w - k • unitVec (Fin.last (ℓ + 1))))]
              have h1 : ∀ v : Fin (ℓ + 1),
                  (if 0 < (w - k • unitVec (Fin.last (ℓ + 1))) v.castSucc then
                    Rtilde (ℓ + 2) pos₀ C (decAt (w - k • unitVec (Fin.last (ℓ + 1))) v.castSucc) else 0) =
                  (if 0 < w v.castSucc then
                    Rtilde (ℓ + 2) pos₀ C (decAt w v.castSucc - k • unitVec (Fin.last (ℓ + 1))) else 0) := by
                intro v
                have hne : v.castSucc ≠ Fin.last (ℓ + 1) := (Fin.castSucc_lt_last v).ne
                rw [sub_smul_last_apply, if_neg hne]
                split_ifs with hv
                · congr 1; ext j
                  by_cases hj1 : j = Fin.last (ℓ + 1) <;> by_cases hj2 : j = v.castSucc
                  · exact absurd (hj2.symm.trans hj1) hne
                  · subst hj1; simp [decAt, unitVec, hj2]
                  · subst hj2; simp [decAt, unitVec, hj1]
                  · simp [decAt, unitVec, hj1, hj2]
                · rfl
              have h2 : (if 0 < (w - k • unitVec (Fin.last (ℓ + 1))) (Fin.last (ℓ + 1)) then
                    Rtilde (ℓ + 2) pos₀ C (decAt (w - k • unitVec (Fin.last (ℓ + 1))) (Fin.last (ℓ + 1))) else 0) =
                  (if k < w (Fin.last (ℓ + 1)) then
                    Rtilde (ℓ + 2) pos₀ C (decAt w (Fin.last (ℓ + 1)) - k • unitVec (Fin.last (ℓ + 1))) else 0) := by
                rw [sub_smul_last_apply, if_pos rfl]
                have hiff : 0 < w (Fin.last (ℓ + 1)) - k ↔ k < w (Fin.last (ℓ + 1)) := by omega
                simp only [hiff]
                split_ifs with hk
                · congr 1; ext j
                  by_cases hj : j = Fin.last (ℓ + 1)
                  · subst hj; simp [decAt, unitVec]; omega
                  · simp [decAt, unitVec, hj]
                · rfl
              simp_rw [h1, h2]
              have hsucc_last : (Fin.last ℓ).succ = Fin.last (ℓ + 1) := rfl
              rw [hsucc_last]
              simp only [mul_add, mul_sub, mul_sum]
              ring
            rw [sum_congr rfl hstep, sum_add_distrib, sum_sub_distrib, sum_sub_distrib, sum_add_distrib]
            -- Match each of the 5 sums
            have hS1 : (∑ k ∈ range (w (Fin.last (ℓ + 1)) + 1), ∑ v : Fin (ℓ + 1), (-1 : Poly) ^ k *
                if 0 < w v.castSucc then
                  Rtilde (ℓ + 2) pos₀ C (decAt w v.castSucc - k • unitVec (Fin.last (ℓ + 1))) else 0) =
                ∑ v : Fin (ℓ + 1), if 0 < w v.castSucc then
                  ∑ k ∈ range (decAt w v.castSucc (Fin.last (ℓ + 1)) + 1), (-1 : Poly) ^ k *
                    Rtilde (ℓ + 2) pos₀ C (decAt w v.castSucc - k • unitVec (Fin.last (ℓ + 1))) else 0 := by
              rw [sum_comm]
              refine sum_congr rfl fun v _ => ?_
              have hdec_last : decAt w v.castSucc (Fin.last (ℓ + 1)) = w (Fin.last (ℓ + 1)) := by
                simp [decAt, (Fin.castSucc_lt_last v).ne']
              rw [hdec_last]
              by_cases hv : 0 < w v.castSucc
              · simp only [if_pos hv]
              · simp only [if_neg hv, mul_zero, sum_const_zero]
            have hS2 : (∑ k ∈ range (w (Fin.last (ℓ + 1)) + 1), (-1 : Poly) ^ k *
                if k < w (Fin.last (ℓ + 1)) then
                  Rtilde (ℓ + 2) pos₀ C (decAt w (Fin.last (ℓ + 1)) - k • unitVec (Fin.last (ℓ + 1))) else 0) =
                if 0 < w (Fin.last (ℓ + 1)) then
                  ∑ k ∈ range (decAt w (Fin.last (ℓ + 1)) (Fin.last (ℓ + 1)) + 1), (-1 : Poly) ^ k *
                    Rtilde (ℓ + 2) pos₀ C (decAt w (Fin.last (ℓ + 1)) - k • unitVec (Fin.last (ℓ + 1))) else 0 := by
              cases hw : w (Fin.last (ℓ + 1)) with
              | zero => simp
              | succ r =>
                rw [if_pos (Nat.succ_pos r), sum_range_succ, if_neg (lt_irrefl _), mul_zero, add_zero]
                have hdec_last : decAt w (Fin.last (ℓ + 1)) (Fin.last (ℓ + 1)) = r := by
                  simp [decAt, hw]
                rw [hdec_last]
                exact sum_congr rfl fun k hk => by rw [if_pos (mem_range.mp hk)]
            have hS3 : (∑ k ∈ range (w (Fin.last (ℓ + 1)) + 1), ∑ v : Fin ℓ, (-1 : Poly) ^ k *
                (Tvar ^ raiseDinvR pos₀ C v.castSucc.succ *
                  Rtilde (ℓ + 2) pos₀ (incAt C v.castSucc.succ) (w - k • unitVec (Fin.last (ℓ + 1))))) =
                ∑ v : Fin ℓ, Tvar ^ raiseDinvR pos₀ C v.castSucc.succ *
                  ∑ k ∈ range (w (Fin.last (ℓ + 1)) + 1), (-1 : Poly) ^ k *
                    Rtilde (ℓ + 2) pos₀ (incAt C v.castSucc.succ) (w - k • unitVec (Fin.last (ℓ + 1))) := by
              rw [sum_comm]
              refine sum_congr rfl fun v _ => ?_
              rw [mul_sum]
              exact sum_congr rfl fun k _ => by ring
            have hS4 : (∑ k ∈ range (w (Fin.last (ℓ + 1)) + 1), (-1 : Poly) ^ k *
                (Tvar ^ raiseDinvR pos₀ C (Fin.last (ℓ + 1)) *
                  Rtilde (ℓ + 2) pos₀ (incAt C (Fin.last (ℓ + 1))) (w - k • unitVec (Fin.last (ℓ + 1))))) =
                Tvar ^ raiseDinvR pos₀ C (Fin.last (ℓ + 1)) *
                  ∑ k ∈ range (w (Fin.last (ℓ + 1)) + 1), (-1 : Poly) ^ k *
                    Rtilde (ℓ + 2) pos₀ (incAt C (Fin.last (ℓ + 1))) (w - k • unitVec (Fin.last (ℓ + 1))) := by
              rw [mul_sum]
              exact sum_congr rfl fun k _ => by ring
            have hS5 : (∑ k ∈ range (w (Fin.last (ℓ + 1)) + 1), (-1 : Poly) ^ k *
                (tNum (zeroCount C) * Rtilde (ℓ + 2) pos₀ C (w - k • unitVec (Fin.last (ℓ + 1))))) =
                -(if 0 < w (Fin.last (ℓ + 1)) then
                  tNum (zeroCount C) *
                    ∑ k ∈ range (decAt w (Fin.last (ℓ + 1)) (Fin.last (ℓ + 1)) + 1), (-1 : Poly) ^ k *
                      Rtilde (ℓ + 2) pos₀ C (decAt w (Fin.last (ℓ + 1)) - k • unitVec (Fin.last (ℓ + 1))) else 0) := by
              cases hw : w (Fin.last (ℓ + 1)) with
              | zero =>
                simp only [Nat.zero_add, range_one, sum_singleton, pow_zero, one_mul, zero_smul,
                  tsub_zero, lt_self_iff_false, ↓reduceIte, neg_zero]
                rw [Rtilde_eq_zero_of_sum_gt pos₀ C w (by omega), mul_zero]
              | succ r =>
                rw [if_pos (Nat.succ_pos r), sum_range_succ']
                have hk0 : Rtilde (ℓ + 2) pos₀ C (w - 0 • unitVec (Fin.last (ℓ + 1))) = 0 := by
                  simp only [zero_smul, tsub_zero]
                  exact Rtilde_eq_zero_of_sum_gt pos₀ C w (by omega)
                rw [hk0, mul_zero, mul_zero, add_zero]
                have hdec_last : decAt w (Fin.last (ℓ + 1)) (Fin.last (ℓ + 1)) = r := by
                  simp [decAt, hw]
                rw [hdec_last, mul_sum, ← sum_neg_distrib]
                refine sum_congr rfl fun k _ => ?_
                have hvec : w - (k + 1) • unitVec (Fin.last (ℓ + 1)) =
                    decAt w (Fin.last (ℓ + 1)) - k • unitVec (Fin.last (ℓ + 1)) := by
                  ext j; by_cases hj : j = Fin.last (ℓ + 1)
                  · subst hj; simp [decAt, unitVec]; omega
                  · simp [decAt, unitVec, hj]
                rw [hvec, pow_succ]; ring
            rw [hS1, hS2, hS3, hS4, hS5]
            ring
          rw [hexp]
          -- Apply IH (`ihn`) to EVERY term on RHS!
          have hprimed_last : Rhat (ℓ + 1) pos₀ (incAt C (Fin.last (ℓ + 1))) w = 0 := by
            have h0_inc : incAt C (Fin.last (ℓ + 1)) 0 = m := by simp [incAt, hC0, h0ne]
            have hsum_inc : vecSum (incAt C (Fin.last (ℓ + 1))) = vecSum w := by
              rw [vecSum_incAt]; omega
            rw [ihn m hClt pos₀ (incAt C (Fin.last (ℓ + 1))) w h0_inc hsum_inc]
            rw [if_neg (by simp [incAt])]
          rw [hprimed_last, mul_zero, sub_zero]
          by_cases hBl0 : B (Fin.last (ℓ + 1)) = 0
          · rw [if_pos hBl0]
            have hCl0 : C (Fin.last (ℓ + 1)) = 0 := by rw [hClast, hBl0]
            -- Rewrite each surviving `Rhat` term via IH (`ihn m hClt`)
            have hT1 : (∑ v : Fin (ℓ + 1), if 0 < w v.castSucc then
                Rhat (ℓ + 1) pos₀ C (decAt w v.castSucc) else 0) =
                (-Tvar) ^ (w (Fin.last (ℓ + 1))) *
                  ∑ v : Fin (ℓ + 1), if 0 < dropLast w v then
                    Rtilde (ℓ + 1) (dropLast pos₀) (dropLast C) (decAt (dropLast w) v) else 0 := by
              rw [mul_sum]
              refine sum_congr rfl fun v _ => ?_
              rw [dropLast_apply]
              split_ifs with hv
              · have hsum_v : vecSum C = vecSum (decAt w v.castSucc) := by
                  have := vecSum_decAt w v.castSucc hv; omega
                rw [ihn m hClt pos₀ C (decAt w v.castSucc) hC0 hsum_v, if_pos hCl0,
                  dropLast_decAt_castSucc]
                have hdec_last : decAt w v.castSucc (Fin.last (ℓ + 1)) = w (Fin.last (ℓ + 1)) := by
                  simp [decAt, (Fin.castSucc_lt_last v).ne']
                rw [hdec_last]
              · simp
            have hT3 : (∑ v : Fin ℓ, Tvar ^ raiseDinvR pos₀ C v.castSucc.succ *
                Rhat (ℓ + 1) pos₀ (incAt C v.castSucc.succ) w) =
                (-Tvar) ^ (w (Fin.last (ℓ + 1))) *
                  ∑ v : Fin ℓ, Tvar ^ raiseDinvR (dropLast pos₀) (dropLast C) v.succ *
                    Rtilde (ℓ + 1) (dropLast pos₀) (incAt (dropLast C) v.succ) (dropLast w) := by
              rw [mul_sum]
              refine sum_congr rfl fun v _ => ?_
              have h0_v : incAt C v.castSucc.succ 0 = m := by simp [incAt, hC0, (Fin.succ_ne_zero _).symm]
              have hsum_v : vecSum (incAt C v.castSucc.succ) = vecSum w := by
                rw [vecSum_incAt]; omega
              have hne_v : Fin.last (ℓ + 1) ≠ v.castSucc.succ := by
                intro h
                have := congrArg Fin.val h; simp at this; omega
              have hlast_v : incAt C v.castSucc.succ (Fin.last (ℓ + 1)) = 0 := by
                simp [incAt, hCl0, hne_v]
              have hdrop_inc : dropLast (incAt C v.castSucc.succ) = incAt (dropLast C) v.succ := by
                ext j
                have hiff : j.castSucc = v.castSucc.succ ↔ j = v.succ := by
                  constructor
                  · intro h; exact Fin.ext (by have := congrArg Fin.val h; simp at this; exact this)
                  · rintro rfl; ext; simp
                simp [dropLast, incAt, hiff]
              have hraise : raiseDinvR pos₀ C v.castSucc.succ =
                  raiseDinvR (dropLast pos₀) (dropLast C) v.succ := by
                unfold raiseDinvR
                symm
                refine card_bij (fun k _ => k.castSucc) (fun k hk => ?_)
                  (fun _ _ _ _ h => Fin.castSucc_inj.mp h) (fun k hk => ?_)
                · simp only [mem_filter, mem_univ, true_and] at hk ⊢
                  have hlt : k.castSucc < v.castSucc.succ := by
                    simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hk ⊢; exact hk.1
                  have hbt : beats pos₀ C v.castSucc.succ k.castSucc := by
                    have hvs : v.castSucc.succ = v.succ.castSucc := by ext; simp
                    rw [hvs]; exact hk.2
                  exact ⟨hlt, hbt⟩
                · simp only [mem_filter, mem_univ, true_and] at hk
                  have hkne : k ≠ Fin.last (ℓ + 1) := (lt_trans hk.1 (by
                    simp only [Fin.lt_def, Fin.val_succ, Fin.val_castSucc, Fin.val_last]; omega)).ne
                  refine ⟨k.castPred hkne, ?_, Fin.castSucc_castPred k hkne⟩
                  simp only [mem_filter, mem_univ, true_and]
                  have hkeq := Fin.castSucc_castPred k hkne
                  have hvs : v.castSucc.succ = v.succ.castSucc := by ext; simp
                  rw [← hkeq, hvs] at hk
                  exact ⟨Fin.castSucc_lt_castSucc_iff.mp hk.1, hk.2⟩
              rw [ihn m hClt pos₀ _ w h0_v hsum_v, if_pos hlast_v, hdrop_inc, hraise]
              ring
            have hzc_succ : zeroCount C = zeroCount (dropLast C) + 1 := by
              unfold zeroCount
              have hunion : (univ.filter fun k : Fin (ℓ + 2) => C k = 0) =
                  insert (Fin.last (ℓ + 1)) ((univ.filter fun j : Fin (ℓ + 1) => dropLast C j = 0).map Fin.castSuccEmb) := by
                ext k; refine Fin.lastCases (by simp [hCl0]) (fun j => ?_) k
                simp only [mem_filter, mem_univ, true_and, mem_insert, mem_map, Fin.castSuccEmb_apply,
                  (Fin.castSucc_lt_last j).ne, false_or, dropLast_apply]
                exact ⟨fun h => ⟨j, mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩,
                  fun ⟨a, ha, h⟩ => by rw [← Fin.castSucc_inj.mp h]; exact (mem_filter.mp ha).2⟩
              rw [hunion, card_insert_of_notMem (by simp [(Fin.castSucc_lt_last _).ne]), card_map]
            have hT25 :
                (if 0 < w (Fin.last (ℓ + 1)) then Rhat (ℓ + 1) pos₀ C (decAt w (Fin.last (ℓ + 1))) else 0) -
                (if 0 < w (Fin.last (ℓ + 1)) then
                  tNum (zeroCount C) * Rhat (ℓ + 1) pos₀ C (decAt w (Fin.last (ℓ + 1))) else 0) =
                (-Tvar) ^ (w (Fin.last (ℓ + 1))) *
                  (tNum (zeroCount (dropLast C)) * Rtilde (ℓ + 1) (dropLast pos₀) (dropLast C) (dropLast w)) := by
              cases hw : w (Fin.last (ℓ + 1)) with
              | zero =>
                simp only [lt_self_iff_false, ↓reduceIte, sub_self, pow_zero, one_mul]
                symm
                have hgt : vecSum (dropLast C) < vecSum (dropLast w) := by
                  have h1 := vecSum_succ C; have h2 := vecSum_succ w
                  rw [hCl0] at h1; rw [hw] at h2; omega
                rw [Rtilde_eq_zero_of_sum_gt (dropLast pos₀) (dropLast C) (dropLast w) hgt, mul_zero]
              | succ r =>
                rw [if_pos (Nat.succ_pos r), if_pos (Nat.succ_pos r)]
                have hsum_d : vecSum C = vecSum (decAt w (Fin.last (ℓ + 1))) := by
                  have := vecSum_decAt w (Fin.last (ℓ + 1)) (by omega); omega
                have hdec_last : decAt w (Fin.last (ℓ + 1)) (Fin.last (ℓ + 1)) = r := by
                  simp [decAt, hw]
                rw [ihn m hClt pos₀ C _ hC0 hsum_d, if_pos hCl0, hdec_last, dropLast_decAt_last,
                  hzc_succ, tNum_succ, pow_succ]
                ring
            rw [Rtilde_of_first_pos (dropLast pos₀) (dropLast B) (dropLast w) hBpos]
            have hdropC : decAt (dropLast B) 0 = dropLast C := by
              ext j; simp [C, decAt, dropLast, Fin.castSucc_eq_zero_iff]
            rw [hdropC, hT1, hT3]
            linear_combination hT25
          · -- `B (Fin.last (ℓ + 1)) ≠ 0`: every term on RHS vanishes by IH!
            rw [if_neg hBl0]
            have hClne : C (Fin.last (ℓ + 1)) ≠ 0 := by rwa [hClast]
            have hT1 : (∑ v : Fin (ℓ + 1), if 0 < w v.castSucc then
                Rhat (ℓ + 1) pos₀ C (decAt w v.castSucc) else 0) = 0 := by
              refine sum_eq_zero fun v _ => ?_
              split_ifs with hv
              · have hsum_v : vecSum C = vecSum (decAt w v.castSucc) := by
                  have := vecSum_decAt w v.castSucc hv; omega
                rw [ihn m hClt pos₀ C _ hC0 hsum_v, if_neg hClne]
              · rfl
            have hT2 : (if 0 < w (Fin.last (ℓ + 1)) then
                Rhat (ℓ + 1) pos₀ C (decAt w (Fin.last (ℓ + 1))) else 0) = 0 := by
              split_ifs with hw
              · have hsum_d : vecSum C = vecSum (decAt w (Fin.last (ℓ + 1))) := by
                  have := vecSum_decAt w (Fin.last (ℓ + 1)) hw; omega
                rw [ihn m hClt pos₀ C _ hC0 hsum_d, if_neg hClne]
              · rfl
            have hT3 : (∑ v : Fin ℓ, Tvar ^ raiseDinvR pos₀ C v.castSucc.succ *
                Rhat (ℓ + 1) pos₀ (incAt C v.castSucc.succ) w) = 0 := by
              refine sum_eq_zero fun v _ => ?_
              have h0_v : incAt C v.castSucc.succ 0 = m := by simp [incAt, hC0, (Fin.succ_ne_zero _).symm]
              have hsum_v : vecSum (incAt C v.castSucc.succ) = vecSum w := by
                rw [vecSum_incAt]; omega
              have hne_v : incAt C v.castSucc.succ (Fin.last (ℓ + 1)) ≠ 0 := by
                simp only [incAt_apply]; omega
              rw [ihn m hClt pos₀ _ w h0_v hsum_v, if_neg hne_v, mul_zero]
            have hT5 : (if 0 < w (Fin.last (ℓ + 1)) then
                tNum (zeroCount C) * Rhat (ℓ + 1) pos₀ C (decAt w (Fin.last (ℓ + 1))) else 0) = 0 := by
              split_ifs with hw
              · have hsum_d : vecSum C = vecSum (decAt w (Fin.last (ℓ + 1))) := by
                  have := vecSum_decAt w (Fin.last (ℓ + 1)) hw; omega
                rw [ihn m hClt pos₀ C _ hC0 hsum_d, if_neg hClne, mul_zero]
              · rfl
            rw [hT1, hT2, hT3, hT5]; ring
    exact hstrong (B 0) pos₀ B w rfl hsum

/-- Alternating subset-sum cancellation for Step 1 of `zeta_eq`:
`∑_{x + 1_J = w} (-1)^|J| = if w = 0 then 1 else 0`. -/
private lemma sum_subVec_alt {ℓ : ℕ} (w : Vec ℓ) :
    (∑ J ∈ (univ : Finset (Finset (Fin ℓ))).filter (fun J => ind J ≤ w), (-1 : Poly) ^ J.card) =
      if w = 0 then 1 else 0 := by
  have hprod : (∏ i : Fin ℓ, (1 + if 1 ≤ w i then (-1 : Poly) else 0)) =
      ∑ J ∈ (univ : Finset (Finset (Fin ℓ))).filter (fun J => ind J ≤ w), (-1 : Poly) ^ J.card := by
    rw [prod_one_add, powerset_univ, sum_filter]
    refine sum_congr rfl fun J _ => ?_
    by_cases hJw : ind J ≤ w
    · rw [if_pos hJw]
      have h1 : ∀ i ∈ J, (if 1 ≤ w i then (-1 : Poly) else 0) = -1 := fun i hi =>
        if_pos (by simpa [hi] using hJw i)
      rw [prod_congr rfl h1, prod_const]
    · rw [if_neg hJw]
      have hex : ∃ i ∈ J, ¬ (1 ≤ w i) := by
        by_contra hall; push_neg at hall
        apply hJw; intro i; by_cases hi : i ∈ J
        · simpa [hi] using hall i hi
        · simp [hi]
      rcases hex with ⟨i, hiJ, hnot⟩
      exact prod_eq_zero hiJ (if_neg hnot)
  rw [← hprod]
  by_cases hw : w = 0
  · subst hw; simp
  · rw [if_neg hw]
    have hex : ∃ i : Fin ℓ, 1 ≤ w i := by
      by_contra hall; push_neg at hall
      apply hw; ext i; have := hall i; simp only [Pi.zero_apply]; omega
    rcases hex with ⟨i, hi⟩
    exact prod_eq_zero (mem_univ i) (by rw [if_pos hi]; ring)

/-- **Module M4b Main Theorem (`zeta_eq`)**:
`Lᵀ * R = K` (exact interface expected by `SymLine.lean`). -/
theorem zeta_eq {ℓ : ℕ} {pos₀ : Vec ℓ} (hinj : Function.Injective pos₀)
    {e : ℕ} (u v : Vec ℓ) (hu : vecSum u = e) (hv : vecSum v = e) :
    (∑ A ∈ wordsFinset ℓ e, L ℓ pos₀ A u * R ℓ pos₀ A v) = K ℓ u v := by
  revert pos₀ hinj e u v
  induction ℓ with
  | zero =>
    intro pos₀ _ e u v hu hv
    have he0 : e = 0 := by rw [← hu]; simp [vecSum]
    subst he0
    have hw : wordsFinset 0 0 = {fun i => i.elim0} := by
      ext A; simp only [mem_wordsFinset, mem_singleton]
      exact ⟨fun _ => funext fun i => i.elim0, fun _ => by simp [vecSum]⟩
    rw [hw, sum_singleton, L_zero, R_zero, mul_one]
    unfold K
    have hm : (boundedMats 0 (vecSum u)).filter (isKMat u v) = {fun i _ => i.elim0} := by
      ext b; simp only [mem_filter, mem_boundedMats, mem_singleton]
      constructor
      · intro _; funext i; exact i.elim0
      · rintro rfl; exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun j => j.elim0⟩
    rw [hm, sum_singleton]; simp
  | succ ℓ ih =>
    intro pos₀ hinj e u v hu hv
    -- Step 1: Insert telescoping sum `∑_{x ≤ u} ∑_{J : x + 1_J ≤ u} (-1)^|J|`
    have hstep1 :
        (∑ A ∈ wordsFinset (ℓ + 1) e, L (ℓ + 1) pos₀ A u * R (ℓ + 1) pos₀ A v) =
        ∑ x ∈ (subVecs u).filter (fun x => vecSum x ≤ v (Fin.last ℓ)),
          ∑ k ∈ range (v (Fin.last ℓ) - vecSum x + 1), (-1 : Poly) ^ k *
            ∑ J ∈ (univ : Finset (Fin (ℓ + 1))).powersetCard k,
              if ind J ≤ u - x then
                ∑ A ∈ wordsFinset (ℓ + 1) (e - vecSum x - k),
                  L (ℓ + 1) pos₀ A (u - x - ind J) * R (ℓ + 1) pos₀ A (v - (vecSum x + k) • unitVec (Fin.last ℓ))
              else 0 := by
      -- First expand the inner sum over `w = u - u'` (`u' ≤ u`) via `sum_subVec_alt`
      have htele : ∀ u' ∈ subVecs u,
          (if u' = u then (1 : Poly) else 0) =
            ∑ J ∈ (univ : Finset (Finset (Fin (ℓ + 1)))).filter (fun J => ind J ≤ u - u'),
              (-1 : Poly) ^ J.card := by
        intro u' hu'
        rw [sum_subVec_alt (u - u')]
        have hiff : u - u' = 0 ↔ u' = u := by
          have hle := mem_subVecs.mp hu'
          constructor
          · intro h0; ext i
            exact le_antisymm (hle i) (Nat.sub_eq_zero_iff_le.mp (congrFun h0 i))
          · rintro rfl; ext i; simp
        simp [hiff]
      have hsum_u' :
          (∑ A ∈ wordsFinset (ℓ + 1) e, L (ℓ + 1) pos₀ A u * R (ℓ + 1) pos₀ A v) =
          ∑ u' ∈ (subVecs u).filter (fun u' => vecSum u - vecSum u' ≤ v (Fin.last ℓ)),
            (∑ J ∈ (univ : Finset (Finset (Fin (ℓ + 1)))).filter (fun J => ind J ≤ u - u'),
              (-1 : Poly) ^ J.card) *
            ∑ A ∈ wordsFinset (ℓ + 1) (vecSum u'),
              L (ℓ + 1) pos₀ A u' * R (ℓ + 1) pos₀ A (v - (vecSum u - vecSum u') • unitVec (Fin.last ℓ)) := by
        have hmem_u : u ∈ (subVecs u).filter (fun u' => vecSum u - vecSum u' ≤ v (Fin.last ℓ)) := by
          simp [mem_subVecs]
        symm
        rw [sum_eq_single u]
        · rw [← htele u (mem_subVecs.mpr le_rfl), if_pos rfl, one_mul, Nat.sub_self, zero_smul, tsub_zero, hu]
        · intro u' hu' hne
          rw [← htele u' (mem_filter.mp hu').1, if_neg hne, zero_mul]
        · intro hnot; exact absurd hmem_u hnot
      rw [hsum_u']
      simp_rw [sum_mul]
      -- Re-index `(u', J)` ↔ `(x, k, J)` where `x = u - u' - ind J`, `k = J.card`
      have hreidx :
          (∑ u' ∈ (subVecs u).filter (fun u' => vecSum u - vecSum u' ≤ v (Fin.last ℓ)),
            ∑ J ∈ (univ : Finset (Finset (Fin (ℓ + 1)))).filter (fun J => ind J ≤ u - u'),
              (-1 : Poly) ^ J.card *
                ∑ A ∈ wordsFinset (ℓ + 1) (vecSum u'),
                  L (ℓ + 1) pos₀ A u' * R (ℓ + 1) pos₀ A (v - (vecSum u - vecSum u') • unitVec (Fin.last ℓ))) =
          ∑ x ∈ (subVecs u).filter (fun x => vecSum x ≤ v (Fin.last ℓ)),
            ∑ J ∈ (univ : Finset (Finset (Fin (ℓ + 1)))).filter
                (fun J => ind J ≤ u - x ∧ vecSum x + J.card ≤ v (Fin.last ℓ)),
              (-1 : Poly) ^ J.card *
                ∑ A ∈ wordsFinset (ℓ + 1) (e - vecSum x - J.card),
                  L (ℓ + 1) pos₀ A (u - x - ind J) *
                    R (ℓ + 1) pos₀ A (v - (vecSum x + J.card) • unitVec (Fin.last ℓ)) := by
        rw [sum_sigma', sum_sigma']
        refine sum_bij (fun p _ => ⟨u - p.1 - ind p.2, p.2⟩) (fun p hp => ?_)
          (fun p₁ hp₁ p₂ hp₂ h => ?_) (fun q hq => ?_) (fun p hp => ?_)
        · simp only [mem_sigma, mem_filter, mem_subVecs, mem_univ, true_and] at hp ⊢
          rcases hp with ⟨⟨hu'le, hdv⟩, hJle⟩
          have hsub1 := vecSum_sub hu'le
          have hsub2 := vecSum_sub hJle
          rw [vecSum_ind] at hsub2
          have hxle : u - p.1 - ind p.2 ≤ u := fun i => by simp; omega
          have hJux : ind p.2 ≤ u - (u - p.1 - ind p.2) := fun i => by
            have h1 : p.1 i ≤ u i := hu'le i
            have h2 : ind p.2 i ≤ (u - p.1) i := hJle i
            simp at h2 ⊢; omega
          exact ⟨⟨hxle, by omega⟩, hJux, by omega⟩
        · simp only [mem_sigma, mem_filter, mem_subVecs, mem_univ, true_and] at hp₁ hp₂
          have hJ : p₁.2 = p₂.2 := congrArg Sigma.snd h
          have hx : u - p₁.1 - ind p₁.2 = u - p₂.1 - ind p₂.2 := congrArg Sigma.fst h
          have hu' : p₁.1 = p₂.1 := by
            ext i
            have h1 : p₁.1 i ≤ u i := hp₁.1.1 i; have h2 : p₂.1 i ≤ u i := hp₂.1.1 i
            have h3 : ind p₁.2 i ≤ (u - p₁.1) i := hp₁.2 i; have h4 : ind p₂.2 i ≤ (u - p₂.1) i := hp₂.2 i
            have h5 := congrFun hx i
            rw [hJ] at h3 h5; simp at h3 h4 h5; omega
          exact Sigma.ext hu' (heq_of_eq hJ)
        · simp only [mem_sigma, mem_filter, mem_subVecs, mem_univ, true_and] at hq
          rcases hq with ⟨⟨hxle, hxv⟩, hJux, hxJv⟩
          let u' := u - q.1 - ind q.2
          have hu'le : u' ≤ u := fun i => by simp [u']; omega
          have hsub_u' : u - u' = q.1 + ind q.2 := by
            ext i; have h1 : q.1 i ≤ u i := hxle i; have h2 : ind q.2 i ≤ (u - q.1) i := hJux i
            simp [u'] at h2 ⊢; omega
          have hsum_diff : vecSum u - vecSum u' = vecSum q.1 + q.2.card := by
            have := vecSum_sub hu'le
            rw [hsub_u', vecSum_add, vecSum_ind] at this; omega
          refine ⟨⟨u', q.2⟩, ?_, ?_⟩
          · simp only [mem_sigma, mem_filter, mem_subVecs, mem_univ, true_and]
            exact ⟨⟨hu'le, by omega⟩, by rw [hsub_u']; exact fun i => by simp⟩
          · refine Sigma.ext ?_ HEq.rfl
            rw [hsub_u']; ext i; simp
        · simp only [mem_sigma, mem_filter, mem_subVecs, mem_univ, true_and] at hp
          rcases hp with ⟨⟨hu'le, _⟩, hJle⟩
          have hsub1 := vecSum_sub hu'le
          have hsub2 := vecSum_sub hJle
          rw [vecSum_ind] at hsub2
          have hu'_eq : u - (u - p.1 - ind p.2) - ind p.2 = p.1 := by
            ext i; have h1 : p.1 i ≤ u i := hu'le i; have h2 : ind p.2 i ≤ (u - p.1) i := hJle i
            simp at h2 ⊢; omega
          have hsum1 : e - vecSum (u - p.1 - ind p.2) - p.2.card = vecSum p.1 := by omega
          have hsum2 : vecSum (u - p.1 - ind p.2) + p.2.card = vecSum u - vecSum p.1 := by omega
          rw [hu'_eq, hsum1, hsum2]
      rw [hreidx]
      refine sum_congr rfl fun x hx => ?_
      -- Group inner sum over `J` by `k = J.card ∈ range (v last - vecSum x + 1)`
      rw [← sum_fiberwise_of_maps_to (g := Finset.card) (t := range (v (Fin.last ℓ) - vecSum x + 1))]
      · refine sum_congr rfl fun k hk => ?_
        rw [mul_sum]
        have hfilt : ((univ : Finset (Finset (Fin (ℓ + 1)))).filter
            (fun J => ind J ≤ u - x ∧ vecSum x + J.card ≤ v (Fin.last ℓ))).filter
            (fun J => J.card = k) =
            ((univ : Finset (Fin (ℓ + 1))).powersetCard k).filter (fun J => ind J ≤ u - x) := by
          ext J; simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
          have hkv := mem_range.mp hk
          have hxv := (mem_filter.mp hx).2
          constructor
          · rintro ⟨⟨h1, _⟩, rfl⟩; exact ⟨rfl, h1⟩
          · rintro ⟨rfl, h1⟩; exact ⟨⟨h1, by omega⟩, rfl⟩
        rw [hfilt, sum_filter]
        refine sum_congr rfl fun J hJ => ?_
        have hJk := (mem_powersetCard.mp hJ).2
        split_ifs with hJu
        · rw [hJk]
        · rw [mul_zero]
      · intro J hJ
        have h1 := (mem_filter.mp hJ).2.2
        have h2 := (mem_filter.mp hx).2
        rw [mem_range]; omega
    -- Step 2: Apply `phi_eq` and `eta_eq` to collapse inner sum into `Rhat`!
    have hstep2 :
        (∑ A ∈ wordsFinset (ℓ + 1) e, L (ℓ + 1) pos₀ A u * R (ℓ + 1) pos₀ A v) =
        ∑ x ∈ (subVecs u).filter (fun x => vecSum x ≤ v (Fin.last ℓ)),
          ∑ B ∈ wordsFinset (ℓ + 1) (e - vecSum x),
            L (ℓ + 1) pos₀ B (u - x) * Rhat ℓ pos₀ B (v - vecSum x • unitVec (Fin.last ℓ)) := by
      rw [hstep1]
      refine sum_congr rfl fun x hx => ?_
      have hxle := mem_subVecs.mp (mem_filter.mp hx).1
      have hxv := (mem_filter.mp hx).2
      have hxsum : vecSum (u - x) = e - vecSum x := by have := vecSum_sub hxle; omega
      have hinner : ∀ k ∈ range (v (Fin.last ℓ) - vecSum x + 1),
          (∑ J ∈ (univ : Finset (Fin (ℓ + 1))).powersetCard k,
            if ind J ≤ u - x then
              ∑ A ∈ wordsFinset (ℓ + 1) (e - vecSum x - k),
                L (ℓ + 1) pos₀ A (u - x - ind J) *
                  R (ℓ + 1) pos₀ A (v - (vecSum x + k) • unitVec (Fin.last ℓ))
            else 0) =
          ∑ B ∈ wordsFinset (ℓ + 1) (e - vecSum x),
            L (ℓ + 1) pos₀ B (u - x) *
              Rtilde (ℓ + 1) pos₀ B (v - (vecSum x + k) • unitVec (Fin.last ℓ)) := by
        intro k hk
        have hkv : vecSum x + k ≤ v (Fin.last ℓ) := by have := mem_range.mp hk; omega
        have hke : k ≤ e - vecSum x := by
          have : v (Fin.last ℓ) ≤ vecSum v := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ _)
          omega
        -- Push `if` inside sum over `A`, swap `J` and `A`, apply `phi_eq`!
        have hswap1 :
            (∑ J ∈ (univ : Finset (Fin (ℓ + 1))).powersetCard k,
              if ind J ≤ u - x then
                ∑ A ∈ wordsFinset (ℓ + 1) (e - vecSum x - k),
                  L (ℓ + 1) pos₀ A (u - x - ind J) *
                    R (ℓ + 1) pos₀ A (v - (vecSum x + k) • unitVec (Fin.last ℓ))
              else 0) =
            ∑ A ∈ wordsFinset (ℓ + 1) (e - vecSum x - k),
              (∑ J ∈ (univ : Finset (Fin (ℓ + 1))).powersetCard k,
                if ind J ≤ u - x then L (ℓ + 1) pos₀ A (u - x - ind J) else 0) *
              R (ℓ + 1) pos₀ A (v - (vecSum x + k) • unitVec (Fin.last ℓ)) := by
          simp_rw [sum_mul]
          rw [sum_comm]
          refine sum_congr rfl fun J _ => ?_
          by_cases hJu : ind J ≤ u - x
          · simp only [if_pos hJu]
          · simp only [if_neg hJu, zero_mul, sum_const_zero]
        rw [hswap1]
        simp_rw [← phi_eq hinj _ (u - x) k, sum_mul]
        -- Re-index `(A, I) ↔ (B, I)` via `B = A + ind I` (so `A = B - ind I`)
        have hreidx :
            (∑ A ∈ wordsFinset (ℓ + 1) (e - vecSum x - k),
              ∑ I ∈ (univ : Finset (Fin (ℓ + 1))).powersetCard k,
                Tvar ^ blockDinv pos₀ A I * L (ℓ + 1) pos₀ (A + ind I) (u - x) *
                  R (ℓ + 1) pos₀ A (v - (vecSum x + k) • unitVec (Fin.last ℓ))) =
            ∑ B ∈ wordsFinset (ℓ + 1) (e - vecSum x),
              L (ℓ + 1) pos₀ B (u - x) *
                ∑ I ∈ ((univ : Finset (Fin (ℓ + 1))).powersetCard k).filter (fun I => ind I ≤ B),
                  Tvar ^ blockDinv pos₀ (B - ind I) I *
                    R (ℓ + 1) pos₀ (B - ind I) (v - (vecSum x + k) • unitVec (Fin.last ℓ)) := by
          simp_rw [mul_sum]
          rw [sum_sigma', sum_sigma']
          refine sum_bij (fun p _ => ⟨p.1 + ind p.2, p.2⟩) (fun p hp => ?_)
            (fun p₁ _ p₂ _ h => ?_) (fun q hq => ?_) (fun p _ => ?_)
          · simp only [mem_sigma, mem_wordsFinset, mem_powersetCard, subset_univ, true_and,
              mem_filter] at hp ⊢
            exact ⟨by rw [vecSum_add, vecSum_ind, hp.1, hp.2]; omega, hp.2, fun i => by simp⟩
          · have hI : p₁.2 = p₂.2 := congrArg Sigma.snd h
            have hB : p₁.1 + ind p₁.2 = p₂.1 + ind p₂.2 := congrArg Sigma.fst h
            have hA : p₁.1 = p₂.1 := by
              ext i; have := congrFun hB i; rw [hI] at this; simp at this; omega
            exact Sigma.ext hA (heq_of_eq hI)
          · simp only [mem_sigma, mem_wordsFinset, mem_filter, mem_powersetCard, subset_univ,
              true_and] at hq
            rcases hq with ⟨hBsum, hIk, hIB⟩
            have hsub := vecSum_sub hIB; rw [vecSum_ind, hIk, hBsum] at hsub
            refine ⟨⟨q.1 - ind q.2, q.2⟩, ?_, ?_⟩
            · simp only [mem_sigma, mem_wordsFinset, mem_powersetCard, subset_univ, true_and]
              exact ⟨by omega, hIk⟩
            · refine Sigma.ext ?_ HEq.rfl
              ext i; exact Nat.sub_add_cancel (hIB i)
          · have hsub : p.1 + ind p.2 - ind p.2 = p.1 := by ext i; simp
            rw [hsub]; ring
        rw [hreidx]
        refine sum_congr rfl fun B hB => ?_
        congr 1
        rw [eta_eq hinj B (v - (vecSum x + k) • unitVec (Fin.last ℓ))]
        refine sum_subset (fun I hI => ?_) fun I hI hnot => ?_
        · exact mem_filter.mpr ⟨mem_univ I, (mem_filter.mp hI).2⟩
        · have hIB := (mem_filter.mp hI).2
          have hBsum := mem_wordsFinset.mp hB
          have hIneq : I.card ≠ k := fun hc =>
            hnot (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ I, hc⟩, hIB⟩)
          have hsub1 := vecSum_sub hIB; rw [vecSum_ind, hBsum] at hsub1
          have hsub2 := vecSum_sub_smul_last v (vecSum x + k) hkv
          rw [R_eq_zero_of_sum_ne pos₀ (B - ind I) _ (by omega), mul_zero]
      rw [sum_congr rfl fun k hk => by rw [hinner k hk, mul_sum]]
      rw [sum_comm]
      refine sum_congr rfl fun B _ => ?_
      unfold Rhat
      have hlast_sub : (v - vecSum x • unitVec (Fin.last ℓ)) (Fin.last ℓ) = v (Fin.last ℓ) - vecSum x := by
        rw [sub_smul_last_apply, if_pos rfl]
      rw [hlast_sub, mul_sum]
      refine sum_congr rfl fun k _ => ?_
      have hvec : v - vecSum x • unitVec (Fin.last ℓ) - k • unitVec (Fin.last ℓ) =
          v - (vecSum x + k) • unitVec (Fin.last ℓ) := by
        ext j; by_cases hj : j = Fin.last ℓ
        · subst hj; simp [unitVec]; omega
        · simp [unitVec, hj]
      rw [hvec]; ring
    -- Step 3 & Step 4: Apply `Rhat_eq`, then `eta_eq` + `phi_eq` + IH on `ℓ`, matching `K_succ`!
    rw [hstep2, K_succ u v (hu.trans hv.symm)]
    -- First restrict outer `x` to `x last = u last` (all others vanish since `B last = 0` forces `(u-x) last = 0`)
    have hstep3 :
        (∑ x ∈ (subVecs u).filter (fun x => vecSum x ≤ v (Fin.last ℓ)),
          ∑ B ∈ wordsFinset (ℓ + 1) (e - vecSum x),
            L (ℓ + 1) pos₀ B (u - x) * Rhat ℓ pos₀ B (v - vecSum x • unitVec (Fin.last ℓ))) =
        ∑ x ∈ (subVecs u).filter (fun x => x (Fin.last ℓ) = u (Fin.last ℓ) ∧ vecSum x ≤ v (Fin.last ℓ)),
          (-Tvar) ^ (v (Fin.last ℓ) - vecSum x) *
            ∑ X ∈ wordsFinset ℓ (e - vecSum x),
              L ℓ (dropLast pos₀) X (dropLast (u - x)) * Rtilde ℓ (dropLast pos₀) X (dropLast v) := by
      have hsub_x : (subVecs u).filter (fun x => x (Fin.last ℓ) = u (Fin.last ℓ) ∧ vecSum x ≤ v (Fin.last ℓ)) ⊆
          (subVecs u).filter (fun x => vecSum x ≤ v (Fin.last ℓ)) := by
        intro x hx; simp only [mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.2⟩
      symm
      rw [← sum_subset hsub_x]
      · refine sum_congr rfl fun x hx => ?_
        rcases (mem_filter.mp hx).2 with ⟨hxl, hxv⟩
        have hsum_vx : vecSum (v - vecSum x • unitVec (Fin.last ℓ)) = e - vecSum x := by
          have := vecSum_sub_smul_last v (vecSum x) hxv; omega
        have hdrop_vx : dropLast (v - vecSum x • unitVec (Fin.last ℓ)) = dropLast v := by
          ext j; simp [dropLast, sub_smul_last_apply, (Fin.castSucc_lt_last j).ne]
        have hlast_vx : (v - vecSum x • unitVec (Fin.last ℓ)) (Fin.last ℓ) = v (Fin.last ℓ) - vecSum x := by
          rw [sub_smul_last_apply, if_pos rfl]
        have hux0 : (u - x) (Fin.last ℓ) = 0 := by simp [hxl]
        -- Restrict `B` to `B last = 0` via `Rhat_eq`
        have hB_filt :
            (∑ B ∈ wordsFinset (ℓ + 1) (e - vecSum x),
              L (ℓ + 1) pos₀ B (u - x) * Rhat ℓ pos₀ B (v - vecSum x • unitVec (Fin.last ℓ))) =
            ∑ B ∈ (wordsFinset (ℓ + 1) (e - vecSum x)).filter (fun B => B (Fin.last ℓ) = 0),
              (-Tvar) ^ (v (Fin.last ℓ) - vecSum x) *
                (L ℓ (dropLast pos₀) (dropLast B) (dropLast (u - x)) *
                  Rtilde ℓ (dropLast pos₀) (dropLast B) (dropLast v)) := by
          rw [sum_filter]
          refine sum_congr rfl fun B hB => ?_
          have hBsum := mem_wordsFinset.mp hB
          rw [Rhat_eq pos₀ B _ (by omega), hlast_vx, hdrop_vx]
          split_ifs with hBl0
          · rw [L_of_last_zero pos₀ B (u - x) hBl0, if_pos hux0]; ring
          · rw [mul_zero]
        rw [hB_filt, mul_sum]
        symm
        refine sum_bij (fun B _ => dropLast B) (fun B hB => ?_) (fun B₁ hB₁ B₂ hB₂ h => ?_)
          (fun X hX => ?_) (fun _ _ => rfl)
        · simp only [mem_filter, mem_wordsFinset] at hB ⊢
          have := vecSum_succ B; omega
        · simp only [mem_filter] at hB₁ hB₂
          exact vec_ext_last h (hB₁.2.trans hB₂.2.symm)
        · simp only [mem_wordsFinset] at hX
          refine ⟨snocVec X 0, ?_, by ext j; simp [snocVec, dropLast]⟩
          simp only [mem_filter, mem_wordsFinset]
          refine ⟨?_, by simp [snocVec]⟩
          have hds : dropLast (snocVec X 0) = X := by ext j; simp [snocVec, dropLast]
          rw [vecSum_succ, hds]; simp [snocVec, hX]
      · intro x hx hnot
        have hxv := (mem_filter.mp hx).2
        have hxne : x (Fin.last ℓ) ≠ u (Fin.last ℓ) := by
          intro heq; exact hnot (mem_filter.mpr ⟨(mem_filter.mp hx).1, heq, hxv⟩)
        have hsum_vx : vecSum (v - vecSum x • unitVec (Fin.last ℓ)) = e - vecSum x := by
          have := vecSum_sub_smul_last v (vecSum x) hxv; omega
        refine sum_eq_zero fun B hB => ?_
        have hBsum := mem_wordsFinset.mp hB
        rw [Rhat_eq pos₀ B _ (by omega)]
        split_ifs with hBl0
        · have hxle : x (Fin.last ℓ) ≤ u (Fin.last ℓ) := (mem_subVecs.mp (mem_filter.mp hx).1) (Fin.last ℓ)
          have huxne : (u - x) (Fin.last ℓ) ≠ 0 := by simp; omega
          rw [L_of_last_zero pos₀ B (u - x) hBl0, if_neg huxne, zero_mul]
        · rw [mul_zero]
    rw [hstep3]
    -- Restrict RHS outer sum to `vecSum x ≤ v last` (when `v last < vecSum x`, inner `J`-filter is empty!)
    have hRHS_filt :
        (∑ x ∈ (subVecs u).filter (fun x => x (Fin.last ℓ) = u (Fin.last ℓ)),
          ∑ J ∈ (univ : Finset (Finset (Fin ℓ))).filter
              (fun J => dropLast x + ind J ≤ dropLast u ∧ vecSum x + J.card = v (Fin.last ℓ)),
            (-Tvar) ^ J.card * K ℓ (dropLast u - dropLast x - ind J) (dropLast v)) =
        ∑ x ∈ (subVecs u).filter (fun x => x (Fin.last ℓ) = u (Fin.last ℓ) ∧ vecSum x ≤ v (Fin.last ℓ)),
          ∑ J ∈ (univ : Finset (Finset (Fin ℓ))).filter
              (fun J => dropLast x + ind J ≤ dropLast u ∧ vecSum x + J.card = v (Fin.last ℓ)),
            (-Tvar) ^ J.card * K ℓ (dropLast u - dropLast x - ind J) (dropLast v) := by
      symm
      refine sum_subset (fun x hx => by simp only [mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.1⟩) fun x hx hnot => ?_
      have hxgt : v (Fin.last ℓ) < vecSum x := by
        by_contra hle; push_neg at hle
        exact hnot (mem_filter.mpr ⟨(mem_filter.mp hx).1, (mem_filter.mp hx).2, hle⟩)
      refine sum_eq_zero fun J hJ => ?_
      have := (mem_filter.mp hJ).2.2; omega
    rw [hRHS_filt]
    refine sum_congr rfl fun x hx => ?_
    rcases (mem_filter.mp hx).2 with ⟨hxl, hxv⟩
    have hxle := mem_subVecs.mp (mem_filter.mp hx).1
    let d := v (Fin.last ℓ) - vecSum x
    -- Apply `eta_eq` + `phi_eq` + IH on `ℓ`!
    have hdrop_v_sum : vecSum (dropLast v) = e - v (Fin.last ℓ) := by
      have := vecSum_succ v; omega
    have hstep4 :
        (∑ X ∈ wordsFinset ℓ (e - vecSum x),
          L ℓ (dropLast pos₀) X (dropLast (u - x)) * Rtilde ℓ (dropLast pos₀) X (dropLast v)) =
        ∑ J ∈ (univ : Finset (Fin ℓ)).powersetCard d,
          if ind J ≤ dropLast (u - x) then
            K ℓ (dropLast (u - x) - ind J) (dropLast v)
          else 0 := by
      simp_rw [eta_eq (pos₀_dropLast_inj hinj) _ (dropLast v), mul_sum]
      -- Re-index `(X, I)` (automatically `I.card = d` by `R_eq_zero_of_sum_ne`!) to `(A', I)` with `X = A' + ind I`
      have hreidx4 :
          (∑ X ∈ wordsFinset ℓ (e - vecSum x),
            ∑ I ∈ (univ : Finset (Finset (Fin ℓ))).filter (fun I => ind I ≤ X),
              L ℓ (dropLast pos₀) X (dropLast (u - x)) *
                (Tvar ^ blockDinv (dropLast pos₀) (X - ind I) I *
                  R ℓ (dropLast pos₀) (X - ind I) (dropLast v))) =
          ∑ A' ∈ wordsFinset ℓ (e - v (Fin.last ℓ)),
            (∑ I ∈ (univ : Finset (Fin ℓ)).powersetCard d,
              Tvar ^ blockDinv (dropLast pos₀) A' I * L ℓ (dropLast pos₀) (A' + ind I) (dropLast (u - x))) *
            R ℓ (dropLast pos₀) A' (dropLast v) := by
        -- Restrict `I` on LHS to `I.card = d`
        have hcutI :
            (∑ X ∈ wordsFinset ℓ (e - vecSum x),
              ∑ I ∈ (univ : Finset (Finset (Fin ℓ))).filter (fun I => ind I ≤ X),
                L ℓ (dropLast pos₀) X (dropLast (u - x)) *
                  (Tvar ^ blockDinv (dropLast pos₀) (X - ind I) I *
                    R ℓ (dropLast pos₀) (X - ind I) (dropLast v))) =
            ∑ X ∈ wordsFinset ℓ (e - vecSum x),
              ∑ I ∈ ((univ : Finset (Fin ℓ)).powersetCard d).filter (fun I => ind I ≤ X),
                L ℓ (dropLast pos₀) X (dropLast (u - x)) *
                  (Tvar ^ blockDinv (dropLast pos₀) (X - ind I) I *
                    R ℓ (dropLast pos₀) (X - ind I) (dropLast v)) := by
          refine sum_congr rfl fun X hX => ?_
          have hXsum := mem_wordsFinset.mp hX
          symm
          refine sum_subset (fun I hI => mem_filter.mpr ⟨mem_univ I, (mem_filter.mp hI).2⟩) fun I hI hnot => ?_
          have hIX := (mem_filter.mp hI).2
          have hIne : I.card ≠ d := fun hc =>
            hnot (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ I, hc⟩, hIX⟩)
          have hsub := vecSum_sub hIX; rw [vecSum_ind, hXsum] at hsub
          have hvle : v (Fin.last ℓ) ≤ e := by
            rw [← hv]; exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ _)
          rw [R_eq_zero_of_sum_ne (dropLast pos₀) (X - ind I) (dropLast v) (by omega), mul_zero, mul_zero]
        rw [hcutI]
        simp_rw [sum_mul]
        rw [sum_sigma', sum_sigma']
        refine sum_bij (fun p _ => ⟨p.1 - ind p.2, p.2⟩) (fun p hp => ?_)
          (fun p₁ hp₁ p₂ hp₂ h => ?_) (fun q hq => ?_) (fun p hp => ?_)
        · simp only [mem_sigma, mem_wordsFinset, mem_filter, mem_powersetCard, subset_univ,
            true_and] at hp ⊢
          rcases hp with ⟨hXsum, hId, hIX⟩
          have hsub := vecSum_sub hIX; rw [vecSum_ind, hId, hXsum] at hsub
          have hvle : v (Fin.last ℓ) ≤ e := by
            rw [← hv]; exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ _)
          exact ⟨by omega, hId⟩
        · simp only [mem_sigma, mem_wordsFinset, mem_filter, mem_powersetCard, subset_univ,
            true_and] at hp₁ hp₂
          have hI : p₁.2 = p₂.2 := congrArg Sigma.snd h
          have hA : p₁.1 - ind p₁.2 = p₂.1 - ind p₂.2 := congrArg Sigma.fst h
          have hX : p₁.1 = p₂.1 := by
            ext i
            have h1 : ind p₁.2 i ≤ p₁.1 i := hp₁.2.2 i
            have h2 : ind p₂.2 i ≤ p₂.1 i := hp₂.2.2 i
            have h3 := congrFun hA i
            rw [hI] at h1 h3; simp only [Pi.sub_apply] at h3; omega
          exact Sigma.ext hX (heq_of_eq hI)
        · simp only [mem_sigma, mem_wordsFinset, mem_powersetCard, subset_univ, true_and] at hq
          rcases hq with ⟨hAsum, hId⟩
          have hvle : v (Fin.last ℓ) ≤ e := by
            rw [← hv]; exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ _)
          refine ⟨⟨q.1 + ind q.2, q.2⟩, ?_, ?_⟩
          · simp only [mem_sigma, mem_wordsFinset, mem_filter, mem_powersetCard, subset_univ, true_and]
            exact ⟨by rw [vecSum_add, vecSum_ind, hAsum, hId]; omega, hId, fun i => by simp⟩
          · refine Sigma.ext ?_ HEq.rfl; ext i; simp
        · simp only [mem_sigma, mem_wordsFinset, mem_filter, mem_powersetCard, subset_univ,
            true_and] at hp
          have hadd : p.1 - ind p.2 + ind p.2 = p.1 := by ext i; exact Nat.sub_add_cancel (hp.2.2 i)
          rw [hadd]; ring
      rw [hreidx4]
      simp_rw [phi_eq (pos₀_dropLast_inj hinj) _ (dropLast (u - x)) d, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun J hJ => ?_
      have hJd := (mem_powersetCard.mp hJ).2
      by_cases hJux : ind J ≤ dropLast (u - x)
      · simp only [if_pos hJux]
        have hsub1 := vecSum_sub hJux
        have hsub2 := vecSum_sub hxle
        have hdrop_ux : vecSum (dropLast (u - x)) = e - vecSum x := by
          have := vecSum_succ (u - x); simp [hxl] at this; omega
        rw [vecSum_ind, hJd, hdrop_ux] at hsub1
        have hvle : v (Fin.last ℓ) ≤ e := by
          rw [← hv]; exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ _)
        exact ih (pos₀_dropLast_inj hinj) (dropLast (u - x) - ind J) (dropLast v)
          (by omega) hdrop_v_sum
      · simp only [if_neg hJux, zero_mul, sum_const_zero]
    rw [hstep4, mul_sum]
    have hle_iff : ∀ J : Finset (Fin ℓ), dropLast x + ind J ≤ dropLast u ↔ ind J ≤ dropLast (u - x) := by
      intro J
      constructor <;> intro h j <;>
        (have hj : _ ≤ _ := h j; have hxj : x j.castSucc ≤ u j.castSucc := hxle j.castSucc;
         simp only [Pi.add_apply, Pi.sub_apply, dropLast_apply] at hj ⊢; omega)
    have hfilt_eq :
        (univ : Finset (Finset (Fin ℓ))).filter
          (fun J => dropLast x + ind J ≤ dropLast u ∧ vecSum x + J.card = v (Fin.last ℓ)) =
        ((univ : Finset (Fin ℓ)).powersetCard d).filter (fun J => ind J ≤ dropLast (u - x)) := by
      ext J
      simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ, hle_iff]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, by omega⟩
    rw [hfilt_eq, sum_filter]
    refine sum_congr rfl fun J hJ => ?_
    have hJd := (mem_powersetCard.mp hJ).2
    split_ifs with hJux
    · have hsub_eq : dropLast u - dropLast x - ind J = dropLast (u - x) - ind J := rfl
      rw [hJd, hsub_eq]
    · rw [mul_zero]

/-! ## Module M5: Inversion $\beta$ (`beta_eq`) and Dual Orthogonality $\psi$ (`psi_eq`) -/

/-- **Module M5a (`wT_conv_wK`)**: Single-cell convolution `∑_{a+b=N} wT a * wK b = δ_{N,0}`. -/
theorem wT_conv_wK (N : ℕ) :
    (∑ a ∈ range (N + 1), wT a * wK (N - a)) = if N = 0 then 1 else 0 := by
  cases N with
  | zero => simp [wT, wK]
  | succ m =>
    rw [if_neg (Nat.succ_ne_zero m)]
    induction m with
    | zero =>
      simp [sum_range_succ, wT, wK]
    | succ m ih =>
      rw [sum_range_succ]
      have hsplit : (∑ a ∈ range (m + 2), wT a * wK (m + 2 - a)) =
          (∑ a ∈ range (m + 1), wT a * wK (m + 1 - a)) + wT (m + 1) * wK 1 := by
        rw [sum_range_succ]
        congr 1
        · refine sum_congr rfl fun a ha => ?_
          have hlt := mem_range.mp ha
          have h1 : m + 2 - a ≠ 0 := by omega
          have h2 : m + 1 - a ≠ 0 := by omega
          simp [wK, h1, h2]
        · congr 2; omega
      have hih_split : (∑ a ∈ range (m + 1), wT a * wK (m + 1 - a)) = - wT (m + 1) * wK 0 := by
        rw [sum_range_succ, Nat.sub_self] at ih
        linear_combination ih
      rw [hsplit, hih_split]
      simp [wT, wK, pow_succ]
      ring

/-- Helper: valid `(a, b)` pair for `∑_w T u w * K w v`. -/
private def isTKPair {ℓ : ℕ} (u v : Vec ℓ)
    (p : (Fin ℓ → Fin ℓ → ℕ) × (Fin ℓ → Fin ℓ → ℕ)) : Prop :=
  (∀ i j, j ≤ i → p.1 i j = 0) ∧
  (∀ i j, j < i → p.2 i j = 0) ∧
  (∀ j, ∑ i : Fin ℓ, p.2 i j = v j) ∧
  (∀ i, (∑ j : Fin ℓ, p.2 i j) + (∑ j : Fin ℓ, p.1 i j) = u i + ∑ k : Fin ℓ, p.1 k i)

private instance instDecidableIsTKPair {ℓ : ℕ} (u v : Vec ℓ)
    (p : (Fin ℓ → Fin ℓ → ℕ) × (Fin ℓ → Fin ℓ → ℕ)) : Decidable (isTKPair u v p) := by
  unfold isTKPair; infer_instance

private noncomputable def tkWeight {ℓ : ℕ}
    (p : (Fin ℓ → Fin ℓ → ℕ) × (Fin ℓ → Fin ℓ → ℕ)) : Poly :=
  (∏ i : Fin ℓ, ∏ j : Fin ℓ, if i < j then wT (p.1 i j) else 1) *
    (∏ i : Fin ℓ, ∏ j : Fin ℓ, if i < j then wK (p.2 i j) else 1)

private def utCode {ℓ : ℕ} (q : Fin ℓ × Fin ℓ) : ℕ := q.1.val * ℓ + q.2.val

private lemma utCode_injective {ℓ : ℕ} : Function.Injective (@utCode ℓ) := by
  intro q₁ q₂ h
  unfold utCode at h
  have h1 : q₁.1.val = q₂.1.val := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmul : (q₁.1.val + 1) * ℓ ≤ q₂.1.val * ℓ := Nat.mul_le_mul_right ℓ hlt
      rw [add_mul, one_mul] at hmul
      have := q₁.2.isLt; omega
    · have hmul : (q₂.1.val + 1) * ℓ ≤ q₁.1.val * ℓ := Nat.mul_le_mul_right ℓ hgt
      rw [add_mul, one_mul] at hmul
      have := q₂.2.isLt; omega
  have h2 : q₁.2.val = q₂.2.val := by rw [h1] at h; omega
  exact Prod.ext (Fin.ext h1) (Fin.ext h2)

private def setMat {ℓ : ℕ} (M : Fin ℓ → Fin ℓ → ℕ) (i₀ j₀ : Fin ℓ) (val : ℕ) :
    Fin ℓ → Fin ℓ → ℕ :=
  fun i j => if i = i₀ ∧ j = j₀ then val else M i j

private lemma setMat_self {ℓ : ℕ} (M : Fin ℓ → Fin ℓ → ℕ) (i₀ j₀ : Fin ℓ) (val : ℕ) :
    setMat M i₀ j₀ val i₀ j₀ = val := by simp [setMat]

private lemma setMat_of_ne {ℓ : ℕ} (M : Fin ℓ → Fin ℓ → ℕ) {i₀ j₀ i j : Fin ℓ}
    (hne : ¬ (i = i₀ ∧ j = j₀)) (val : ℕ) :
    setMat M i₀ j₀ val i j = M i j := by simp [setMat, hne]

private lemma setMat_setMat_same {ℓ : ℕ} (M : Fin ℓ → Fin ℓ → ℕ) (i₀ j₀ : Fin ℓ) (v₁ v₂ : ℕ) :
    setMat (setMat M i₀ j₀ v₁) i₀ j₀ v₂ = setMat M i₀ j₀ v₂ := by
  funext i j; by_cases h : i = i₀ ∧ j = j₀ <;> simp [setMat, h]

private lemma setMat_setMat_comm {ℓ : ℕ} (M : Fin ℓ → Fin ℓ → ℕ) {i₁ j₁ i₂ j₂ : Fin ℓ}
    (hne : ¬ (i₁ = i₂ ∧ j₁ = j₂)) (v₁ v₂ : ℕ) :
    setMat (setMat M i₁ j₁ v₁) i₂ j₂ v₂ = setMat (setMat M i₂ j₂ v₂) i₁ j₁ v₁ := by
  funext i j
  by_cases h1 : i = i₁ ∧ j = j₁ <;> by_cases h2 : i = i₂ ∧ j = j₂
  · exact absurd ⟨h1.1.symm.trans h2.1, h1.2.symm.trans h2.2⟩ hne
  · rcases h1 with ⟨rfl, rfl⟩; simp [setMat, h2]
  · rcases h2 with ⟨rfl, rfl⟩; simp [setMat, h1]
  · simp [setMat, h1, h2]

private lemma sum_row_setMat {ℓ : ℕ} (M : Fin ℓ → Fin ℓ → ℕ) (i₀ j₀ i : Fin ℓ) (val : ℕ) :
    (∑ j : Fin ℓ, setMat M i₀ j₀ val i j) + (if i = i₀ then M i₀ j₀ else 0) =
      (∑ j : Fin ℓ, M i j) + (if i = i₀ then val else 0) := by
  by_cases hi : i = i₀
  · subst hi
    rw [if_pos rfl, if_pos rfl]
    rw [← add_sum_erase _ _ (mem_univ j₀), ← add_sum_erase _ (M i) (mem_univ j₀)]
    have hrest : (∑ j ∈ univ.erase j₀, setMat M i j₀ val i j) = ∑ j ∈ univ.erase j₀, M i j :=
      sum_congr rfl fun j hj => setMat_of_ne M (fun h => (mem_erase.mp hj).1 h.2) val
    rw [setMat_self, hrest]; omega
  · rw [if_neg hi, if_neg hi, add_zero, add_zero]
    exact sum_congr rfl fun j _ => setMat_of_ne M (fun h => hi h.1) val

private lemma sum_col_setMat {ℓ : ℕ} (M : Fin ℓ → Fin ℓ → ℕ) (i₀ j₀ j : Fin ℓ) (val : ℕ) :
    (∑ i : Fin ℓ, setMat M i₀ j₀ val i j) + (if j = j₀ then M i₀ j₀ else 0) =
      (∑ i : Fin ℓ, M i j) + (if j = j₀ then val else 0) := by
  by_cases hj : j = j₀
  · subst hj
    rw [if_pos rfl, if_pos rfl]
    rw [← add_sum_erase _ _ (mem_univ i₀), ← add_sum_erase _ (fun i => M i j) (mem_univ i₀)]
    have hrest : (∑ i ∈ univ.erase i₀, setMat M i₀ j val i j) = ∑ i ∈ univ.erase i₀, M i j :=
      sum_congr rfl fun i hi => setMat_of_ne M (fun h => (mem_erase.mp hi).1 h.1) val
    rw [setMat_self, hrest]; omega
  · rw [if_neg hj, if_neg hj, add_zero, add_zero]
    exact sum_congr rfl fun i _ => setMat_of_ne M (fun h => hj h.2) val

private def isMaxActive {ℓ : ℕ} (p : (Fin ℓ → Fin ℓ → ℕ) × (Fin ℓ → Fin ℓ → ℕ))
    (q₀ : Fin ℓ × Fin ℓ) : Prop :=
  q₀.1 < q₀.2 ∧ 0 < p.1 q₀.1 q₀.2 + p.2 q₀.1 q₀.2 ∧
  ∀ q : Fin ℓ × Fin ℓ, q.1 < q.2 → 0 < p.1 q.1 q.2 + p.2 q.1 q.2 → utCode q ≤ utCode q₀

private instance instDecidableIsMaxActive {ℓ : ℕ}
    (p : (Fin ℓ → Fin ℓ → ℕ) × (Fin ℓ → Fin ℓ → ℕ)) (q₀ : Fin ℓ × Fin ℓ) :
    Decidable (isMaxActive p q₀) := by unfold isMaxActive; infer_instance

/-- **Module M5b (`beta_eq`)**: `T * K = 1` on `wordsFinset ℓ e`. -/
theorem beta_eq {ℓ e : ℕ} (u v : Vec ℓ) (hu : vecSum u = e) (hv : vecSum v = e) :
    (∑ w ∈ wordsFinset ℓ e, T ℓ u w * K ℓ w v) = if u = v then 1 else 0 := by
  -- Step 1: Rewrite LHS as a single sum over `isTKPair u v` in `boundedMats ℓ e ×ˢ boundedMats ℓ e`
  let Pset := (boundedMats ℓ e ×ˢ boundedMats ℓ e).filter (isTKPair u v)
  have hLHS : (∑ w ∈ wordsFinset ℓ e, T ℓ u w * K ℓ w v) = ∑ p ∈ Pset, tkWeight p := by
    unfold T K
    simp_rw [sum_mul, mul_sum, hu]
    have hsigma :
        (∑ w ∈ wordsFinset ℓ e,
          ∑ a ∈ (boundedMats ℓ e).filter (isTMat u w),
            ∑ b ∈ (boundedMats ℓ (vecSum w)).filter (isKMat w v),
              (∏ i : Fin ℓ, ∏ j : Fin ℓ, if i < j then wT (a i j) else 1) *
                (∏ i : Fin ℓ, ∏ j : Fin ℓ, if i < j then wK (b i j) else 1)) =
        ∑ p ∈ Pset, tkWeight p := by
      have hconv : ∀ w ∈ wordsFinset ℓ e,
          (∑ a ∈ (boundedMats ℓ e).filter (isTMat u w),
            ∑ b ∈ (boundedMats ℓ (vecSum w)).filter (isKMat w v), tkWeight (a, b)) =
          ∑ p ∈ Pset.filter (fun p => (fun i => ∑ j : Fin ℓ, p.2 i j) = w), tkWeight p := by
        intro w hw
        have hwsum := mem_wordsFinset.mp hw
        rw [hwsum, ← sum_product]
        refine sum_bij (fun p _ => p) (fun p hp => ?_) (fun _ _ _ _ h => h) (fun p hp => ?_)
          (fun _ _ => rfl)
        · simp only [mem_product, mem_filter, mem_boundedMats, Pset] at hp ⊢
          rcases hp with ⟨⟨haB, haT⟩, ⟨hbB, hbK⟩⟩
          refine ⟨⟨⟨haB, hbB⟩, haT.1, hbK.1, hbK.2.2, fun i => ?_⟩, funext hbK.2.1⟩
          rw [hbK.2.1 i]; exact haT.2 i
        · simp only [mem_filter, mem_product, mem_boundedMats, Pset] at hp ⊢
          rcases hp with ⟨⟨⟨haB, hbB⟩, ha1, hb1, hbcol, hbal⟩, hrow⟩
          have hrow' : ∀ i, ∑ j : Fin ℓ, p.2 i j = w i := congrFun hrow
          refine ⟨p, ⟨⟨haB, ha1, fun i => ?_⟩, ⟨hbB, hb1, hrow', hbcol⟩⟩, rfl⟩
          rw [← hrow' i]; exact hbal i
      change (∑ w ∈ wordsFinset ℓ e,
        ∑ a ∈ (boundedMats ℓ e).filter (isTMat u w),
          ∑ b ∈ (boundedMats ℓ (vecSum w)).filter (isKMat w v), tkWeight (a, b)) = _
      rw [sum_congr rfl fun w hw => hconv w hw]
      rw [sum_fiberwise_of_maps_to (g := fun p : (Fin ℓ → Fin ℓ → ℕ) × (Fin ℓ → Fin ℓ → ℕ) => fun i => ∑ j : Fin ℓ, p.2 i j) (t := wordsFinset ℓ e)]
      intro p hp
      rw [mem_wordsFinset]
      have hpK := (mem_filter.mp hp).2
      unfold vecSum
      calc
        (∑ i : Fin ℓ, ∑ j : Fin ℓ, p.2 i j) = ∑ j : Fin ℓ, ∑ i : Fin ℓ, p.2 i j := sum_comm
        _ = ∑ j : Fin ℓ, v j := sum_congr rfl fun j _ => hpK.2.2.1 j
        _ = e := hv
    exact hsigma
  rw [hLHS]
  -- Step 2: Split `Pset` into zero-off-diagonal (`∀ i < j, a i j + b i j = 0`) and active (`∃ i < j, ...`)
  let isZeroOff (p : (Fin ℓ → Fin ℓ → ℕ) × (Fin ℓ → Fin ℓ → ℕ)) : Prop :=
    ∀ i j : Fin ℓ, i < j → p.1 i j + p.2 i j = 0
  rw [← sum_filter_add_sum_filter_not Pset isZeroOff]
  have hzero_part : (∑ p ∈ Pset.filter isZeroOff, tkWeight p) = if u = v then 1 else 0 := by
    by_cases huv : u = v
    · subst huv
      rw [if_pos rfl]
      let p0 : (Fin ℓ → Fin ℓ → ℕ) × (Fin ℓ → Fin ℓ → ℕ) :=
        (fun _ _ => 0, fun i j => if i = j then u i else 0)
      have hsing : Pset.filter isZeroOff = {p0} := by
        ext p
        simp only [mem_filter, Pset, mem_product, mem_boundedMats, mem_singleton]
        constructor
        · rintro ⟨⟨_, ha1, hb1, hbcol, hbal⟩, hzo⟩
          apply Prod.ext
          · funext i j
            rw [show p0.1 i j = 0 from rfl]
            by_cases hij : i < j
            · have := hzo i j hij; omega
            · exact ha1 i j (not_lt.mp hij)
          · funext i j
            by_cases hij : i = j
            · subst hij
              rw [show p0.2 i i = u i by simp [p0]]
              have hc := hbcol i
              rw [← add_sum_erase _ (fun r => p.2 r i) (mem_univ i)] at hc
              have hrest : ∑ r ∈ univ.erase i, p.2 r i = 0 := by
                refine sum_eq_zero fun r hr => ?_
                rcases lt_or_gt_of_ne (mem_erase.mp hr).1 with hlt | hgt
                · have := hzo r i hlt; omega
                · exact hb1 r i hgt
              omega
            · rw [show p0.2 i j = 0 by simp [p0, hij]]
              rcases lt_or_gt_of_ne hij with hlt | hgt
              · have := hzo i j hlt; omega
              · exact hb1 i j hgt
        · rintro rfl
          refine ⟨⟨⟨fun _ _ => Nat.zero_le _, fun i j => ?_⟩, fun _ _ _ => rfl, ?_, ?_, ?_⟩,
            fun i j hij => by simp [p0, hij.ne]⟩
          · by_cases hij : i = j
            · subst hij; simp [p0]; rw [← hu]; exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
            · simp [p0, hij]
          · intro i j hij; simp [p0, hij.ne']
          · intro j; simp [p0]
          · intro i; simp [p0]
      rw [hsing, sum_singleton]
      unfold tkWeight
      have h1 : ∀ i j : Fin ℓ, (if i < j then wT (p0.1 i j) else 1) = 1 := fun i j => by
        split_ifs <;> simp [p0, wT]
      have h2 : ∀ i j : Fin ℓ, (if i < j then wK (p0.2 i j) else 1) = 1 := fun i j => by
        split_ifs with hij
        · simp [p0, hij.ne, wK]
        · rfl
      simp [h1, h2]
    · rw [if_neg huv]
      refine sum_eq_zero fun p hp => ?_
      exfalso; apply huv
      rcases mem_filter.mp hp with ⟨hpP, hzo⟩
      rcases (mem_filter.mp hpP).2 with ⟨ha1, hb1, hbcol, hbal⟩
      ext i
      have ha0 : ∀ r c : Fin ℓ, p.1 r c = 0 := fun r c => by
        by_cases h : r < c
        · have := hzo r c h; omega
        · exact ha1 r c (not_lt.mp h)
      have hboff : ∀ r c : Fin ℓ, r ≠ c → p.2 r c = 0 := fun r c hne => by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := hzo r c hlt; omega
        · exact hb1 r c hgt
      have hr : ∑ j : Fin ℓ, p.2 i j = p.2 i i :=
        sum_eq_single i (fun j _ hne => hboff i j hne.symm) (fun h => absurd (mem_univ i) h)
      have hc : ∑ r : Fin ℓ, p.2 r i = p.2 i i :=
        sum_eq_single i (fun r _ hne => hboff r i hne) (fun h => absurd (mem_univ i) h)
      have h1 := hbal i; have h2 := hbcol i
      simp [ha0, hr] at h1; rw [hc] at h2; omega
  -- Step 3: Prove the active part sums to 0 by partitioning by `(q₀, N, a₀, b₀)`
  have hactive_part : (∑ p ∈ Pset.filter (fun p => ¬ isZeroOff p), tkWeight p) = 0 := by
    classical
    let UT := (univ : Finset (Fin ℓ × Fin ℓ)).filter (fun q => q.1 < q.2)
    -- Every `p` with `¬ isZeroOff p` has a UNIQUE `q₀ ∈ UT` satisfying `isMaxActive p q₀`
    have hexists_max : ∀ p ∈ Pset.filter (fun p => ¬ isZeroOff p), ∃! q₀ ∈ UT, isMaxActive p q₀ := by
      intro p hp
      have hnot := (mem_filter.mp hp).2
      have hne : (UT.filter fun q => 0 < p.1 q.1 q.2 + p.2 q.1 q.2).Nonempty := by
        by_contra hemp
        rw [not_nonempty_iff_eq_empty] at hemp
        apply hnot; intro i j hij
        by_contra hpos
        have hmem : (i, j) ∈ UT.filter (fun q => 0 < p.1 q.1 q.2 + p.2 q.1 q.2) := by
          simp only [UT, mem_filter, mem_univ, true_and]; exact ⟨hij, by omega⟩
        rw [hemp] at hmem; exact notMem_empty _ hmem
      obtain ⟨q₀, hq₀mem, hq₀max⟩ := exists_max_image _ utCode hne
      simp only [UT, mem_filter, mem_univ, true_and] at hq₀mem
      refine ⟨q₀, ⟨by simp [UT, hq₀mem.1], hq₀mem.1, hq₀mem.2, fun q hlt hpos =>
        hq₀max q (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hlt⟩, hpos⟩)⟩, fun q₁ ⟨_, h1⟩ => ?_⟩
      apply utCode_injective
      exact le_antisymm (hq₀max q₁ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h1.1⟩, h1.2.1⟩))
        (h1.2.2 q₀ hq₀mem.1 hq₀mem.2)
    have hsplit_q :
        (∑ p ∈ Pset.filter (fun p => ¬ isZeroOff p), tkWeight p) =
        ∑ q₀ ∈ UT, ∑ p ∈ Pset.filter (fun p => isMaxActive p q₀), tkWeight p := by
      have hsub : ∀ q₀ ∈ UT, Pset.filter (fun p => isMaxActive p q₀) ⊆
          Pset.filter (fun p => ¬ isZeroOff p) := by
        intro q₀ _ p hp
        rcases mem_filter.mp hp with ⟨hpP, hmax⟩
        refine mem_filter.mpr ⟨hpP, fun hzo => ?_⟩
        have hpos := hmax.2.1
        have := hzo q₀.1 q₀.2 hmax.1; omega
      rw [← sum_biUnion]
      · congr 1; ext p
        simp only [mem_biUnion]
        constructor
        · intro hp
          rcases hexists_max p hp with ⟨q₀, ⟨hq₀UT, hmax⟩, _⟩
          exact ⟨q₀, hq₀UT, mem_filter.mpr ⟨(mem_filter.mp hp).1, hmax⟩⟩
        · rintro ⟨q₀, hq₀UT, hp⟩; exact hsub q₀ hq₀UT hp
      · intro q₁ hq₁ q₂ hq₂ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        have hpA : p ∈ Pset.filter (fun p => ¬ isZeroOff p) := hsub q₁ (mem_coe.mp hq₁) hp1
        rcases hexists_max p hpA with ⟨q₀, _, huniq⟩
        have e1 := huniq q₁ ⟨mem_coe.mp hq₁, (mem_filter.mp hp1).2⟩
        have e2 := huniq q₂ ⟨mem_coe.mp hq₂, (mem_filter.mp hp2).2⟩
        exact hne (e1.trans e2.symm)
    rw [hsplit_q]
    refine sum_eq_zero fun q₀ hq₀ => ?_
    let i₀ := q₀.1; let j₀ := q₀.2
    have hij₀ : i₀ < j₀ := (mem_filter.mp hq₀).2
    -- Group `Pset.filter (isMaxActive · q₀)` by key `(N, a₀, b₀)` where
    -- `N = a i₀ j₀ + b i₀ j₀`, `a₀ = setMat a i₀ j₀ 0`, `b₀ = setMat (setMat b i₀ j₀ 0) j₀ j₀ 0`
    let key (p : (Fin ℓ → Fin ℓ → ℕ) × (Fin ℓ → Fin ℓ → ℕ)) :=
      (p.1 i₀ j₀ + p.2 i₀ j₀, setMat p.1 i₀ j₀ 0, setMat (setMat p.2 i₀ j₀ 0) j₀ j₀ 0)
    let Q := Pset.filter (fun p => isMaxActive p q₀)
    rw [← sum_fiberwise_of_maps_to (g := key) (t := Q.image key) (fun p hp => mem_image_of_mem key hp)]
    refine sum_eq_zero fun k hk => ?_
    rcases mem_image.mp hk with ⟨p_star, hp_star, hk_eq⟩
    rcases mem_filter.mp hp_star with ⟨hp_star_P, hmax_star⟩
    rcases mem_filter.mp hp_star_P with ⟨hp_star_B, ha1, hb1, hbcol, hbal⟩
    let N := p_star.1 i₀ j₀ + p_star.2 i₀ j₀
    let a₀ := setMat p_star.1 i₀ j₀ 0
    let b₀ := setMat (setMat p_star.2 i₀ j₀ 0) j₀ j₀ 0
    have hNpos : 0 < N := hmax_star.2.1
    -- Key fact: row `j₀` of BOTH `p_star.1` and `p_star.2` is 0 beyond the diagonal!
    have hrow_j0 : ∀ m : Fin ℓ, j₀ < m → p_star.1 j₀ m = 0 ∧ p_star.2 j₀ m = 0 := by
      intro m hm
      by_contra hpos
      have hgt : 0 < p_star.1 j₀ m + p_star.2 j₀ m := by omega
      have hle := hmax_star.2.2 (j₀, m) hm hgt
      change j₀.val * ℓ + m.val ≤ i₀.val * ℓ + j₀.val at hle
      have h1 : (i₀.val + 1) * ℓ ≤ j₀.val * ℓ := Nat.mul_le_mul_right ℓ hij₀
      rw [add_mul, one_mul] at h1
      have h2 := j₀.isLt
      omega
    -- Therefore `p_star.2 j₀ j₀ = u j₀ + ∑ r, p_star.1 r j₀`
    have hdiag_star : p_star.2 j₀ j₀ = u j₀ + ∑ r : Fin ℓ, p_star.1 r j₀ := by
      have hb_j := hbal j₀
      have h1 : ∑ m : Fin ℓ, p_star.1 j₀ m = 0 := sum_eq_zero fun m _ => by
        by_cases hm : j₀ < m
        · exact (hrow_j0 m hm).1
        · exact ha1 j₀ m (not_lt.mp hm)
      have h2 : ∑ m : Fin ℓ, p_star.2 j₀ m = p_star.2 j₀ j₀ := sum_eq_single j₀ (fun m _ hne => by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hb1 j₀ m hlt
        · exact (hrow_j0 m hgt).2) (fun h => absurd (mem_univ j₀) h)
      omega
    -- Construct the `N + 1` elements of the fiber: `mk s` for `s ∈ range (N + 1)`
    let mk (s : ℕ) : (Fin ℓ → Fin ℓ → ℕ) × (Fin ℓ → Fin ℓ → ℕ) :=
      let a_s := setMat a₀ i₀ j₀ s
      let diag_s := u j₀ + ∑ r : Fin ℓ, a_s r j₀
      (a_s, setMat (setMat b₀ i₀ j₀ (N - s)) j₀ j₀ diag_s)
    -- Helper: `a_s` differs from `p_star.1` ONLY at `(i₀, j₀)`
    have ha_eq_mk : ∀ s, (mk s).1 = setMat p_star.1 i₀ j₀ s := fun s => by
      simp only [mk, a₀, setMat_setMat_same]
    have hb_eq_mk : ∀ s, (mk s).2 =
        setMat (setMat p_star.2 i₀ j₀ (N - s)) j₀ j₀ (u j₀ + ∑ r : Fin ℓ, (mk s).1 r j₀) := fun s => by
      simp only [mk, b₀]
      have hne_ij : ¬ (i₀ = j₀ ∧ j₀ = j₀) := fun h => hij₀.ne h.1
      rw [← setMat_setMat_comm (setMat p_star.2 i₀ j₀ 0) hne_ij (N-s) 0]
      simp only [setMat_setMat_same]
    -- Show `s ↦ mk s` bijects `range (N + 1)` onto `Q.filter (fun p => key p = k)`
    have hbij : (∑ p ∈ Q.filter (fun p => key p = k), tkWeight p) =
        ∑ s ∈ range (N + 1), tkWeight (mk s) := by
      symm
      refine sum_bij (fun s _ => mk s) (fun s hs => ?_) (fun s₁ _ s₂ _ h => ?_)
        (fun p hp => ?_) (fun _ _ => rfl)
      · have hsle : s ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hs)
        have ha_s := ha_eq_mk s
        have hb_s := hb_eq_mk s
        have hcol_a : ∀ j, (∑ r : Fin ℓ, (mk s).1 r j) + (if j = j₀ then p_star.1 i₀ j₀ else 0) =
            (∑ r : Fin ℓ, p_star.1 r j) + (if j = j₀ then s else 0) := by
          intro j; rw [ha_s]; exact sum_col_setMat p_star.1 i₀ j₀ j s
        have hrow_a : ∀ i, (∑ j : Fin ℓ, (mk s).1 i j) + (if i = i₀ then p_star.1 i₀ j₀ else 0) =
            (∑ j : Fin ℓ, p_star.1 i j) + (if i = i₀ then s else 0) := by
          intro i; rw [ha_s]; exact sum_row_setMat p_star.1 i₀ j₀ i s
        have hdiag_diff : (u j₀ + ∑ r : Fin ℓ, (mk s).1 r j₀) + p_star.1 i₀ j₀ =
            p_star.2 j₀ j₀ + s := by
          have hc := hcol_a j₀; rw [if_pos rfl, if_pos rfl] at hc; omega
        have hne_ij : ¬ (j₀ = i₀ ∧ j₀ = j₀) := fun h => hij₀.ne' h.1
        have hb_col : ∀ j, ∑ i : Fin ℓ, (mk s).2 i j = v j := by
          intro j
          rw [hb_s]
          have h1 := sum_col_setMat (setMat p_star.2 i₀ j₀ (N - s)) j₀ j₀ j (u j₀ + ∑ r : Fin ℓ, (mk s).1 r j₀)
          have h2 := sum_col_setMat p_star.2 i₀ j₀ j (N - s)
          rw [setMat_of_ne p_star.2 hne_ij] at h1
          have hcv := hbcol j
          by_cases hj : j = j₀
          · subst hj; simp only [↓reduceIte] at h1 h2; omega
          · simp only [if_neg hj, add_zero] at h1 h2; omega
        have hb_row : ∀ i, (∑ j : Fin ℓ, (mk s).2 i j) + (∑ j : Fin ℓ, (mk s).1 i j) =
            u i + ∑ r : Fin ℓ, (mk s).1 r i := by
          intro i
          rw [hb_s]
          have h1 := sum_row_setMat (setMat p_star.2 i₀ j₀ (N - s)) j₀ j₀ i (u j₀ + ∑ r : Fin ℓ, (mk s).1 r j₀)
          have h2 := sum_row_setMat p_star.2 i₀ j₀ i (N - s)
          rw [setMat_of_ne p_star.2 hne_ij] at h1
          have hbi := hbal i
          have hra := hrow_a i
          have hca := hcol_a i
          by_cases hi1 : i = i₀ <;> by_cases hi2 : i = j₀
          · exact absurd (hi1.symm.trans hi2) hij₀.ne
          · subst hi1; simp only [↓reduceIte, if_neg hi2, add_zero] at h1 h2 hra hca; omega
          · subst hi2; simp only [↓reduceIte, if_neg hi1, add_zero] at h1 h2 hra hca; omega
          · simp only [if_neg hi1, if_neg hi2, add_zero] at h1 h2 hra hca; omega
        have hTK : isTKPair u v (mk s) := by
          refine ⟨fun i j hij => ?_, fun i j hij => ?_, hb_col, hb_row⟩
          · rw [ha_s, setMat_of_ne p_star.1 (by rintro ⟨rfl, rfl⟩; exact not_lt.mpr hij hij₀)]
            exact ha1 i j hij
          · rw [hb_s]
            rw [setMat_of_ne _ (fun h => hij.ne (h.2.trans h.1.symm))]
            rw [setMat_of_ne _ (by rintro ⟨rfl, rfl⟩; exact not_lt.mpr hij.le hij₀)]
            exact hb1 i j hij
        have hBnd : mk s ∈ boundedMats ℓ e ×ˢ boundedMats ℓ e := by
          rw [mem_product, mem_boundedMats, mem_boundedMats]
          have hbounds_b : ∀ i j, (mk s).2 i j ≤ e := by
            intro i j
            have h1 : (mk s).2 i j ≤ ∑ r : Fin ℓ, (mk s).2 r j :=
              single_le_sum (f := fun r => (mk s).2 r j) (fun _ _ => Nat.zero_le _) (mem_univ i)
            have h2 : v j ≤ e := by rw [← hv]; exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ j)
            rw [hb_col j] at h1; exact h1.trans h2
          have hbounds_a : ∀ i j, (mk s).1 i j ≤ e := by
            intro i j
            have haT : isTMat u (fun i => ∑ j : Fin ℓ, (mk s).2 i j) (mk s).1 := ⟨hTK.1, hTK.2.2.2⟩
            rw [← hu]; exact isTMat_bound haT i j
          exact ⟨hbounds_a, hbounds_b⟩
        have hMax : isMaxActive (mk s) q₀ := by
          refine ⟨hij₀, ?_, fun q hqlt hqpos => ?_⟩
          · rw [ha_s, hb_s, setMat_self, setMat_of_ne _ (fun h => hij₀.ne h.1), setMat_self]; omega
          · by_cases hqq : q = q₀
            · rw [hqq]
            · have hne1 : ¬ (q.1 = i₀ ∧ q.2 = j₀) := fun h => hqq (Prod.ext h.1 h.2)
              have hne2 : ¬ (q.1 = j₀ ∧ q.2 = j₀) := fun h => hqlt.ne (h.1.trans h.2.symm)
              rw [ha_s, hb_s, setMat_of_ne _ hne1, setMat_of_ne _ hne2, setMat_of_ne _ hne1] at hqpos
              exact hmax_star.2.2 q hqlt hqpos
        have hKey : key (mk s) = k := by
          rw [← hk_eq]
          simp only [key, Prod.mk.injEq]
          refine ⟨?_, ?_, ?_⟩
          · rw [ha_s, hb_s, setMat_self, setMat_of_ne _ (fun h => hij₀.ne h.1), setMat_self]; omega
          · rw [ha_s, setMat_setMat_same]
          · rw [hb_s]
            have hne_ji : ¬ (i₀ = j₀ ∧ j₀ = j₀) := fun h => hij₀.ne h.1
            rw [setMat_setMat_comm _ hne_ji, setMat_setMat_same, setMat_setMat_comm _ hne_ji,
              setMat_setMat_same]
            exact setMat_setMat_comm p_star.2 hne_ij 0 0
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hBnd, hTK⟩, hMax⟩, hKey⟩
      · have h1 := congrFun (congrFun (congrArg Prod.fst h) i₀) j₀
        simpa [mk, setMat] using h1
      · rcases mem_filter.mp hp with ⟨hpQ, hpk⟩
        rcases mem_filter.mp hpQ with ⟨hpP, hpMax⟩
        rcases mem_filter.mp hpP with ⟨_, hpa1, hpb1, _, hpbal⟩
        rw [← hk_eq] at hpk
        simp only [key, Prod.mk.injEq] at hpk
        rcases hpk with ⟨hN_eq, ha_er, hb_er⟩
        refine ⟨p.1 i₀ j₀, mem_range.mpr (by omega), ?_⟩
        apply Prod.ext
        · funext i j
          rw [ha_eq_mk]
          by_cases h : i = i₀ ∧ j = j₀
          · rcases h with ⟨rfl, rfl⟩; simp [setMat]
          · have := congrFun (congrFun ha_er i) j
            simpa [setMat, h] using this.symm
        · funext i j
          rw [hb_eq_mk]
          by_cases hj : i = j₀ ∧ j = j₀
          · rcases hj with ⟨rfl, rfl⟩
            rw [setMat_self]
            have hpa_eq : (mk (p.1 i₀ j₀)).1 = p.1 := by
              funext r c; rw [ha_eq_mk]
              by_cases h : r = i₀ ∧ c = j₀
              · rcases h with ⟨rfl, rfl⟩; simp [setMat]
              · have := congrFun (congrFun ha_er r) c; simpa [setMat, h] using this.symm
            rw [hpa_eq]
            have hrow_p : ∀ m : Fin ℓ, j₀ < m → p.1 j₀ m = 0 ∧ p.2 j₀ m = 0 := by
              intro m hm; by_contra hpos
              have hle := hpMax.2.2 (j₀, m) hm (by dsimp only; omega)
              unfold utCode at hle
              have h1 : (i₀.val + 1) * ℓ ≤ j₀.val * ℓ := Nat.mul_le_mul_right ℓ hij₀
              rw [add_mul, one_mul] at h1
              have h2 := j₀.isLt
              dsimp only [i₀, j₀] at hle h1 h2; omega
            have h1 : ∑ m : Fin ℓ, p.1 j₀ m = 0 := sum_eq_zero fun m _ => by
              by_cases hm : j₀ < m
              · exact (hrow_p m hm).1
              · exact hpa1 j₀ m (not_lt.mp hm)
            have h2 : ∑ m : Fin ℓ, p.2 j₀ m = p.2 j₀ j₀ := sum_eq_single j₀ (fun m _ hne => by
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · exact hpb1 j₀ m hlt
              · exact (hrow_p m hgt).2) (fun h => absurd (mem_univ j₀) h)
            have := hpbal j₀; omega
          · rw [setMat_of_ne _ hj]
            by_cases hi : i = i₀ ∧ j = j₀
            · rcases hi with ⟨rfl, rfl⟩; rw [setMat_self]; omega
            · rw [setMat_of_ne _ hi]
              have := congrFun (congrFun hb_er i) j
              simpa [setMat, hj, hi] using this.symm
    -- Factor out the unchanged weight and apply `wT_conv_wK N`!
    let baseW : Poly :=
      (∏ i : Fin ℓ, ∏ j : Fin ℓ, if i < j ∧ ¬ (i = i₀ ∧ j = j₀) then wT (p_star.1 i j) else 1) *
        (∏ i : Fin ℓ, ∏ j : Fin ℓ, if i < j ∧ ¬ (i = i₀ ∧ j = j₀) then wK (p_star.2 i j) else 1)
    have hfactor : ∀ s ∈ range (N + 1), tkWeight (mk s) = baseW * (wT s * wK (N - s)) := by
      intro s _
      unfold tkWeight baseW
      have hT_split : (∏ i : Fin ℓ, ∏ j : Fin ℓ, if i < j then wT ((mk s).1 i j) else 1) =
          (∏ i : Fin ℓ, ∏ j : Fin ℓ, if i < j ∧ ¬ (i = i₀ ∧ j = j₀) then wT (p_star.1 i j) else 1) * wT s := by
        rw [← prod_product', ← prod_product', univ_product_univ]
        rw [← mul_prod_erase _ _ (mem_univ (i₀, j₀)), ← mul_prod_erase _ _ (mem_univ (i₀, j₀))]
        simp only [if_pos hij₀, and_self, not_true_eq_false, and_false, ↓reduceIte, one_mul, ha_eq_mk,
          setMat_self, mul_comm (wT s)]
        congr 1
        refine prod_congr rfl fun q hq => ?_
        have hne : ¬ (q.1 = i₀ ∧ q.2 = j₀) := fun h => (mem_erase.mp hq).1 (Prod.ext h.1 h.2)
        simp [hne, setMat_of_ne _ hne]
      have hK_split : (∏ i : Fin ℓ, ∏ j : Fin ℓ, if i < j then wK ((mk s).2 i j) else 1) =
          (∏ i : Fin ℓ, ∏ j : Fin ℓ, if i < j ∧ ¬ (i = i₀ ∧ j = j₀) then wK (p_star.2 i j) else 1) * wK (N - s) := by
        rw [← prod_product', ← prod_product', univ_product_univ]
        rw [← mul_prod_erase _ _ (mem_univ (i₀, j₀)), ← mul_prod_erase _ _ (mem_univ (i₀, j₀))]
        have hne_d : ¬ (i₀ = j₀ ∧ j₀ = j₀) := fun h => hij₀.ne h.1
        simp only [if_pos hij₀, and_self, not_true_eq_false, and_false, ↓reduceIte, one_mul, hb_eq_mk,
          setMat_of_ne _ hne_d, setMat_self, mul_comm (wK (N - s))]
        congr 1
        refine prod_congr rfl fun q hq => ?_
        have hne : ¬ (q.1 = i₀ ∧ q.2 = j₀) := fun h => (mem_erase.mp hq).1 (Prod.ext h.1 h.2)
        by_cases hlt : q.1 < q.2
        · have hne2 : ¬ (q.1 = j₀ ∧ q.2 = j₀) := fun h => hlt.ne (h.1.trans h.2.symm)
          simp [hlt, hne, setMat_of_ne _ hne2, setMat_of_ne _ hne]
        · simp [hlt]
      rw [hT_split, hK_split]; ring
    rw [hbij, sum_congr rfl hfactor, ← mul_sum, wT_conv_wK N, if_neg hNpos.ne', mul_zero]
  rw [hzero_part, hactive_part, add_zero]

/-- **Module M5c Main Theorem (`psi_eq`)**:
`R * T * Lᵀ = 1` on `wordsFinset ℓ e`, proved in 10 lines via `mul_eq_one_comm`
(exact interface expected by `SymLine.lean`). -/
theorem psi_eq {ℓ : ℕ} {pos₀ : Vec ℓ} (hinj : Function.Injective pos₀)
    {e : ℕ} (A B : Vec ℓ) (hA : vecSum A = e) (hB : vecSum B = e) :
    (∑ u ∈ wordsFinset ℓ e, ∑ v ∈ wordsFinset ℓ e,
        R ℓ pos₀ B u * T ℓ u v * L ℓ pos₀ A v) = if B = A then 1 else 0 := by
  let W := { X : Vec ℓ // X ∈ wordsFinset ℓ e }
  let mL : Matrix W W Poly := fun X u => L ℓ pos₀ X.1 u.1
  let mR : Matrix W W Poly := fun X v => R ℓ pos₀ X.1 v.1
  let mK : Matrix W W Poly := fun u v => K ℓ u.1 v.1
  let mT : Matrix W W Poly := fun u v => T ℓ u.1 v.1
  have hLR : mL.transpose * mR = mK := by
    apply Matrix.ext; intro u v
    rw [Matrix.mul_apply]
    change (∑ X : W, L ℓ pos₀ X.1 u.1 * R ℓ pos₀ X.1 v.1) = K ℓ u.1 v.1
    rw [Finset.sum_coe_sort (wordsFinset ℓ e) (fun X => L ℓ pos₀ X u.1 * R ℓ pos₀ X v.1)]
    exact zeta_eq hinj u.1 v.1 (mem_wordsFinset.mp u.2) (mem_wordsFinset.mp v.2)
  have hTK : mT * mK = 1 := by
    apply Matrix.ext; intro u v
    rw [Matrix.mul_apply, Matrix.one_apply]
    dsimp only [mT, mK]
    rw [Finset.sum_coe_sort (wordsFinset ℓ e) (fun w => T ℓ u.1 w * K ℓ w v.1)]
    rw [beta_eq u.1 v.1 (mem_wordsFinset.mp u.2) (mem_wordsFinset.mp v.2)]
    by_cases huv : u = v
    · subst huv; simp
    · rw [if_neg huv, if_neg (mt Subtype.ext huv)]
  have hleft : (mT * mL.transpose) * mR = 1 := by
    rw [Matrix.mul_assoc, hLR, hTK]
  have hright : mR * (mT * mL.transpose) = 1 := mul_eq_one_comm.mp hleft
  have hBA := congrFun (congrFun hright ⟨B, mem_wordsFinset.mpr hB⟩) ⟨A, mem_wordsFinset.mpr hA⟩
  rw [Matrix.mul_apply, Matrix.one_apply] at hBA
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Subtype.mk.injEq] at hBA
  dsimp only [mR, mT, mL] at hBA
  rw [← hBA]
  rw [Finset.sum_coe_sort (wordsFinset ℓ e)
    (fun u => R ℓ pos₀ B u * ∑ v : W, T ℓ u v.1 * L ℓ pos₀ A v.1)]
  refine sum_congr rfl fun u _ => ?_
  rw [Finset.sum_coe_sort (wordsFinset ℓ e) (fun v => T ℓ u v * L ℓ pos₀ A v), mul_sum]
  refine sum_congr rfl fun v _ => by ring

end OMA.SymCore

/-!
# SymLine: Line Parameters, Right-Switch, Slope Shift, Toggle Recurrence, Hook Match & Symmetry
(Modules M6–M8 of `work/pair/symmetry.md`, paired with `OMA.SymCore` M1–M5 and `HawkesScaffold`.)

Designed to be merged directly after `HawkesScaffold` (defs `InTriangle`, `triArea`, `good`,
`triPaths`) and `OMA.SymCore` (M1–M5) inside `proofs/arxiv-2208.00577.lean`.
-/

namespace OMA.SymLine

open scoped BigOperators
open Finset OMA.S_arxiv_2208_00577 OMA.SymCore HawkesScaffold

/-! ## Module M6: Line Parameters, Right-Switch Lemma, and `slope_eq` -/

/-- Line heights `H_0 = 0`, `H_{i+1} = (r * (i + 1) - k) / s`. -/
def lineH (r s k : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => (r * (i + 1) - k) / s

lemma lineH_zero (r s k : ℕ) : lineH r s k 0 = 0 := rfl

lemma lineH_succ (r s k i : ℕ) : lineH r s k (i + 1) = (r * (i + 1) - k) / s := rfl

lemma lineH_mono (r s k : ℕ) : Monotone (lineH r s k) := by
  refine monotone_nat_of_le_succ fun i => ?_
  cases i with
  | zero => exact Nat.zero_le _
  | succ j =>
    simp only [lineH_succ]
    apply Nat.div_le_div_right
    have hmul : r * (j + 1) ≤ r * (j + 1 + 1) := Nat.mul_le_mul_left r (by omega)
    omega

lemma lineH_top {r s k : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) (hk : k = 1 ∨ k = 2) :
    lineH r s k s = r - 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
  rw [lineH_succ]
  have hmul : r * (m + 1) = (r - 1) * (m + 1) + (m + 1) := by
    rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left (m + 1) (by omega))]
  have hsub : r * (m + 1) - k = (m + 1) * (r - 1) + (m + 1 - k) := by
    rw [hmul, mul_comm (r - 1) (m + 1)]; omega
  rw [hsub, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]

/-- Slope word `b_i = H_{i+1} - H_i`. -/
def bVec (r s k : ℕ) : Vec s :=
  fun i => lineH r s k (i.val + 1) - lineH r s k i.val

lemma vecSum_bVec_prefix (r s k : ℕ) :
    ∀ n (hn : n ≤ s), (∑ i ∈ range n, (lineH r s k (i + 1) - lineH r s k i)) = lineH r s k n := by
  intro n
  induction n with
  | zero => intro _; simp [lineH_zero]
  | succ n ih =>
    intro hn
    rw [sum_range_succ, ih (by omega)]
    have hle : lineH r s k n ≤ lineH r s k (n + 1) := lineH_mono r s k (Nat.le_succ n)
    omega

lemma vecSum_bVec {r s k : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) (hk : k = 1 ∨ k = 2) :
    vecSum (bVec r s k) = r - 1 := by
  unfold vecSum bVec
  rw [Fin.sum_univ_eq_sum_range (fun i => lineH r s k (i + 1) - lineH r s k i) s,
    vecSum_bVec_prefix r s k s le_rfl, lineH_top hr hs hk]

/-- Modular period positions `posMod i = (r * (i + 1) - k) % s`. -/
def posMod (r s k : ℕ) : Vec s :=
  fun i => (r * (i.val + 1) - k) % s

lemma posMod_lt {r s k : ℕ} (hs : 2 ≤ s) (i : Fin s) : posMod r s k i < s :=
  Nat.mod_lt _ (by omega)

lemma posMod_inj {r s k : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) (hcop : Nat.Coprime r s)
    (hk : k = 1 ∨ k = 2) : Function.Injective (posMod r s k) := by
  intro i j hij
  have h1 : k ≤ r * (i.val + 1) := by
    have : 1 ≤ i.val + 1 := Nat.succ_pos _
    have : r * 1 ≤ r * (i.val + 1) := Nat.mul_le_mul_left r this
    omega
  have h2 : k ≤ r * (j.val + 1) := by
    have : 1 ≤ j.val + 1 := Nat.succ_pos _
    have : r * 1 ≤ r * (j.val + 1) := Nat.mul_le_mul_left r this
    omega
  have hmod1 : (r * (i.val + 1) - k) ≡ (r * (j.val + 1) - k) [MOD s] := hij
  have hmod2 : r * (i.val + 1) ≡ r * (j.val + 1) [MOD s] := by
    have := hmod1.add_right k
    rwa [Nat.sub_add_cancel h1, Nat.sub_add_cancel h2] at this
  have hmod3 : r * i.val + r ≡ r * j.val + r [MOD s] := by
    simpa [Nat.mul_add, mul_one] using hmod2
  have hmod4 : r * i.val ≡ r * j.val [MOD s] := Nat.ModEq.add_right_cancel' r hmod3
  have hmod5 : i.val ≡ j.val [MOD s] := hmod4.cancel_left_of_coprime hcop.symm
  exact Fin.ext (hmod5.eq_of_lt_of_lt i.isLt j.isLt)

/-- Integer combined position `V(i, c) = s * c + posMod r s k i`. -/
def posVal (r s k : ℕ) (i : Fin s) (c : ℕ) : ℕ :=
  s * c + posMod r s k i

lemma posVal_lt_iff {r s k : ℕ} (hs : 2 ≤ s) (i j : Fin s) (a b : ℕ) :
    posVal r s k i a < posVal r s k j b ↔
      a < b ∨ (a = b ∧ posMod r s k i < posMod r s k j) := by
  have hi := posMod_lt (r := r) (k := k) hs i
  have hj := posMod_lt (r := r) (k := k) hs j
  unfold posVal
  constructor
  · intro h
    by_cases hab : a < b
    · exact Or.inl hab
    · by_cases heq : a = b
      · exact Or.inr ⟨heq, by subst heq; omega⟩
      · have hgt : b + 1 ≤ a := by omega
        have hmul : s * (b + 1) ≤ s * a := Nat.mul_le_mul_left s hgt
        rw [Nat.mul_add, mul_one] at hmul
        omega
  · rintro (hab | ⟨rfl, hp⟩)
    · have hle : a + 1 ≤ b := hab
      have hmul : s * (a + 1) ≤ s * b := Nat.mul_le_mul_left s hle
      rw [Nat.mul_add, mul_one] at hmul
      omega
    · omega

lemma s_mul_lineH_add_posMod {r s k : ℕ} (i : Fin s) :
    s * lineH r s k (i.val + 1) + posMod r s k i = r * (i.val + 1) - k := by
  unfold lineH posMod
  exact Nat.div_add_mod (r * (i.val + 1) - k) s

lemma posVal_bVec_zero {r s k : ℕ} (hs : 2 ≤ s) :
    posVal r s k ⟨0, by omega⟩ (bVec r s k ⟨0, by omega⟩) = r - k := by
  unfold posVal bVec
  simp only [lineH_zero, Nat.sub_zero]
  simpa using s_mul_lineH_add_posMod (r := r) (s := s) (k := k) ⟨0, by omega⟩

lemma posVal_bVec_succ {r s k : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) (hk : k = 1 ∨ k = 2)
    (i : Fin s) (hi : 0 < i.val) :
    posVal r s k i (bVec r s k i) = r + posMod r s k ⟨i.val - 1, by omega⟩ := by
  have h1 := s_mul_lineH_add_posMod (r := r) (s := s) (k := k) i
  have h2 := s_mul_lineH_add_posMod (r := r) (s := s) (k := k) ⟨i.val - 1, by omega⟩
  have hpred : (i.val - 1) + 1 = i.val := by omega
  simp only [hpred] at h2
  have hmono : lineH r s k i.val ≤ lineH r s k (i.val + 1) := lineH_mono r s k (Nat.le_succ _)
  have hk1 : k ≤ r * i.val := by
    have : 1 ≤ i.val := hi
    have : r * 1 ≤ r * i.val := Nat.mul_le_mul_left r this
    omega
  have hmul : r * (i.val + 1) = r * i.val + r := by rw [Nat.mul_add, mul_one]
  have hsm : s * lineH r s k i.val ≤ s * lineH r s k (i.val + 1) := Nat.mul_le_mul_left s hmono
  unfold posVal bVec
  rw [Nat.mul_sub]
  omega

/-- Key position identity (1): for `c < b_j`, `V(j, c) < r`. -/
lemma posVal_lt_r {r s k : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) (hk : k = 1 ∨ k = 2)
    (j : Fin s) {c : ℕ} (hc : c < bVec r s k j) :
    posVal r s k j c < r := by
  by_cases hj : j.val = 0
  · have h0lt : 0 < s := by omega
    have hj0 : j = ⟨0, h0lt⟩ := Fin.ext hj
    subst hj0
    have h0 := posVal_bVec_zero (r := r) (k := k) hs
    have hstep : s * c + s ≤ s * bVec r s k ⟨0, h0lt⟩ := by
      have : c + 1 ≤ bVec r s k ⟨0, h0lt⟩ := hc
      have := Nat.mul_le_mul_left s this
      rwa [Nat.mul_add, mul_one] at this
    unfold posVal at h0 ⊢
    omega
  · have hpos : 0 < j.val := by omega
    have h1 := posVal_bVec_succ hr hs hk j hpos
    have hprev := posMod_lt (r := r) (k := k) hs ⟨j.val - 1, by omega⟩
    have hstep : s * c + s ≤ s * bVec r s k j := by
      have : c + 1 ≤ bVec r s k j := hc
      have := Nat.mul_le_mul_left s this
      rwa [Nat.mul_add, mul_one] at this
    unfold posVal at h1 ⊢
    omega

/-- Key position identity (2): for `i > 0`, `V(i, b_i + a) = r + V(i - 1, a)`. -/
lemma posVal_bVec_add {r s k : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) (hk : k = 1 ∨ k = 2)
    (i : Fin s) (hi : 0 < i.val) (a : ℕ) :
    posVal r s k i (bVec r s k i + a) = r + posVal r s k ⟨i.val - 1, by omega⟩ a := by
  have h1 := posVal_bVec_succ hr hs hk i hi
  unfold posVal at h1 ⊢
  rw [Nat.mul_add]
  omega

/-- Helper facts for `consVec` and `snocVec`. -/
@[simp] lemma consVec_zero {ℓ : ℕ} (a : ℕ) (A : Vec ℓ) : consVec a A 0 = a := by
  simp [consVec]

@[simp] lemma consVec_succ {ℓ : ℕ} (a : ℕ) (A : Vec ℓ) (i : Fin ℓ) :
    consVec a A i.succ = A i := by
  simp [consVec]

@[simp] lemma dropFirst_consVec {ℓ : ℕ} (a : ℕ) (A : Vec ℓ) :
    dropFirst (consVec a A) = A := by
  ext i; simp [dropFirst, consVec]

@[simp] lemma snocVec_castSucc {ℓ : ℕ} (A : Vec ℓ) (a : ℕ) (i : Fin ℓ) :
    snocVec A a i.castSucc = A i := by
  simp [snocVec]

@[simp] lemma snocVec_last {ℓ : ℕ} (A : Vec ℓ) (a : ℕ) :
    snocVec A a (Fin.last ℓ) = a := by
  simp [snocVec]

@[simp] lemma dropLast_snocVec {ℓ : ℕ} (A : Vec ℓ) (a : ℕ) :
    dropLast (snocVec A a) = A := by
  ext i; simp [dropLast, snocVec]

lemma decAt_consVec_zero {ℓ : ℕ} (c : ℕ) (A : Vec ℓ) :
    decAt (consVec (c + 1) A) 0 = consVec c A := by
  apply vec_ext_first
  · simp [decAt, unitVec]
  · ext i; simp [dropFirst, decAt, unitVec]

lemma incAt_consVec_succ {ℓ : ℕ} (c : ℕ) (A : Vec ℓ) (w : Fin ℓ) :
    incAt (consVec c A) w.succ = consVec c (incAt A w) := by
  apply vec_ext_first
  · simp [incAt, unitVec, (Fin.succ_ne_zero w).symm]
  · ext i
    have hiff : i.succ = w.succ ↔ i = w := Fin.succ_inj
    simp [dropFirst, incAt, unitVec, hiff]

lemma decAt_incAt_zero {ℓ : ℕ} (A : Vec (ℓ + 1)) :
    decAt (incAt A 0) 0 = A := by
  ext i
  by_cases h : i = 0
  · subst h; simp [decAt, incAt, unitVec]
  · simp [decAt, incAt, unitVec, h]

lemma raiseDinvR_consVec_of_lt {d : ℕ} (pos₀ : Vec (d + 1)) (C : Vec d) (c : ℕ)
    (w : Fin d) (hlt : c < C w ∨ (c = C w ∧ pos₀ 0 < pos₀ w.succ)) :
    raiseDinvR pos₀ (consVec c C) w.succ = raiseDinvR (dropFirst pos₀) C w := by
  have hnb : ¬ beats pos₀ (consVec c C) w.succ 0 := by
    unfold beats
    simp only [consVec_zero, consVec_succ]
    omega
  unfold raiseDinvR
  refine card_bij (fun k hk => k.pred (by
      intro hk0
      have := (mem_filter.mp hk).2.2
      rw [hk0] at this
      exact hnb this)) ?_ ?_ ?_
  · intro k hk
    simp only [mem_filter, mem_univ, true_and] at hk ⊢
    have hk0 : k ≠ 0 := by intro h; rw [h] at hk; exact hnb hk.2
    refine ⟨?_, ?_⟩
    · have : (k.pred hk0).succ = k := Fin.succ_pred k hk0
      exact Fin.succ_lt_succ_iff.mp (this.symm ▸ hk.1)
    · have hk_eq : (k.pred hk0).succ = k := Fin.succ_pred k hk0
      have hb := hk.2
      unfold beats at hb ⊢
      rw [← hk_eq] at hb
      simpa only [consVec_succ, dropFirst_apply] using hb
  · intro k₁ hk₁ k₂ hk₂ heq
    have h1 : k₁ ≠ 0 := by intro h; rw [h] at hk₁; exact hnb (mem_filter.mp hk₁).2.2
    have h2 : k₂ ≠ 0 := by intro h; rw [h] at hk₂; exact hnb (mem_filter.mp hk₂).2.2
    have := congrArg Fin.succ heq
    rwa [Fin.succ_pred k₁ h1, Fin.succ_pred k₂ h2] at this
  · intro k hk
    simp only [mem_filter, mem_univ, true_and] at hk
    refine ⟨k.succ, ?_, Fin.pred_succ k⟩
    simp only [mem_filter, mem_univ, true_and, Fin.succ_lt_succ_iff]
    exact ⟨hk.1, by simpa [beats, dropFirst, consVec_succ] using hk.2⟩

/-- Lemma M6a (Right-Switch Lemma): stripping a small 0-th coordinate from `R`. -/
theorem right_switch {d : ℕ} (pos₀ : Vec (d + 1)) (C : Vec d) :
    ∀ c : ℕ,
      (∀ t < c, ∀ i : Fin d, t < C i ∨ (t = C i ∧ pos₀ 0 < pos₀ i.succ)) →
      ∀ v : Vec (d + 1),
        R (d + 1) pos₀ (consVec c C) v =
          if v 0 = c then R d (dropFirst pos₀) C (dropFirst v) else 0 := by
  intro c
  induction c generalizing C with
  | zero =>
    intro _ v
    rw [R_of_first_zero _ _ _ (consVec_zero 0 C), dropFirst_consVec]
  | succ c ih =>
    intro hlt v
    have hlt_c : ∀ t < c, ∀ i : Fin d, t < C i ∨ (t = C i ∧ pos₀ 0 < pos₀ i.succ) :=
      fun t ht i => hlt t (Nat.lt_succ_of_lt ht) i
    have hlt_at_c : ∀ i : Fin d, c < C i ∨ (c = C i ∧ pos₀ 0 < pos₀ i.succ) :=
      fun i => hlt c (Nat.lt_succ_self c) i
    rw [R_of_first_pos _ _ _ (by simp [consVec_zero]), decAt_consVec_zero]
    -- Rewrite each term in the first sum using ih on C
    have hsum1 :
        (∑ w : Fin (d + 1), if 0 < v w then R (d + 1) pos₀ (consVec c C) (decAt v w) else 0) =
          (if 0 < v 0 ∧ v 0 - 1 = c then R d (dropFirst pos₀) C (dropFirst v) else 0) +
          ∑ w : Fin d, if 0 < v w.succ ∧ v 0 = c then
            R d (dropFirst pos₀) C (decAt (dropFirst v) w) else 0 := by
      rw [Fin.sum_univ_succ]
      congr 1
      · by_cases hpos : 0 < v 0
        · rw [if_pos hpos, ih C hlt_c (decAt v 0), dropFirst_decAt_zero]
          have hd0 : decAt v 0 0 = v 0 - 1 := by simp [decAt, unitVec]
          rw [hd0]
          by_cases heq : v 0 - 1 = c <;> simp [hpos, heq]
        · simp [hpos]
      · refine sum_congr rfl fun w _ => ?_
        by_cases hpos : 0 < v w.succ
        · rw [if_pos hpos, ih C hlt_c (decAt v w.succ), dropFirst_decAt_succ]
          have hd0 : decAt v w.succ 0 = v 0 := by simp [decAt, unitVec, (Fin.succ_ne_zero w).symm]
          rw [hd0]
          by_cases heq : v 0 = c <;> simp [hpos, heq]
        · simp [hpos]
    -- Rewrite each term in the second sum using raiseDinvR_consVec_of_lt and ih on (incAt C w)
    have hsum2 :
        (∑ w : Fin d, Tvar ^ raiseDinvR pos₀ (consVec c C) w.succ *
          R (d + 1) pos₀ (incAt (consVec c C) w.succ) v) =
        if v 0 = c then
          ∑ w : Fin d, Tvar ^ raiseDinvR (dropFirst pos₀) C w *
            R d (dropFirst pos₀) (incAt C w) (dropFirst v)
        else 0 := by
      by_cases hv0 : v 0 = c
      · rw [if_pos hv0]
        refine sum_congr rfl fun w _ => ?_
        have hlt_inc : ∀ t < c, ∀ i : Fin d,
            t < incAt C w i ∨ (t = incAt C w i ∧ pos₀ 0 < pos₀ i.succ) := by
          intro t ht i
          rcases hlt_c t ht i with h1 | ⟨h1, h2⟩
          · exact Or.inl (by simp only [incAt_apply]; split_ifs <;> omega)
          · by_cases hiw : i = w
            · subst hiw; exact Or.inl (by simp only [incAt_apply, eq_self_iff_true, ↓reduceIte]; omega)
            · exact Or.inr ⟨by simp only [incAt_apply, hiw, ↓reduceIte]; omega, h2⟩
        rw [raiseDinvR_consVec_of_lt pos₀ C c w (hlt_at_c w), incAt_consVec_succ,
          ih (incAt C w) hlt_inc v, if_pos hv0]
      · rw [if_neg hv0]
        apply Finset.sum_eq_zero
        intro w _
        have hlt_inc : ∀ t < c, ∀ i : Fin d,
            t < incAt C w i ∨ (t = incAt C w i ∧ pos₀ 0 < pos₀ i.succ) := by
          intro t ht i
          rcases hlt_c t ht i with h1 | ⟨h1, h2⟩
          · exact Or.inl (by simp only [incAt_apply]; split_ifs <;> omega)
          · by_cases hiw : i = w
            · subst hiw; exact Or.inl (by simp only [incAt_apply, eq_self_iff_true, ↓reduceIte]; omega)
            · exact Or.inr ⟨by simp only [incAt_apply, hiw, ↓reduceIte]; omega, h2⟩
        rw [incAt_consVec_succ, ih (incAt C w) hlt_inc v, if_neg hv0, mul_zero]
    rw [hsum1, hsum2]
    by_cases hv1 : v 0 = c + 1
    · have hne : v 0 ≠ c := by omega
      have hpos : 0 < v 0 ∧ v 0 - 1 = c := by omega
      rw [if_pos hv1, if_pos hpos, if_neg hne]
      have hz : (∑ w : Fin d, if 0 < v w.succ ∧ v 0 = c then
          R d (dropFirst pos₀) C (decAt (dropFirst v) w) else 0) = 0 := by
        apply Finset.sum_eq_zero; intro w _; simp [hne]
      rw [hz, add_zero, sub_zero]
    · rw [if_neg hv1]
      have hnot1 : ¬ (0 < v 0 ∧ v 0 - 1 = c) := by omega
      rw [if_neg hnot1, zero_add]
      by_cases hv0 : v 0 = c
      · rw [if_pos hv0]
        cases d with
        | zero => simp
        | succ d' =>
          have h1eq : (∑ w : Fin (d' + 1), if 0 < v w.succ ∧ v 0 = c then
              R (d' + 1) (dropFirst pos₀) C (decAt (dropFirst v) w) else 0) =
              ∑ w : Fin (d' + 1), if 0 < dropFirst v w then
                R (d' + 1) (dropFirst pos₀) C (decAt (dropFirst v) w) else 0 := by
            refine sum_congr rfl fun w _ => by
              by_cases hw : 0 < v w.succ <;> simp [hv0, dropFirst, hw]
          have h2eq : (∑ w : Fin (d' + 1), Tvar ^ raiseDinvR (dropFirst pos₀) C w *
              R (d' + 1) (dropFirst pos₀) (incAt C w) (dropFirst v)) =
              R (d' + 1) (dropFirst pos₀) (incAt C 0) (dropFirst v) +
                ∑ w : Fin d', Tvar ^ raiseDinvR (dropFirst pos₀) C w.succ *
                  R (d' + 1) (dropFirst pos₀) (incAt C w.succ) (dropFirst v) := by
            rw [Fin.sum_univ_succ, raiseDinvR_zero, pow_zero, one_mul]
          have hexp := R_of_first_pos (dropFirst pos₀) (incAt C 0) (dropFirst v)
            (by simp [incAt, unitVec])
          rw [decAt_incAt_zero] at hexp
          rw [h1eq, h2eq, hexp]
          ring
      · rw [if_neg hv0, sub_zero]
        apply Finset.sum_eq_zero; intro w _; simp [hv0]

section SlopeShift

variable (r m k : ℕ)

private def posHi (d : ℕ) (hd : d ≤ m) : Vec d :=
  fun j => posMod r (m + 1) k ⟨m + 1 - d + j.val, by omega⟩

private def posLo (d : ℕ) (hd : d ≤ m) : Vec d :=
  fun j => posMod r (m + 1) k ⟨m - d + j.val, by omega⟩

private def bSuf (d : ℕ) (hd : d ≤ m) : Vec d :=
  fun j => bVec r (m + 1) k ⟨m + 1 - d + j.val, by omega⟩

private lemma dropFirst_posHi {d : ℕ} (hd : d + 1 ≤ m) :
    dropFirst (posHi r m k (d + 1) hd) = posHi r m k d (by omega) := by
  ext j; simp only [dropFirst, posHi, Fin.val_succ]; congr 1; apply Fin.ext; dsimp only; omega

private lemma dropFirst_posLo {d : ℕ} (hd : d + 1 ≤ m) :
    dropFirst (posLo r m k (d + 1) hd) = posLo r m k d (by omega) := by
  ext j; simp only [dropFirst, posLo, Fin.val_succ]; congr 1; apply Fin.ext; dsimp only; omega

private lemma dropFirst_bSuf {d : ℕ} (hd : d + 1 ≤ m) :
    dropFirst (bSuf r m k (d + 1) hd) = bSuf r m k d (by omega) := by
  ext j; simp only [dropFirst, bSuf, Fin.val_succ]; congr 1; apply Fin.ext; dsimp only; omega

private lemma beats_posHi_iff_posLo {hr : 2 ≤ r} {hm : 1 ≤ m} {hk : k = 1 ∨ k = 2}
    {d : ℕ} (hd : d ≤ m) (A : Vec d) (w j : Fin d) :
    beats (posHi r m k d hd) (bSuf r m k d hd + A) w j ↔
      beats (posLo r m k d hd) A w j := by
  have hs : 2 ≤ m + 1 := by omega
  let iw : Fin (m + 1) := ⟨m + 1 - d + w.val, by omega⟩
  let ij : Fin (m + 1) := ⟨m + 1 - d + j.val, by omega⟩
  let iw' : Fin (m + 1) := ⟨m - d + w.val, by omega⟩
  let ij' : Fin (m + 1) := ⟨m - d + j.val, by omega⟩
  have hpiw : (⟨iw.val - 1, by omega⟩ : Fin (m + 1)) = iw' := Fin.ext (by simp [iw, iw']; omega)
  have hpij : (⟨ij.val - 1, by omega⟩ : Fin (m + 1)) = ij' := Fin.ext (by simp [ij, ij']; omega)
  have hVw := posVal_bVec_add hr hs hk iw (by simp [iw]; omega) (A w)
  have hVw1 := posVal_bVec_add hr hs hk iw (by simp [iw]; omega) (A w + 1)
  have hVj := posVal_bVec_add hr hs hk ij (by simp [ij]; omega) (A j)
  rw [hpiw] at hVw hVw1
  rw [hpij] at hVj
  have hiff1 := posVal_lt_iff (r := r) (k := k) hs iw ij (bVec r (m + 1) k iw + A w) (bVec r (m + 1) k ij + A j)
  have hiff2 := posVal_lt_iff (r := r) (k := k) hs ij iw (bVec r (m + 1) k ij + A j) (bVec r (m + 1) k iw + A w + 1)
  have hiff1' := posVal_lt_iff (r := r) (k := k) hs iw' ij' (A w) (A j)
  have hiff2' := posVal_lt_iff (r := r) (k := k) hs ij' iw' (A j) (A w + 1)
  have hb_equiv : ∀ (p₁ p₂ a₁ a₂ : ℕ),
      ((p₁ < p₂ ∧ a₂ = a₁) ∨ (p₂ < p₁ ∧ a₂ = a₁ + 1)) ↔
      ((a₁ < a₂ ∨ (a₁ = a₂ ∧ p₁ < p₂)) ∧ (a₂ < a₁ + 1 ∨ (a₂ = a₁ + 1 ∧ p₂ < p₁))) := by
    intro p₁ p₂ a₁ a₂; omega
  change ((posMod r (m + 1) k iw < posMod r (m + 1) k ij ∧ bVec r (m + 1) k ij + A j = bVec r (m + 1) k iw + A w) ∨
      (posMod r (m + 1) k ij < posMod r (m + 1) k iw ∧ bVec r (m + 1) k ij + A j = bVec r (m + 1) k iw + A w + 1)) ↔
    ((posMod r (m + 1) k iw' < posMod r (m + 1) k ij' ∧ A j = A w) ∨
      (posMod r (m + 1) k ij' < posMod r (m + 1) k iw' ∧ A j = A w + 1))
  rw [hb_equiv, hb_equiv, ← hiff1, ← hiff2, ← hiff1', ← hiff2']
  have hadd1 : bVec r (m + 1) k iw + A w + 1 = bVec r (m + 1) k iw + (A w + 1) := by omega
  rw [hadd1, hVw, hVw1, hVj]
  omega

private lemma suffix_shift {hr : 2 ≤ r} {hm : 1 ≤ m} {hk : k = 1 ∨ k = 2} :
    ∀ d (A : Vec d) (hd : d ≤ m) (v : Vec d),
      R d (posHi r m k d hd) (bSuf r m k d hd + A) v =
        if bSuf r m k d hd ≤ v then R d (posLo r m k d hd) A (v - bSuf r m k d hd) else 0 := by
  have hs : 2 ≤ m + 1 := by omega
  refine vec_first_ind
    (fun d A => ∀ (hd : d ≤ m) (v : Vec d),
      R d (posHi r m k d hd) (bSuf r m k d hd + A) v =
        if bSuf r m k d hd ≤ v then R d (posLo r m k d hd) A (v - bSuf r m k d hd) else 0)
    ?_ ?_ ?_
  · intro A _ v
    have hle : bSuf r m k 0 (Nat.zero_le m) ≤ v := fun i => Fin.elim0 i
    rw [R_zero, if_pos hle, R_zero]
  · intro d A hA0 ih hd v
    have hcons : bSuf r m k (d + 1) hd + A =
        consVec (bSuf r m k (d + 1) hd 0) (dropFirst (bSuf r m k (d + 1) hd + A)) := by
      apply vec_ext_first
      · simp [hA0]
      · simp
    have hlt : ∀ t < bSuf r m k (d + 1) hd 0, ∀ i : Fin d,
        t < dropFirst (bSuf r m k (d + 1) hd + A) i ∨
        (t = dropFirst (bSuf r m k (d + 1) hd + A) i ∧
          posHi r m k (d + 1) hd 0 < posHi r m k (d + 1) hd i.succ) := by
      intro t ht i
      let j0 : Fin (m + 1) := ⟨m + 1 - (d + 1) + 0, by omega⟩
      let ji : Fin (m + 1) := ⟨m + 1 - (d + 1) + i.succ.val, by omega⟩
      have h1 : posVal r (m + 1) k j0 t < r := posVal_lt_r hr hs hk j0 ht
      have h2 : r ≤ posVal r (m + 1) k ji (bVec r (m + 1) k ji + A i.succ) := by
        rw [posVal_bVec_add hr hs hk ji (by simp [ji])]
        omega
      have hltV : posVal r (m + 1) k j0 t < posVal r (m + 1) k ji (bVec r (m + 1) k ji + A i.succ) :=
        lt_of_lt_of_le h1 h2
      rw [posVal_lt_iff hs] at hltV
      simpa [dropFirst, bSuf, posHi, j0, ji] using hltV
    rw [hcons, right_switch (posHi r m k (d + 1) hd) _ _ hlt v, dropFirst_posHi, dropFirst_add,
      dropFirst_bSuf, ih (by omega) (dropFirst v)]
    by_cases hv0 : v 0 = bSuf r m k (d + 1) hd 0
    · rw [if_pos hv0]
      by_cases hle' : bSuf r m k d (by omega) ≤ dropFirst v
      · have hle : bSuf r m k (d + 1) hd ≤ v := by
          intro i
          refine Fin.cases ?_ ?_ i
          · exact le_of_eq hv0.symm
          · intro j
            have := hle' j
            rwa [← dropFirst_bSuf r m k hd] at this
        rw [if_pos hle', if_pos hle, R_of_first_zero _ _ _ hA0]
        have hsub0 : (v - bSuf r m k (d + 1) hd) 0 = 0 := by simp [hv0]
        rw [if_pos hsub0, dropFirst_posLo, dropFirst_sub, dropFirst_bSuf]
      · have hnle : ¬ bSuf r m k (d + 1) hd ≤ v := by
          intro hle
          apply hle'
          intro j
          have := hle j.succ
          rwa [← dropFirst_bSuf r m k hd]
        rw [if_neg hle', if_neg hnle]
    · rw [if_neg hv0]
      by_cases hle : bSuf r m k (d + 1) hd ≤ v
      · rw [if_pos hle, R_of_first_zero _ _ _ hA0]
        have hsub0 : (v - bSuf r m k (d + 1) hd) 0 ≠ 0 := by
          have h0 : bSuf r m k (d + 1) hd 0 ≤ v 0 := hle 0
          simp only [Pi.sub_apply]
          omega
        rw [if_neg hsub0]
      · rw [if_neg hle]
  · intro d A hA0 ih hd v
    have hpos_sum : 0 < (bSuf r m k (d + 1) hd + A) 0 := by simp; omega
    have hdec : decAt (bSuf r m k (d + 1) hd + A) 0 = bSuf r m k (d + 1) hd + decAt A 0 := by
      ext i
      by_cases hi : i = 0
      · subst hi; simp only [decAt_apply, Pi.add_apply, eq_self_iff_true, ↓reduceIte]; omega
      · simp [decAt_apply, hi]
    have hlt_dec : decAt A 0 0 < A 0 := by simp [decAt_apply]; omega
    rw [R_of_first_pos _ _ _ hpos_sum, hdec]
    -- Compare the two sums under bSuf ≤ v vs ¬(bSuf ≤ v)
    have hsum1 :
        (∑ w : Fin (d + 1), if 0 < v w then
          R (d + 1) (posHi r m k (d + 1) hd) (bSuf r m k (d + 1) hd + decAt A 0) (decAt v w) else 0) =
        if bSuf r m k (d + 1) hd ≤ v then
          ∑ w : Fin (d + 1), if 0 < (v - bSuf r m k (d + 1) hd) w then
            R (d + 1) (posLo r m k (d + 1) hd) (decAt A 0)
              (decAt (v - bSuf r m k (d + 1) hd) w) else 0
        else 0 := by
      by_cases hle : bSuf r m k (d + 1) hd ≤ v
      · rw [if_pos hle]
        refine sum_congr rfl fun w _ => ?_
        by_cases hw : 0 < (v - bSuf r m k (d + 1) hd) w
        · have hvw : 0 < v w := by simp at hw; omega
          have hle_dec : bSuf r m k (d + 1) hd ≤ decAt v w := by
            intro i
            by_cases hiw : i = w
            · subst hiw
              change bSuf r m k (d + 1) hd i ≤ decAt v i i
              simp only [decAt_apply, eq_self_iff_true, ↓reduceIte]
              simp only [Pi.sub_apply] at hw
              omega
            · have := hle i; simpa [decAt_apply, hiw] using this
          have hsub_eq : decAt v w - bSuf r m k (d + 1) hd = decAt (v - bSuf r m k (d + 1) hd) w := by
            ext i
            by_cases hiw : i = w
            · subst hiw
              simp only [Pi.sub_apply, decAt_apply, eq_self_iff_true, ↓reduceIte]
              have h1 : bSuf r m k (d + 1) hd i ≤ v i := hle i
              omega
            · simp [Pi.sub_apply, decAt_apply, hiw]
          rw [if_pos hvw, if_pos hw, ih (decAt A 0) hlt_dec hd (decAt v w), if_pos hle_dec, hsub_eq]
        · rw [if_neg hw]
          by_cases hvw : 0 < v w
          · rw [if_pos hvw, ih (decAt A 0) hlt_dec hd (decAt v w)]
            have hnle_dec : ¬ bSuf r m k (d + 1) hd ≤ decAt v w := by
              intro h
              have h1 : bSuf r m k (d + 1) hd w ≤ decAt v w w := h w
              have h2 : bSuf r m k (d + 1) hd w ≤ v w := hle w
              simp only [decAt_apply, eq_self_iff_true, ↓reduceIte] at h1
              simp only [Pi.sub_apply] at hw
              omega
            rw [if_neg hnle_dec]
          · rw [if_neg hvw]
      · rw [if_neg hle]
        apply Finset.sum_eq_zero
        intro w _
        by_cases hvw : 0 < v w
        · rw [if_pos hvw, ih (decAt A 0) hlt_dec hd (decAt v w)]
          have hnle_dec : ¬ bSuf r m k (d + 1) hd ≤ decAt v w := by
            intro h
            apply hle
            intro i
            have hi : bSuf r m k (d + 1) hd i ≤ decAt v w i := h i
            simp only [decAt_apply] at hi
            exact le_trans hi (Nat.sub_le _ _)
          rw [if_neg hnle_dec]
        · rw [if_neg hvw]
    have hsum2 :
        (∑ w : Fin d, Tvar ^ raiseDinvR (posHi r m k (d + 1) hd)
            (bSuf r m k (d + 1) hd + decAt A 0) w.succ *
          R (d + 1) (posHi r m k (d + 1) hd)
            (incAt (bSuf r m k (d + 1) hd + decAt A 0) w.succ) v) =
        if bSuf r m k (d + 1) hd ≤ v then
          ∑ w : Fin d, Tvar ^ raiseDinvR (posLo r m k (d + 1) hd) (decAt A 0) w.succ *
            R (d + 1) (posLo r m k (d + 1) hd) (incAt (decAt A 0) w.succ)
              (v - bSuf r m k (d + 1) hd)
        else 0 := by
      have hinc : ∀ w : Fin d,
          incAt (bSuf r m k (d + 1) hd + decAt A 0) w.succ =
            bSuf r m k (d + 1) hd + incAt (decAt A 0) w.succ := fun w => by
        ext i; simp only [incAt_apply, Pi.add_apply]; split_ifs <;> omega
      have hlt_inc : ∀ w : Fin d, incAt (decAt A 0) w.succ 0 < A 0 := fun w => by
        simp [incAt_apply, decAt_apply, (Fin.succ_ne_zero w).symm]; omega
      have hrd : ∀ w : Fin d,
          raiseDinvR (posHi r m k (d + 1) hd) (bSuf r m k (d + 1) hd + decAt A 0) w.succ =
            raiseDinvR (posLo r m k (d + 1) hd) (decAt A 0) w.succ := fun w => by
        unfold raiseDinvR
        congr 1
        ext j
        simp only [mem_filter, mem_univ, true_and]
        exact and_congr_right fun _ =>
          beats_posHi_iff_posLo r m k (hr := hr) (hm := hm) (hk := hk) hd (decAt A 0) w.succ j
      by_cases hle : bSuf r m k (d + 1) hd ≤ v
      · rw [if_pos hle]
        refine sum_congr rfl fun w _ => ?_
        rw [hrd w, hinc w, ih _ (hlt_inc w) hd v, if_pos hle]
      · rw [if_neg hle]
        apply Finset.sum_eq_zero
        intro w _
        rw [hinc w, ih _ (hlt_inc w) hd v, if_neg hle, mul_zero]
    rw [hsum1, hsum2]
    by_cases hle : bSuf r m k (d + 1) hd ≤ v
    · rw [if_pos hle, if_pos hle, if_pos hle, R_of_first_pos _ _ _ hA0]
    · rw [if_neg hle, if_neg hle, if_neg hle, sub_zero]

/-- Lemma M6b (`slope_eq`): full slope shift on `R (m + 1) (posMod r (m + 1) k)`. -/
theorem slope_eq {r m k : ℕ} (hr : 2 ≤ r) (hm : 1 ≤ m) (hk : k = 1 ∨ k = 2)
    (A : Vec m) (v : Vec (m + 1)) :
    R (m + 1) (posMod r (m + 1) k) (bVec r (m + 1) k + consVec 0 A) v =
      if v 0 = bVec r (m + 1) k 0 ∧ dropFirst (bVec r (m + 1) k) ≤ dropFirst v then
        R m (dropLast (posMod r (m + 1) k)) A (dropFirst v - dropFirst (bVec r (m + 1) k))
      else 0 := by
  have hs : 2 ≤ m + 1 := by omega
  have hcons : bVec r (m + 1) k + consVec 0 A =
      consVec (bVec r (m + 1) k 0) (dropFirst (bVec r (m + 1) k) + A) := by
    apply vec_ext_first
    · simp
    · ext i; simp [dropFirst]
  have hlt : ∀ t < bVec r (m + 1) k 0, ∀ i : Fin m,
      t < (dropFirst (bVec r (m + 1) k) + A) i ∨
      (t = (dropFirst (bVec r (m + 1) k) + A) i ∧
        posMod r (m + 1) k 0 < posMod r (m + 1) k i.succ) := by
    intro t ht i
    have h1 : posVal r (m + 1) k 0 t < r := posVal_lt_r hr hs hk 0 ht
    have h2 : r ≤ posVal r (m + 1) k i.succ (bVec r (m + 1) k i.succ + A i) := by
      rw [posVal_bVec_add hr hs hk i.succ (by simp) (A i)]
      omega
    have hltV := lt_of_lt_of_le h1 h2
    rw [posVal_lt_iff hs] at hltV
    simpa [dropFirst] using hltV
  rw [hcons, right_switch (posMod r (m + 1) k) _ _ hlt v]
  have hposHi_eq : dropFirst (posMod r (m + 1) k) = posHi r m k m le_rfl := by
    ext j; simp only [dropFirst, posHi]; congr 1; apply Fin.ext; simp only [Fin.val_succ]; omega
  have hposLo_eq : dropLast (posMod r (m + 1) k) = posLo r m k m le_rfl := by
    ext j; simp only [dropLast, posLo]; congr 1; apply Fin.ext; simp only [Fin.val_castSucc]; omega
  have hbSuf_eq : dropFirst (bVec r (m + 1) k) = bSuf r m k m le_rfl := by
    ext j; simp only [dropFirst, bSuf]; congr 1; apply Fin.ext; simp only [Fin.val_succ]; omega
  by_cases hv0 : v 0 = bVec r (m + 1) k 0
  · rw [if_pos hv0, hposHi_eq, hbSuf_eq, suffix_shift r m k (hr := hr) (hm := hm) (hk := hk) m A le_rfl (dropFirst v),
      hposLo_eq, ← hbSuf_eq]
    by_cases hle : dropFirst (bVec r (m + 1) k) ≤ dropFirst v
    · rw [if_pos hle, if_pos ⟨hv0, hle⟩]
    · rw [if_neg hle, if_neg (fun h => hle h.2)]
  · rw [if_neg hv0, if_neg (fun h => hv0 h.1)]

end SlopeShift

/-! ## Module M7: Closed-Form `dStar`, Toggle Recurrence for `Hn`, and `Z(u)` Hook Match -/

/-- Pairwise contribution to `dStar` for `i < j`. -/
def dStarPair {ℓ : ℕ} (pos₀ A B : Vec ℓ) (i j : Fin ℓ) : ℕ :=
  ((range (B i - A i)).filter fun t =>
    (A j < A i + t + 1 ∨ (A j = A i + t + 1 ∧ pos₀ j < pos₀ i)) ∧
    (A i + t < B j ∨ (A i + t = B j ∧ pos₀ i < pos₀ j))).card

/-- Closed-form `dStar` statistic for `A ≤ B`. -/
def dStar {ℓ : ℕ} (pos₀ A B : Vec ℓ) : ℕ :=
  ∑ i : Fin ℓ, ∑ j : Fin ℓ, if i < j then dStarPair pos₀ A B i j else 0

/-- Transition polynomial `Hn pos₀ n A B`. -/
noncomputable def Hn {ℓ : ℕ} (pos₀ : Vec ℓ) (n : ℕ) (A B : Vec ℓ) : Poly :=
  if A ≤ B ∧ vecSum B = vecSum A + n then Tvar ^ dStar pos₀ A B else 0

lemma dStar_self {ℓ : ℕ} (pos₀ A : Vec ℓ) : dStar pos₀ A A = 0 := by
  unfold dStar dStarPair
  apply Finset.sum_eq_zero; intro i _
  apply Finset.sum_eq_zero; intro j _
  split_ifs <;> simp

lemma Hn_zero {ℓ : ℕ} (pos₀ : Vec ℓ) (A B : Vec ℓ) :
    Hn pos₀ 0 A B = if B = A then 1 else 0 := by
  unfold Hn
  by_cases heq : B = A
  · subst heq; simp [dStar_self]
  · rw [if_neg heq, if_neg]
    rintro ⟨hAB, hsum⟩
    apply heq
    ext i
    by_contra hne
    have hlt : A i < B i := lt_of_le_of_ne (hAB i) (Ne.symm hne)
    have hstrict : vecSum A < vecSum B := by
      unfold vecSum
      exact Finset.sum_lt_sum (fun j _ => hAB j) ⟨i, mem_univ i, hlt⟩
    omega

/-- Key toggle identity (M7a): adding the lex-minimum strict index `r*` to `I` preserves
    `blockDinv A I + dStar (A + ind I) B`. -/
theorem toggle_dinv_eq {ℓ : ℕ} {pos₀ : Vec ℓ} (hinj : Function.Injective pos₀)
    {A B : Vec ℓ} (hAB : A ≤ B)
    {r₀ : Fin ℓ} (hr₀ : A r₀ < B r₀)
    (hmin : ∀ r : Fin ℓ, A r < B r → r ≠ r₀ →
      A r₀ < A r ∨ (A r₀ = A r ∧ pos₀ r₀ < pos₀ r))
    {I : Finset (Fin ℓ)} (hI : ∀ r ∈ I, A r < B r) (hrI : r₀ ∉ I) :
    blockDinv pos₀ A I + dStar pos₀ (A + ind I) B =
      blockDinv pos₀ A (insert r₀ I) + dStar pos₀ (A + ind (insert r₀ I)) B := by
  let A₁ : Vec ℓ := A + ind I
  let A₂ : Vec ℓ := A + ind (insert r₀ I)
  have hA₂ : A₂ = incAt A₁ r₀ := by
    ext j
    simp only [A₁, A₂, incAt_apply, Pi.add_apply, ind_insert hrI, unitVec_apply]
    ring
  -- Step 1: blockDinv change when inserting r₀ into I
  have hno_left : ∀ i ∈ I, i < r₀ → ¬ beats pos₀ A i r₀ := by
    intro i hi hlt hb
    have hne : i ≠ r₀ := ne_of_lt hlt
    have hm := hmin i (hI i hi) hne
    unfold beats at hb
    omega
  have hblk_diff :
      blockDinv pos₀ A (insert r₀ I) =
        blockDinv pos₀ A I +
          (univ.filter fun j : Fin ℓ => r₀ < j ∧ j ∉ insert r₀ I ∧ beats pos₀ A r₀ j).card := by
    unfold blockDinv
    set S₁ := (univ : Finset (Fin ℓ × Fin ℓ)).filter fun p =>
      p.1 ∈ I ∧ p.2 ∉ I ∧ p.1 < p.2 ∧ beats pos₀ A p.1 p.2
    set S₂ := (univ : Finset (Fin ℓ × Fin ℓ)).filter fun p =>
      p.1 ∈ insert r₀ I ∧ p.2 ∉ insert r₀ I ∧ p.1 < p.2 ∧ beats pos₀ A p.1 p.2
    set G := (univ : Finset (Fin ℓ × Fin ℓ)).filter fun p =>
      p.1 = r₀ ∧ p.2 ∉ insert r₀ I ∧ p.1 < p.2 ∧ beats pos₀ A p.1 p.2
    have hS₂ : S₂ = S₁ ∪ G := by
      ext ⟨i, j⟩
      simp only [S₁, S₂, G, mem_union, mem_filter, mem_univ, true_and, mem_insert]
      constructor
      · rintro ⟨rfl | hi, hj, hlt, hb⟩
        · exact Or.inr ⟨rfl, hj, hlt, hb⟩
        · exact Or.inl ⟨hi, fun hjI => hj (Or.inr hjI), hlt, hb⟩
      · rintro (⟨hi, hjI, hlt, hb⟩ | ⟨rfl, hj, hlt, hb⟩)
        · have hjr : j ≠ r₀ := by
            intro h; subst h; exact hno_left i hi hlt hb
          exact ⟨Or.inr hi, by tauto, hlt, hb⟩
        · exact ⟨Or.inl rfl, hj, hlt, hb⟩
    have hdisj : Disjoint S₁ G := by
      rw [Finset.disjoint_left]
      intro ⟨i, j⟩ h1 h2
      simp only [S₁, G, mem_filter, mem_univ, true_and] at h1 h2
      exact hrI (h2.1 ▸ h1.1)
    have hG_card : G.card =
        (univ.filter fun j : Fin ℓ => r₀ < j ∧ j ∉ insert r₀ I ∧ beats pos₀ A r₀ j).card := by
      refine card_bij (fun p _ => p.2) ?_ ?_ ?_
      · intro ⟨i, j⟩ hp
        simp only [G, mem_filter, mem_univ, true_and] at hp ⊢
        rcases hp with ⟨rfl, hj, hlt, hb⟩
        exact ⟨hlt, hj, hb⟩
      · intro ⟨i₁, j₁⟩ h1 ⟨i₂, j₂⟩ h2 heq
        simp only [G, mem_filter, mem_univ, true_and] at h1 h2
        exact Prod.ext (h1.1.trans h2.1.symm) heq
      · intro j hj
        simp only [mem_filter, mem_univ, true_and] at hj
        exact ⟨(r₀, j), mem_filter.mpr ⟨mem_univ _, rfl, hj.2.1, hj.1, hj.2.2⟩, rfl⟩
    rw [hS₂, card_union_of_disjoint hdisj, hG_card]
  -- Step 2: dStarPair comparison for every i < j
  have hpair_eq : ∀ i j : Fin ℓ, i < j →
      dStarPair pos₀ A₁ B i j =
        dStarPair pos₀ A₂ B i j +
          if i = r₀ ∧ j ∉ insert r₀ I ∧ beats pos₀ A r₀ j then 1 else 0 := by
    intro i j hij
    by_cases hir : i = r₀
    · subst i
      have hjr : j ≠ r₀ := ne_of_gt hij
      have hA₁r : A₁ r₀ = A r₀ := by simp [A₁, hrI]
      have hA₂r : A₂ r₀ = A r₀ + 1 := by simp [A₂]
      have hA₂j : A₂ j = A₁ j := by simp [A₁, A₂, hjr]
      have hlen : B r₀ - A₁ r₀ = (B r₀ - A₂ r₀) + 1 := by omega
      unfold dStarPair
      rw [hlen, hA₁r, hA₂r, hA₂j]
      -- Split range ((B r₀ - (A r₀ + 1)) + 1) at t = 0 vs t = u + 1
      have hsplit :
          ((range ((B r₀ - (A r₀ + 1)) + 1)).filter fun t =>
            (A₁ j < A r₀ + t + 1 ∨ (A₁ j = A r₀ + t + 1 ∧ pos₀ j < pos₀ r₀)) ∧
            (A r₀ + t < B j ∨ (A r₀ + t = B j ∧ pos₀ r₀ < pos₀ j))).card =
          ((range (B r₀ - (A r₀ + 1))).filter fun u =>
            (A₁ j < (A r₀ + 1) + u + 1 ∨ (A₁ j = (A r₀ + 1) + u + 1 ∧ pos₀ j < pos₀ r₀)) ∧
            ((A r₀ + 1) + u < B j ∨ ((A r₀ + 1) + u = B j ∧ pos₀ r₀ < pos₀ j))).card +
          (if (A₁ j < A r₀ + 1 ∨ (A₁ j = A r₀ + 1 ∧ pos₀ j < pos₀ r₀)) ∧
              (A r₀ < B j ∨ (A r₀ = B j ∧ pos₀ r₀ < pos₀ j)) then 1 else 0) := by
        let P : ℕ → Prop := fun t =>
          (A₁ j < A r₀ + t + 1 ∨ (A₁ j = A r₀ + t + 1 ∧ pos₀ j < pos₀ r₀)) ∧
          (A r₀ + t < B j ∨ (A r₀ + t = B j ∧ pos₀ r₀ < pos₀ j))
        have hstep : (range ((B r₀ - (A r₀ + 1)) + 1)).filter P =
            (if P 0 then {0} else ∅) ∪ ((range (B r₀ - (A r₀ + 1))).filter (fun u => P (u + 1))).image Nat.succ := by
          ext t
          simp only [mem_union, mem_filter, mem_range, mem_image]
          cases t with
          | zero =>
            split_ifs with h0
            · simp [h0]
            · simp [h0]
          | succ u =>
            split_ifs with h0
            · simp only [mem_singleton, Nat.succ_ne_zero, false_or, Nat.succ_inj, exists_eq_right]
              exact ⟨fun ⟨h1, h2⟩ => ⟨by omega, h2⟩, fun ⟨h1, h2⟩ => ⟨by omega, h2⟩⟩
            · simp only [notMem_empty, false_or, Nat.succ_inj, exists_eq_right]
              exact ⟨fun ⟨h1, h2⟩ => ⟨by omega, h2⟩, fun ⟨h1, h2⟩ => ⟨by omega, h2⟩⟩
        have hdisj : Disjoint (if P 0 then ({0} : Finset ℕ) else ∅)
            (((range (B r₀ - (A r₀ + 1))).filter (fun u => P (u + 1))).image Nat.succ) := by
          split_ifs
          · simp
          · exact Finset.disjoint_empty_left _
        have hcard_eq : ((range ((B r₀ - (A r₀ + 1)) + 1)).filter P).card =
            ((range (B r₀ - (A r₀ + 1))).filter (fun u => P (u + 1))).card + if P 0 then 1 else 0 := by
          rw [hstep, card_union_of_disjoint hdisj, card_image_of_injective _ Nat.succ_injective, add_comm]
          congr 1
          split_ifs <;> simp
        have h1 :
            ((range (B r₀ - (A r₀ + 1))).filter fun u =>
              (A₁ j < (A r₀ + 1) + u + 1 ∨ (A₁ j = (A r₀ + 1) + u + 1 ∧ pos₀ j < pos₀ r₀)) ∧
              ((A r₀ + 1) + u < B j ∨ ((A r₀ + 1) + u = B j ∧ pos₀ r₀ < pos₀ j))) =
            (range (B r₀ - (A r₀ + 1))).filter (fun u => P (u + 1)) := by
          ext u
          simp only [mem_filter, mem_range, P, show (A r₀ + 1) + u = A r₀ + (u + 1) by omega]
        have h2 :
            ((A₁ j < A r₀ + 1 ∨ (A₁ j = A r₀ + 1 ∧ pos₀ j < pos₀ r₀)) ∧
              (A r₀ < B j ∨ (A r₀ = B j ∧ pos₀ r₀ < pos₀ j))) ↔ P 0 := by
          simp only [P, add_zero]
        change ((range ((B r₀ - (A r₀ + 1)) + 1)).filter P).card = _
        rw [h1]
        simpa only [h2] using hcard_eq
      rw [hsplit]
      congr 1
      -- Show P 0 ↔ j ∉ insert r₀ I ∧ beats pos₀ A r₀ j
      have hiff :
          ((A₁ j < A r₀ + 1 ∨ (A₁ j = A r₀ + 1 ∧ pos₀ j < pos₀ r₀)) ∧
            (A r₀ < B j ∨ (A r₀ = B j ∧ pos₀ r₀ < pos₀ j))) ↔
          (j ∉ insert r₀ I ∧ beats pos₀ A r₀ j) := by
        by_cases hjI : j ∈ I
        · have hmem : j ∈ insert r₀ I := mem_insert_of_mem hjI
          have hA₁j : A₁ j = A j + 1 := by simp [A₁, hjI]
          have hm := hmin j (hI j hjI) hjr
          rw [hA₁j]
          constructor
          · intro h; omega
          · intro h; exact (h.1 hmem).elim
        · have hnot : j ∉ insert r₀ I := by simp [hjr, hjI]
          have hA₁j : A₁ j = A j := by simp [A₁, hjI]
          rw [hA₁j]
          by_cases hABj : A j < B j
          · have hm := hmin j hABj hjr
            unfold beats
            constructor
            · intro h; exact ⟨hnot, by omega⟩
            · rintro ⟨_, hb⟩; omega
          · have heq : A j = B j := le_antisymm (hAB j) (not_lt.mp hABj)
            rw [← heq]
            unfold beats
            constructor
            · intro h; exact ⟨hnot, by omega⟩
            · rintro ⟨_, hb⟩; omega
      by_cases hcond : j ∉ insert r₀ I ∧ beats pos₀ A r₀ j
      · rw [if_pos (hiff.mpr hcond), if_pos ⟨rfl, hcond⟩]
      · rw [if_neg (fun h => hcond (hiff.mp h)), if_neg (fun h => hcond h.2)]
    · rw [if_neg (fun h => hir h.1), add_zero]
      by_cases hjr : j = r₀
      · subst j
        have hA₂i : A₂ i = A₁ i := by simp [A₁, A₂, hir]
        have hA₁r : A₁ r₀ = A r₀ := by simp [A₁, hrI]
        have hA₂r : A₂ r₀ = A r₀ + 1 := by simp [A₂]
        unfold dStarPair
        rw [hA₂i, hA₁r, hA₂r]
        congr 1
        ext t
        simp only [mem_filter, mem_range]
        constructor
        · rintro ⟨ht, h1, h2⟩
          refine ⟨ht, ?_, h2⟩
          have hltAB : A i < B i := by
            have : A i ≤ A₁ i := by simp [A₁]
            omega
          have hm := hmin i hltAB hir
          have : A i ≤ A₁ i := by simp [A₁]
          omega
        · rintro ⟨ht, h1, h2⟩
          refine ⟨ht, ?_, h2⟩
          omega
      · have hA₂i : A₂ i = A₁ i := by simp [A₁, A₂, hir]
        have hA₂j : A₂ j = A₁ j := by simp [A₁, A₂, hjr]
        unfold dStarPair
        rw [hA₂i, hA₂j]
  -- Step 3: sum hpair_eq over all i < j
  have hd_diff :
      dStar pos₀ A₁ B =
        dStar pos₀ A₂ B +
          (univ.filter fun j : Fin ℓ => r₀ < j ∧ j ∉ insert r₀ I ∧ beats pos₀ A r₀ j).card := by
    unfold dStar
    calc
      (∑ i : Fin ℓ, ∑ j : Fin ℓ, if i < j then dStarPair pos₀ A₁ B i j else 0)
          = ∑ i : Fin ℓ, ∑ j : Fin ℓ,
              ((if i < j then dStarPair pos₀ A₂ B i j else 0) +
                (if i = r₀ ∧ r₀ < j ∧ j ∉ insert r₀ I ∧ beats pos₀ A r₀ j then 1 else 0)) := by
            refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
            by_cases hij : i < j
            · rw [if_pos hij, if_pos hij, hpair_eq i j hij]
              by_cases hir : i = r₀
              · subst hir; simp [hij]
              · simp [hir]
            · rw [if_neg hij, if_neg hij]
              have hnot : ¬ (i = r₀ ∧ r₀ < j ∧ j ∉ insert r₀ I ∧ beats pos₀ A r₀ j) := by
                rintro ⟨rfl, hlt, _⟩; exact hij hlt
              rw [if_neg hnot, add_zero]
      _ = (∑ i : Fin ℓ, ∑ j : Fin ℓ, if i < j then dStarPair pos₀ A₂ B i j else 0) +
          ∑ i : Fin ℓ, ∑ j : Fin ℓ,
            if i = r₀ ∧ r₀ < j ∧ j ∉ insert r₀ I ∧ beats pos₀ A r₀ j then 1 else 0 := by
            simp_rw [sum_add_distrib]
      _ = dStar pos₀ A₂ B +
          (univ.filter fun j : Fin ℓ => r₀ < j ∧ j ∉ insert r₀ I ∧ beats pos₀ A r₀ j).card := by
            congr 1
            have hsingle : ∀ i : Fin ℓ,
                (∑ j : Fin ℓ, if i = r₀ ∧ r₀ < j ∧ j ∉ insert r₀ I ∧ beats pos₀ A r₀ j then 1 else 0) =
                if i = r₀ then
                  (univ.filter fun j : Fin ℓ => r₀ < j ∧ j ∉ insert r₀ I ∧ beats pos₀ A r₀ j).card
                else 0 := by
              intro i
              by_cases hir : i = r₀
              · subst i
                rw [if_pos rfl, Finset.card_filter]
                refine sum_congr rfl fun j _ => by simp only [true_and]
              · simp [hir]
            simp_rw [hsingle]
            simp
  change blockDinv pos₀ A I + dStar pos₀ A₁ B = blockDinv pos₀ A (insert r₀ I) + dStar pos₀ A₂ B
  omega

/-- Toggle-involution recurrence for `Hn` (`n ≥ 1`), eliminating car words and inclusion–exclusion. -/
theorem Hn_recurrence {ℓ : ℕ} {pos₀ : Vec ℓ} (hinj : Function.Injective pos₀)
    {n : ℕ} (hn : 1 ≤ n) (A B : Vec ℓ) (hsum : vecSum B = vecSum A + n) :
    Hn pos₀ n A B =
      ∑ k ∈ Icc 1 n, (-1 : Poly) ^ (k - 1) *
        ∑ I ∈ (univ : Finset (Fin ℓ)).powersetCard k,
          Tvar ^ blockDinv pos₀ A I * Hn pos₀ (n - k) (A + ind I) B := by
  by_cases hAB : A ≤ B
  · -- Define D = {r | A r < B r}; since n ≥ 1, D is nonempty!
    let D : Finset (Fin ℓ) := univ.filter fun r => A r < B r
    have hDne : D.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have heq : A = B := by
        ext r
        have hnot : r ∉ D := hempty ▸ notMem_empty r
        simp only [D, mem_filter, mem_univ, true_and, not_lt] at hnot
        exact le_antisymm (hAB r) hnot
      subst heq; omega
    -- Pick r₀ ∈ D minimizing M * A r + pos₀ r where M = univ.sup pos₀ + 1
    let M : ℕ := univ.sup pos₀ + 1
    let key : Fin ℓ → ℕ := fun r => M * A r + pos₀ r
    obtain ⟨r₀, hr₀D, hmin_key⟩ := Finset.exists_min_image D key hDne
    have hr₀ : A r₀ < B r₀ := (mem_filter.mp hr₀D).2
    have hmin : ∀ r : Fin ℓ, A r < B r → r ≠ r₀ →
        A r₀ < A r ∨ (A r₀ = A r ∧ pos₀ r₀ < pos₀ r) := by
      intro r hr hne
      have hk := hmin_key r (mem_filter.mpr ⟨mem_univ r, hr⟩)
      have hp1 : pos₀ r₀ < M := Nat.lt_succ_of_le (Finset.le_sup (f := pos₀) (mem_univ r₀))
      have hp2 : pos₀ r < M := Nat.lt_succ_of_le (Finset.le_sup (f := pos₀) (mem_univ r))
      have hpne : pos₀ r₀ ≠ pos₀ r := fun h => hne (hinj h).symm
      dsimp only [key] at hk
      by_cases hlt : A r₀ < A r
      · exact Or.inl hlt
      · by_cases heq : A r₀ = A r
        · exact Or.inr ⟨heq, by rw [heq] at hk; omega⟩
        · have : A r + 1 ≤ A r₀ := by omega
          have hmul : M * (A r + 1) ≤ M * A r₀ := Nat.mul_le_mul_left M this
          rw [Nat.mul_add, mul_one] at hmul
          omega
    -- Total alternating sum over I ∈ D.powerset vanishes by toggling r₀!
    have halt_zero :
        (∑ I ∈ D.powerset, (-1 : Poly) ^ I.card *
          Tvar ^ (blockDinv pos₀ A I + dStar pos₀ (A + ind I) B)) = 0 := by
      let P₀ := D.powerset.filter fun I => r₀ ∉ I
      let P₁ := D.powerset.filter fun I => r₀ ∈ I
      have hpart : D.powerset = P₀ ∪ P₁ := by
        ext I; simp only [P₀, P₁, mem_union, mem_filter]; tauto
      have hdisj : Disjoint P₀ P₁ := by
        rw [Finset.disjoint_left]; intro I h0 h1
        exact (mem_filter.mp h0).2 (mem_filter.mp h1).2
      rw [hpart, sum_union hdisj]
      have hbij :
          (∑ I ∈ P₁, (-1 : Poly) ^ I.card *
            Tvar ^ (blockDinv pos₀ A I + dStar pos₀ (A + ind I) B)) =
          -(∑ I ∈ P₀, (-1 : Poly) ^ I.card *
            Tvar ^ (blockDinv pos₀ A I + dStar pos₀ (A + ind I) B)) := by
        rw [← Finset.sum_neg_distrib]
        symm
        refine Finset.sum_bij (fun I _ => insert r₀ I) ?_ ?_ ?_ ?_
        · intro I hI
          simp only [P₀, P₁, mem_filter, mem_powerset] at hI ⊢
          exact ⟨Finset.insert_subset hr₀D hI.1, mem_insert_self r₀ I⟩
        · intro I₁ h1 I₂ h2 heq
          have h1n := (mem_filter.mp h1).2
          have h2n := (mem_filter.mp h2).2
          have := congrArg (fun S => S.erase r₀) heq
          simpa [erase_insert h1n, erase_insert h2n] using this
        · intro J hJ
          simp only [P₀, P₁, mem_filter, mem_powerset] at hJ
          refine ⟨J.erase r₀, ?_, insert_erase hJ.2⟩
          simp only [P₀, mem_filter, mem_powerset]
          exact ⟨(erase_subset r₀ J).trans hJ.1, notMem_erase r₀ J⟩
        · intro I hI
          simp only [P₀, mem_filter, mem_powerset] at hI
          have hI_lt : ∀ r ∈ I, A r < B r := fun r hr => (mem_filter.mp (hI.1 hr)).2
          rw [card_insert_of_notMem hI.2, pow_succ,
            ← toggle_dinv_eq hinj hAB hr₀ hmin hI_lt hI.2]
          ring
      rw [hbij, add_neg_cancel]
    -- Re-express halt_zero by grouping by k = I.card (k = 0 vs 1 ≤ k ≤ n)
    have hD_card : ∀ I ∈ D.powerset, I.card ≤ n := by
      intro I hI
      have hsub : A + ind I ≤ B := by
        intro r
        by_cases hr : r ∈ I
        · have := (mem_filter.mp (mem_powerset.mp hI hr)).2; simp [hr]; omega
        · have := hAB r; simp [hr]; omega
      have hle : vecSum (A + ind I) ≤ vecSum B := Finset.sum_le_sum fun r _ => hsub r
      rw [vecSum_add, vecSum_ind] at hle
      omega
    have hsplit_k :
        (∑ I ∈ D.powerset, (-1 : Poly) ^ I.card *
          Tvar ^ (blockDinv pos₀ A I + dStar pos₀ (A + ind I) B)) =
        Hn pos₀ n A B -
          ∑ k ∈ Icc 1 n, (-1 : Poly) ^ (k - 1) *
            ∑ I ∈ (univ : Finset (Fin ℓ)).powersetCard k,
              Tvar ^ blockDinv pos₀ A I * Hn pos₀ (n - k) (A + ind I) B := by
      -- Partition D.powerset by cardinality in range (n + 1)
      have hfiber :
          (∑ I ∈ D.powerset, (-1 : Poly) ^ I.card *
            Tvar ^ (blockDinv pos₀ A I + dStar pos₀ (A + ind I) B)) =
          ∑ k ∈ range (n + 1),
            ∑ I ∈ D.powerset.filter (fun I => I.card = k),
              (-1 : Poly) ^ I.card * Tvar ^ (blockDinv pos₀ A I + dStar pos₀ (A + ind I) B) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := range (n + 1))]
        intro I hI; exact mem_range.mpr (Nat.lt_succ_of_le (hD_card I hI))
      rw [hfiber, sum_range_succ']
      -- k = 0 term is Hn pos₀ n A B
      have hk0 :
          (∑ I ∈ D.powerset.filter (fun I => I.card = 0),
            (-1 : Poly) ^ I.card * Tvar ^ (blockDinv pos₀ A I + dStar pos₀ (A + ind I) B)) =
          Hn pos₀ n A B := by
        have hfilt0 : D.powerset.filter (fun I => I.card = 0) = {∅} := by
          ext I
          simp only [mem_filter, mem_powerset, mem_singleton, Finset.card_eq_zero]
          exact ⟨fun h => h.2, fun h => ⟨h ▸ empty_subset D, h⟩⟩
        rw [hfilt0, sum_singleton, card_empty, pow_zero, one_mul, blockDinv_empty, zero_add,
          ind_empty, add_zero, Hn, if_pos ⟨hAB, hsum⟩]
      rw [hk0, add_comm]
      -- k = j + 1 (0 ≤ j < n) corresponds to k ∈ Icc 1 n
      have hrest :
          (∑ j ∈ range n,
            ∑ I ∈ D.powerset.filter (fun I => I.card = j + 1),
              (-1 : Poly) ^ I.card * Tvar ^ (blockDinv pos₀ A I + dStar pos₀ (A + ind I) B)) =
          -(∑ k ∈ Icc 1 n, (-1 : Poly) ^ (k - 1) *
            ∑ I ∈ (univ : Finset (Fin ℓ)).powersetCard k,
              Tvar ^ blockDinv pos₀ A I * Hn pos₀ (n - k) (A + ind I) B) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
        · intro j hj; simp only [mem_range] at hj; simp only [mem_Icc]; omega
        · intro a _ b _ h; omega
        · intro k hk; simp only [mem_Icc] at hk; exact ⟨k - 1, mem_range.mpr (by omega), by omega⟩
        · intro j hj
          have hjn : j + 1 ≤ n := by simp only [mem_range] at hj; omega
          simp only [Nat.add_sub_cancel]
          have hsign : (-1 : Poly) ^ (j + 1) = -((-1 : Poly) ^ j) := by rw [pow_succ]; ring
          rw [← neg_mul, ← hsign, mul_sum]
          -- Match filter on D.powerset with powersetCard (j+1) using Hn support!
          have hsub_iff : ∀ I : Finset (Fin ℓ), I.card = j + 1 →
              (I ⊆ D ↔ A + ind I ≤ B) := by
            intro I _
            constructor
            · intro hID r
              by_cases hr : r ∈ I
              · have := (mem_filter.mp (hID hr)).2; simp [hr]; omega
              · have := hAB r; simp [hr]; omega
            · intro hle r hr
              have := hle r; simp only [Pi.add_apply, ind_apply, if_pos hr] at this
              exact mem_filter.mpr ⟨mem_univ r, by omega⟩
          symm
          calc
            (∑ I ∈ (univ : Finset (Fin ℓ)).powersetCard (j + 1),
              (-1 : Poly) ^ (j + 1) * (Tvar ^ blockDinv pos₀ A I * Hn pos₀ (n - (j + 1)) (A + ind I) B))
                = ∑ I ∈ ((univ : Finset (Fin ℓ)).powersetCard (j + 1)).filter (fun I => I ⊆ D),
                    (-1 : Poly) ^ (j + 1) * (Tvar ^ blockDinv pos₀ A I * Hn pos₀ (n - (j + 1)) (A + ind I) B) := by
                  symm
                  apply Finset.sum_subset (filter_subset _ _)
                  intro I hI hnot
                  have hcard : I.card = j + 1 := (mem_powersetCard.mp hI).2
                  have hnle : ¬ (A + ind I ≤ B) := fun h =>
                    hnot (mem_filter.mpr ⟨hI, (hsub_iff I hcard).mpr h⟩)
                  simp [Hn, hnle]
            _ = ∑ I ∈ D.powerset.filter (fun I => I.card = j + 1),
                  (-1 : Poly) ^ I.card * Tvar ^ (blockDinv pos₀ A I + dStar pos₀ (A + ind I) B) := by
                  have hseteq :
                      ((univ : Finset (Fin ℓ)).powersetCard (j + 1)).filter (fun I => I ⊆ D) =
                      D.powerset.filter (fun I => I.card = j + 1) := by
                    ext I; simp only [mem_filter, mem_powersetCard, mem_powerset, subset_univ, true_and]; tauto
                  rw [hseteq]
                  refine sum_congr rfl fun I hI => ?_
                  simp only [mem_filter, mem_powerset] at hI
                  have hle : A + ind I ≤ B := (hsub_iff I hI.2).mp hI.1
                  have hsumI : vecSum B = vecSum (A + ind I) + (n - (j + 1)) := by
                    rw [vecSum_add, vecSum_ind, hI.2]; omega
                  rw [hI.2, Hn, if_pos ⟨hle, hsumI⟩, pow_add Tvar]
      rw [hrest, sub_eq_add_neg, add_comm]
    rw [hsplit_k] at halt_zero
    exact sub_eq_zero.mp halt_zero
  · -- Case ¬(A ≤ B): both sides are 0
    rw [Hn, if_neg (fun h => hAB h.1)]
    symm
    apply Finset.sum_eq_zero
    intro k _
    have hz : (∑ I ∈ (univ : Finset (Fin ℓ)).powersetCard k,
        Tvar ^ blockDinv pos₀ A I * Hn pos₀ (n - k) (A + ind I) B) = 0 := by
      apply Finset.sum_eq_zero
      intro I _
      have hnle : ¬ (A + ind I ≤ B) := fun h => hAB (fun r => le_trans (Nat.le_add_right _ _) (h r))
      simp [Hn, hnle]
    rw [hz, mul_zero]

/-- Elementary alternating subset identity: for nonempty `S`, `∑_{k=1}^{|S|} (-1)^{k-1} C(|S|, k) = 1`. -/
private lemma alternating_nonempty_powerset {ℓ : ℕ} {S : Finset (Fin ℓ)} (hS : S.Nonempty) :
    (∑ k ∈ Icc 1 S.card, (-1 : Poly) ^ (k - 1) * ((S.powersetCard k).card : Poly)) = 1 := by
  have hzero : (∑ J ∈ S.powerset, (-1 : Poly) ^ J.card) = 0 := by
    obtain ⟨a, ha⟩ := hS
    let P₀ := S.powerset.filter fun J => a ∉ J
    let P₁ := S.powerset.filter fun J => a ∈ J
    have hpart : S.powerset = P₀ ∪ P₁ := by ext J; simp only [P₀, P₁, mem_union, mem_filter]; tauto
    have hdisj : Disjoint P₀ P₁ := by
      rw [Finset.disjoint_left]; intro J h0 h1
      exact (mem_filter.mp h0).2 (mem_filter.mp h1).2
    rw [hpart, sum_union hdisj]
    have hbij : (∑ J ∈ P₁, (-1 : Poly) ^ J.card) = -(∑ J ∈ P₀, (-1 : Poly) ^ J.card) := by
      rw [← Finset.sum_neg_distrib]; symm
      refine Finset.sum_bij (fun J _ => insert a J) ?_ ?_ ?_ ?_
      · intro J hJ; simp only [P₀, P₁, mem_filter, mem_powerset] at hJ ⊢
        exact ⟨insert_subset ha hJ.1, mem_insert_self a J⟩
      · intro J₁ h1 J₂ h2 heq
        have := congrArg (fun T => T.erase a) heq
        simpa [erase_insert (mem_filter.mp h1).2, erase_insert (mem_filter.mp h2).2] using this
      · intro J hJ; simp only [P₀, P₁, mem_filter, mem_powerset] at hJ
        exact ⟨J.erase a, by simp only [P₀, mem_filter, mem_powerset]; exact ⟨(erase_subset a J).trans hJ.1, notMem_erase a J⟩,
          insert_erase hJ.2⟩
      · intro J hJ; rw [card_insert_of_notMem (mem_filter.mp hJ).2, pow_succ]; ring
    rw [hbij, add_neg_cancel]
  have hfiber : (∑ J ∈ S.powerset, (-1 : Poly) ^ J.card) =
      ∑ k ∈ range (S.card + 1), ∑ J ∈ S.powersetCard k, (-1 : Poly) ^ k := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := range (S.card + 1))]
    · refine sum_congr rfl fun k _ => ?_
      have heq : S.powerset.filter (fun J => J.card = k) = S.powersetCard k := by
        ext J; simp [mem_powersetCard, mem_powerset]
      rw [heq]
      exact sum_congr rfl fun J hJ => by rw [(mem_powersetCard.mp hJ).2]
    · intro J hJ; exact mem_range.mpr (Nat.lt_succ_of_le (card_le_card (mem_powerset.mp hJ)))
  rw [hfiber, sum_range_succ'] at hzero
  simp only [powersetCard_zero, sum_singleton, pow_zero] at hzero
  have hrest :
      (∑ j ∈ range S.card, ∑ _J ∈ S.powersetCard (j + 1), (-1 : Poly) ^ (j + 1)) =
      -(∑ k ∈ Icc 1 S.card, (-1 : Poly) ^ (k - 1) * ((S.powersetCard k).card : Poly)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
    · intro j hj; simp only [mem_range] at hj; simp only [mem_Icc]; omega
    · intro a _ b _ h; omega
    · intro k hk; simp only [mem_Icc] at hk; exact ⟨k - 1, mem_range.mpr (by omega), by omega⟩
    · intro j _
      simp only [Nat.add_sub_cancel, sum_const, nsmul_eq_mul, pow_succ]
      ring
  rw [hrest] at hzero
  linear_combination -hzero

/-- Lemma M7b (`Hn_intertwine`): intertwining `Hn` with `L` via `Hn_recurrence` and `phi_eq`. -/
theorem Hn_intertwine {ℓ : ℕ} {pos₀ : Vec ℓ} (hinj : Function.Injective pos₀) :
    ∀ n (A v : Vec ℓ),
      (∑ Z ∈ wordsFinset ℓ (vecSum A + n), Hn pos₀ n A Z * L ℓ pos₀ Z v) =
        ∑ ρ ∈ wordsFinset ℓ n, if ρ ≤ v then L ℓ pos₀ A (v - ρ) else 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro A v
    cases n with
    | zero =>
      simp only [add_zero]
      have hL : (∑ Z ∈ wordsFinset ℓ (vecSum A), Hn pos₀ 0 A Z * L ℓ pos₀ Z v) = L ℓ pos₀ A v := by
        rw [Finset.sum_eq_single A]
        · rw [Hn_zero, if_pos rfl, one_mul]
        · intro Z _ hne; rw [Hn_zero, if_neg hne, zero_mul]
        · intro hnot; exact (hnot (mem_wordsFinset.mpr rfl)).elim
      have hR : (∑ ρ ∈ wordsFinset ℓ 0, if ρ ≤ v then L ℓ pos₀ A (v - ρ) else 0) = L ℓ pos₀ A v := by
        have h0 : wordsFinset ℓ 0 = {0} := by
          ext ρ
          simp only [mem_wordsFinset, mem_singleton]
          constructor
          · intro h; ext i; unfold vecSum at h; exact Finset.sum_eq_zero_iff.mp h i (mem_univ i)
          · rintro rfl; exact vecSum_zero
        have h0v : (0 : Vec ℓ) ≤ v := fun _ => Nat.zero_le _
        rw [h0, sum_singleton, if_pos h0v, tsub_zero]
      rw [hL, hR]
    | succ m =>
      let n := m + 1
      have hn1 : 1 ≤ n := Nat.succ_pos m
      -- Substitute Hn_recurrence on LHS
      have hstep1 :
          (∑ Z ∈ wordsFinset ℓ (vecSum A + n), Hn pos₀ n A Z * L ℓ pos₀ Z v) =
          ∑ k ∈ Icc 1 n, (-1 : Poly) ^ (k - 1) *
            ∑ I ∈ (univ : Finset (Fin ℓ)).powersetCard k,
              Tvar ^ blockDinv pos₀ A I *
                ∑ Z ∈ wordsFinset ℓ (vecSum (A + ind I) + (n - k)),
                  Hn pos₀ (n - k) (A + ind I) Z * L ℓ pos₀ Z v := by
        have hrew :
            (∑ Z ∈ wordsFinset ℓ (vecSum A + n), Hn pos₀ n A Z * L ℓ pos₀ Z v) =
            ∑ Z ∈ wordsFinset ℓ (vecSum A + n),
              ∑ k ∈ Icc 1 n, (-1 : Poly) ^ (k - 1) *
                ∑ I ∈ (univ : Finset (Fin ℓ)).powersetCard k,
                  Tvar ^ blockDinv pos₀ A I * (Hn pos₀ (n - k) (A + ind I) Z * L ℓ pos₀ Z v) := by
          refine sum_congr rfl fun Z hZ => ?_
          rw [Hn_recurrence hinj hn1 A Z (mem_wordsFinset.mp hZ), sum_mul]
          refine sum_congr rfl fun k _ => ?_
          rw [mul_assoc, sum_mul]
          refine congrArg _ (sum_congr rfl fun I _ => by ring)
        rw [hrew, sum_comm]
        refine sum_congr rfl fun k hk => ?_
        rw [← mul_sum]
        congr 1
        rw [sum_comm]
        refine sum_congr rfl fun I hI => ?_
        rw [← mul_sum]
        have hk_le : k ≤ n := (mem_Icc.mp hk).2
        have hcard : I.card = k := (mem_powersetCard.mp hI).2
        have hsum_eq : vecSum (A + ind I) + (n - k) = vecSum A + n := by
          rw [vecSum_add, vecSum_ind, hcard]; omega
        rw [hsum_eq]
      rw [hstep1]
      -- Apply IH to each n - k < n, swap sums, apply phi_eq!
      have hstep2 :
          (∑ k ∈ Icc 1 n, (-1 : Poly) ^ (k - 1) *
            ∑ I ∈ (univ : Finset (Fin ℓ)).powersetCard k,
              Tvar ^ blockDinv pos₀ A I *
                ∑ Z ∈ wordsFinset ℓ (vecSum (A + ind I) + (n - k)),
                  Hn pos₀ (n - k) (A + ind I) Z * L ℓ pos₀ Z v) =
          ∑ k ∈ Icc 1 n, (-1 : Poly) ^ (k - 1) *
            ∑ ρ' ∈ wordsFinset ℓ (n - k),
              if ρ' ≤ v then
                ∑ J ∈ (univ : Finset (Fin ℓ)).powersetCard k,
                  if ind J ≤ v - ρ' then L ℓ pos₀ A ((v - ρ') - ind J) else 0
              else 0 := by
        refine sum_congr rfl fun k hk => ?_
        congr 1
        have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
        have hlt : n - k < n := by omega
        calc
          (∑ I ∈ (univ : Finset (Fin ℓ)).powersetCard k,
              Tvar ^ blockDinv pos₀ A I *
                ∑ Z ∈ wordsFinset ℓ (vecSum (A + ind I) + (n - k)),
                  Hn pos₀ (n - k) (A + ind I) Z * L ℓ pos₀ Z v)
              = ∑ I ∈ (univ : Finset (Fin ℓ)).powersetCard k,
                  ∑ ρ' ∈ wordsFinset ℓ (n - k),
                    if ρ' ≤ v then Tvar ^ blockDinv pos₀ A I * L ℓ pos₀ (A + ind I) (v - ρ') else 0 := by
                refine sum_congr rfl fun I _ => ?_
                rw [ih (n - k) hlt (A + ind I) v, mul_sum]
                refine sum_congr rfl fun ρ' _ => by split_ifs <;> simp
          _ = ∑ ρ' ∈ wordsFinset ℓ (n - k),
                if ρ' ≤ v then
                  ∑ I ∈ (univ : Finset (Fin ℓ)).powersetCard k,
                    Tvar ^ blockDinv pos₀ A I * L ℓ pos₀ (A + ind I) (v - ρ')
                else 0 := by
                rw [sum_comm]
                refine sum_congr rfl fun ρ' _ => by by_cases h : ρ' ≤ v <;> simp [h]
          _ = ∑ ρ' ∈ wordsFinset ℓ (n - k),
                if ρ' ≤ v then
                  ∑ J ∈ (univ : Finset (Fin ℓ)).powersetCard k,
                    if ind J ≤ v - ρ' then L ℓ pos₀ A ((v - ρ') - ind J) else 0
                else 0 := by
                refine sum_congr rfl fun ρ' _ => ?_
                split_ifs with hle
                · exact phi_eq hinj A (v - ρ') k
                · rfl
      rw [hstep2]
      -- Re-index (ρ', J) -> ρ = ρ' + ind J and group by ρ ∈ wordsFinset ℓ n!
      have hreidx : ∀ k ∈ Icc 1 n,
          (∑ ρ' ∈ wordsFinset ℓ (n - k),
            if ρ' ≤ v then
              ∑ J ∈ (univ : Finset (Fin ℓ)).powersetCard k,
                if ind J ≤ v - ρ' then L ℓ pos₀ A ((v - ρ') - ind J) else 0
            else 0) =
          ∑ ρ ∈ wordsFinset ℓ n,
            if ρ ≤ v then
              (((univ.filter fun i : Fin ℓ => 0 < ρ i).powersetCard k).card : Poly) *
                L ℓ pos₀ A (v - ρ)
            else 0 := by
        intro k hk
        have hkn : k ≤ n := (mem_Icc.mp hk).2
        -- Rewrite LHS as sum over pairs (ρ', J) with ρ' ≤ v and ind J ≤ v - ρ'
        have hLHS_sigma :
            (∑ ρ' ∈ wordsFinset ℓ (n - k),
              if ρ' ≤ v then
                ∑ J ∈ (univ : Finset (Fin ℓ)).powersetCard k,
                  if ind J ≤ v - ρ' then L ℓ pos₀ A ((v - ρ') - ind J) else 0
              else 0) =
            ∑ p ∈ ((wordsFinset ℓ (n - k) ×ˢ (univ : Finset (Fin ℓ)).powersetCard k).filter
              fun p => p.1 ≤ v ∧ ind p.2 ≤ v - p.1), L ℓ pos₀ A (v - (p.1 + ind p.2)) := by
          rw [sum_filter, sum_product]
          refine sum_congr rfl fun ρ' _ => ?_
          by_cases h1 : ρ' ≤ v
          · rw [if_pos h1]
            refine sum_congr rfl fun J _ => ?_
            by_cases h2 : ind J ≤ v - ρ'
            · rw [if_pos h2, if_pos ⟨h1, h2⟩]
              congr 1; ext i; simp only [Pi.sub_apply, Pi.add_apply]; omega
            · rw [if_neg h2, if_neg (fun h => h2 h.2)]
          · rw [if_neg h1]
            symm; apply Finset.sum_eq_zero; intro J _; rw [if_neg (fun h => h1 h.1)]
        -- Rewrite RHS as sum over pairs (ρ, J) with ρ ≤ v and J ⊆ supp(ρ), |J| = k
        have hRHS_sigma :
            (∑ ρ ∈ wordsFinset ℓ n,
              if ρ ≤ v then
                (((univ.filter fun i : Fin ℓ => 0 < ρ i).powersetCard k).card : Poly) *
                  L ℓ pos₀ A (v - ρ)
              else 0) =
            ∑ q ∈ ((wordsFinset ℓ n ×ˢ (univ : Finset (Fin ℓ)).powersetCard k).filter
              fun q => q.1 ≤ v ∧ ind q.2 ≤ q.1), L ℓ pos₀ A (v - q.1) := by
          rw [sum_filter, sum_product]
          refine sum_congr rfl fun ρ _ => ?_
          by_cases h1 : ρ ≤ v
          · rw [if_pos h1]
            have hcard_eq :
                ((univ.filter fun i : Fin ℓ => 0 < ρ i).powersetCard k).card =
                (((univ : Finset (Fin ℓ)).powersetCard k).filter fun J => ind J ≤ ρ).card := by
              congr 1; ext J
              simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
              constructor
              · rintro ⟨hJ, hc⟩
                refine ⟨hc, fun i => ?_⟩
                by_cases hi : i ∈ J
                · have := (mem_filter.mp (hJ hi)).2; simp [hi]; omega
                · simp [hi]
              · rintro ⟨hc, hle⟩
                refine ⟨fun i hi => mem_filter.mpr ⟨mem_univ i, ?_⟩, hc⟩
                have := hle i; simp only [ind_apply, if_pos hi] at this; omega
            rw [hcard_eq, ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
            refine sum_congr rfl fun J _ => by by_cases h2 : ind J ≤ ρ <;> simp [h1, h2]
          · rw [if_neg h1]
            symm; apply Finset.sum_eq_zero; intro J _; rw [if_neg (fun h => h1 h.1)]
        rw [hLHS_sigma, hRHS_sigma]
        refine Finset.sum_bij (fun p _ => (p.1 + ind p.2, p.2)) ?_ ?_ ?_ ?_
        · intro ⟨ρ', J⟩ hp
          simp only [mem_filter, mem_product, mem_wordsFinset, mem_powersetCard, subset_univ,
            true_and] at hp ⊢
          refine ⟨⟨by rw [vecSum_add, vecSum_ind, hp.1.1, hp.1.2]; omega, hp.1.2⟩, ?_, ?_⟩
          · intro i; have h1 : ρ' i ≤ v i := hp.2.1 i; have h2 : ind J i ≤ (v - ρ') i := hp.2.2 i
            simp only [Pi.add_apply, Pi.sub_apply, ind_apply] at h2 ⊢; omega
          · intro i; exact Nat.le_add_left _ _
        · intro ⟨ρ₁, J₁⟩ _ ⟨ρ₂, J₂⟩ _ heq
          simp only [Prod.mk.injEq] at heq
          rcases heq with ⟨hadd, rfl⟩
          have hρ : ρ₁ = ρ₂ := by
            ext i; have := congrFun hadd i; simp only [Pi.add_apply] at this; omega
          exact Prod.ext hρ rfl
        · intro ⟨ρ, J⟩ hq
          simp only [mem_filter, mem_product, mem_wordsFinset, mem_powersetCard, subset_univ,
            true_and] at hq
          refine ⟨(ρ - ind J, J), ?_, ?_⟩
          · simp only [mem_filter, mem_product, mem_wordsFinset, mem_powersetCard, subset_univ,
              true_and]
            refine ⟨⟨by have hsub := vecSum_sub hq.2.2; rw [vecSum_ind, hq.1.1, hq.1.2] at hsub; omega, hq.1.2⟩, ?_, ?_⟩
            · intro i; have h1 : ρ i ≤ v i := hq.2.1 i; simp only [Pi.sub_apply]; omega
            · intro i; have h1 : ρ i ≤ v i := hq.2.1 i; have h2 : ind J i ≤ ρ i := hq.2.2 i
              simp only [Pi.sub_apply, ind_apply] at h2 ⊢; omega
          · refine Prod.ext ?_ rfl
            ext i; have h2 : ind J i ≤ ρ i := hq.2.2 i
            simp only [Pi.add_apply, Pi.sub_apply, ind_apply] at h2 ⊢; omega
        · intro _ _; rfl
      calc
        (∑ k ∈ Icc 1 n, (-1 : Poly) ^ (k - 1) *
            ∑ ρ' ∈ wordsFinset ℓ (n - k),
              if ρ' ≤ v then
                ∑ J ∈ (univ : Finset (Fin ℓ)).powersetCard k,
                  if ind J ≤ v - ρ' then L ℓ pos₀ A ((v - ρ') - ind J) else 0
              else 0)
            = ∑ k ∈ Icc 1 n, ∑ ρ ∈ wordsFinset ℓ n,
                if ρ ≤ v then
                  ((-1 : Poly) ^ (k - 1) *
                    (((univ.filter fun i : Fin ℓ => 0 < ρ i).powersetCard k).card : Poly)) *
                    L ℓ pos₀ A (v - ρ)
                else 0 := by
              refine sum_congr rfl fun k hk => ?_
              rw [hreidx k hk, mul_sum]
              refine sum_congr rfl fun ρ _ => by split_ifs <;> ring
        _ = ∑ ρ ∈ wordsFinset ℓ n,
              if ρ ≤ v then
                (∑ k ∈ Icc 1 n, (-1 : Poly) ^ (k - 1) *
                  (((univ.filter fun i : Fin ℓ => 0 < ρ i).powersetCard k).card : Poly)) *
                  L ℓ pos₀ A (v - ρ)
              else 0 := by
              rw [sum_comm]
              refine sum_congr rfl fun ρ _ => by by_cases h : ρ ≤ v <;> simp [h, sum_mul]
        _ = ∑ ρ ∈ wordsFinset ℓ n, if ρ ≤ v then L ℓ pos₀ A (v - ρ) else 0 := by
              refine sum_congr rfl fun ρ hρ => ?_
              split_ifs with hle
              · set S := univ.filter fun i : Fin ℓ => 0 < ρ i
                have hSne : S.Nonempty := by
                  by_contra hempty
                  rw [Finset.not_nonempty_iff_eq_empty] at hempty
                  have hz : vecSum ρ = 0 := by
                    apply Finset.sum_eq_zero; intro i _
                    have hnot : i ∉ S := hempty ▸ notMem_empty i
                    simp only [S, mem_filter, mem_univ, true_and, not_lt, Nat.le_zero] at hnot
                    exact hnot
                  have := mem_wordsFinset.mp hρ; omega
                have hScard_le : S.card ≤ n := by
                  calc
                    S.card = ∑ _i ∈ S, 1 := by simp
                    _ ≤ ∑ i ∈ S, ρ i := Finset.sum_le_sum fun i hi => (mem_filter.mp hi).2
                    _ ≤ ∑ i : Fin ℓ, ρ i := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
                    _ = n := mem_wordsFinset.mp hρ
                have hcut :
                    (∑ k ∈ Icc 1 n, (-1 : Poly) ^ (k - 1) * ((S.powersetCard k).card : Poly)) =
                    ∑ k ∈ Icc 1 S.card, (-1 : Poly) ^ (k - 1) * ((S.powersetCard k).card : Poly) := by
                  symm
                  apply Finset.sum_subset (fun k hk => mem_Icc.mpr ⟨(mem_Icc.mp hk).1, le_trans (mem_Icc.mp hk).2 hScard_le⟩)
                  intro k hk hnot
                  have hgt : S.card < k := by
                    simp only [mem_Icc] at hk hnot; omega
                  simp [Finset.powersetCard_eq_empty.mpr hgt]
                rw [hcut, alternating_nonempty_powerset hSne, one_mul]
              · rfl

/-! ### Module M7c: Bijection `triPaths r (m+1) k ↔ validAreaVecs r m k` and `dStar = good` -/

/-- Valid area vectors `A : Vec m` corresponding to paths in `triPaths r (m + 1) k`. -/
def validAreaVecs (r m k : ℕ) : Finset (Vec m) :=
  (Fintype.piFinset fun i : Fin m => range (lineH r (m + 1) k (i.val + 1) + 1)).filter
    fun A => snocVec A 0 ≤ bVec r (m + 1) k + consVec 0 A

lemma mem_validAreaVecs {r m k : ℕ} {A : Vec m} :
    A ∈ validAreaVecs r m k ↔
      (∀ i : Fin m, A i ≤ lineH r (m + 1) k (i.val + 1)) ∧
      snocVec A 0 ≤ bVec r (m + 1) k + consVec 0 A := by
  unfold validAreaVecs
  simp [Fintype.mem_piFinset, Nat.lt_succ_iff]

/-- Map a path `x : Steps r (m + 1)` to its column-area vector `A : Vec m`. -/
def pathToAreaVec {r m : ℕ} (k : ℕ) (x : Steps r (m + 1)) : Vec m :=
  fun i => lineH r (m + 1) k (i.val + 1) - heightThrough x i.castSucc

/-- Inverse map: reconstruct step vector `x : Steps r (m + 1)` from `A ∈ validAreaVecs r m k`. -/
def areaVecToPath {r m k : ℕ} (hr : 2 ≤ r) (hm : 1 ≤ m) (hk : k = 1 ∨ k = 2)
    (A : Vec m) : Steps r (m + 1) :=
  fun i =>
    if hi : i.val = 0 then
      ⟨lineH r (m + 1) k 1 - A ⟨0, by omega⟩, by
        have hle : lineH r (m + 1) k 1 ≤ lineH r (m + 1) k (m + 1) := lineH_mono r (m + 1) k (by omega)
        have htop := lineH_top (k := k) hr (by omega : 2 ≤ m + 1) hk
        omega⟩
    else if hlast : i.val < m then
      ⟨(lineH r (m + 1) k (i.val + 1) - A ⟨i.val, hlast⟩) -
        (lineH r (m + 1) k i.val - A ⟨i.val - 1, by omega⟩), by
        have hle : lineH r (m + 1) k (i.val + 1) ≤ lineH r (m + 1) k (m + 1) :=
          lineH_mono r (m + 1) k (by omega)
        have htop := lineH_top (k := k) hr (by omega : 2 ≤ m + 1) hk
        omega⟩
    else
      ⟨r - (lineH r (m + 1) k m - A ⟨m - 1, by omega⟩), by omega⟩

private lemma heightThrough_eq_of_diffs {r m : ℕ} (hm : 1 ≤ m) (x : Steps r (m + 1)) (C : Fin m → ℕ)
    (hC0 : (x 0).val = C ⟨0, by omega⟩)
    (hCstep : ∀ (i : Fin m) (hi : 0 < i.val),
      (x i.castSucc).val = C i - C ⟨i.val - 1, by omega⟩)
    (hmono : ∀ (i : Fin m) (hi : 0 < i.val), C ⟨i.val - 1, by omega⟩ ≤ C i) :
    ∀ i : Fin m, heightThrough x i.castSucc = C i := by
  intro i
  induction hn : i.val generalizing i with
  | zero =>
    have hi0 : i.castSucc = 0 := Fin.ext hn
    have h0eq : i = ⟨0, by omega⟩ := Fin.ext hn
    rw [hi0, h0eq]
    unfold heightThrough
    rw [Finset.sum_eq_single 0]
    · simp [hC0]
    · intro j _ hne
      have : ¬ (j ≤ (0 : Fin (m + 1))) := fun h => hne (Fin.le_zero_iff.mp h)
      simp [this]
    · intro h; exact (h (mem_univ 0)).elim
  | succ j ih =>
    have hj_lt : j < m := by omega
    let prev : Fin m := ⟨j, hj_lt⟩
    have hprev := ih prev rfl
    have hsplit : heightThrough x i.castSucc = heightThrough x prev.castSucc + (x i.castSucc).val := by
      unfold heightThrough
      have hsingle : (x i.castSucc).val =
          ∑ t : Fin (m + 1), if t = i.castSucc then (x t).val else 0 := by simp
      rw [hsingle, ← sum_add_distrib]
      refine sum_congr rfl fun t _ => ?_
      have hiff : t ≤ i.castSucc ↔ t ≤ prev.castSucc ∨ t = i.castSucc := by
        simp only [Fin.le_def, Fin.ext_iff, Fin.val_castSucc, prev]; omega
      have hnot : ¬ (t ≤ prev.castSucc ∧ t = i.castSucc) := by
        simp only [Fin.le_def, Fin.ext_iff, Fin.val_castSucc, prev]; omega
      by_cases h1 : t ≤ prev.castSucc
      · have h2 : t ≠ i.castSucc := fun he => hnot ⟨h1, he⟩
        have h3 : t ≤ i.castSucc := hiff.mpr (Or.inl h1)
        rw [if_pos h3, if_pos h1, if_neg h2, add_zero]
      · by_cases h2 : t = i.castSucc
        · have h3 : t ≤ i.castSucc := hiff.mpr (Or.inr h2)
          rw [if_pos h3, if_neg h1, if_pos h2, zero_add]
        · have h3 : ¬ t ≤ i.castSucc := fun h => by rcases hiff.mp h with ha | hb; exact h1 ha; exact h2 hb
          rw [if_neg h3, if_neg h1, if_neg h2, add_zero]
    rw [hsplit, hprev, hCstep i (by omega)]
    have hpeq : (⟨i.val - 1, by omega⟩ : Fin m) = prev := Fin.ext (by simp [prev]; omega)
    have hle := hmono i (by omega)
    rw [hpeq] at hle ⊢
    omega

lemma pathToAreaVec_mem {r m k : ℕ} (hr : 2 ≤ r) (hm : 1 ≤ m) (hk : k = 1 ∨ k = 2)
    {x : Steps r (m + 1)} (hx : x ∈ triPaths r (m + 1) k) :
    pathToAreaVec k x ∈ validAreaVecs r m k := by
  have hin : InTriangle r (m + 1) k x := mem_triPaths.mp hx
  rw [mem_validAreaVecs]
  refine ⟨fun i => Nat.sub_le _ _, fun j => ?_⟩
  refine Fin.cases ?_ ?_ j
  · have h0 : (0 : Fin (m + 1)) = (⟨0, hm⟩ : Fin m).castSucc := rfl
    rw [Pi.add_apply, consVec_zero, add_zero, h0, snocVec_castSucc]
    simp only [pathToAreaVec, bVec, Fin.val_castSucc, lineH_zero, Nat.sub_zero]
    exact Nat.sub_le _ _
  · intro i
    by_cases hlast : i.val + 1 < m
    · let ip : Fin m := ⟨i.val + 1, hlast⟩
      have hsucc : i.succ = ip.castSucc := Fin.ext rfl
      rw [hsucc, snocVec_castSucc, Pi.add_apply, ← hsucc, consVec_succ]
      simp only [pathToAreaVec, bVec, ip, Fin.val_succ]
      have hmonoH : lineH r (m + 1) k (i.val + 1) ≤ lineH r (m + 1) k (i.val + 1 + 1) :=
        lineH_mono r (m + 1) k (Nat.le_succ _)
      have hmonoX : heightThrough x i.castSucc ≤ heightThrough x (⟨i.val + 1, hlast⟩ : Fin m).castSucc := by
        unfold heightThrough
        refine Finset.sum_le_sum fun t _ => ?_
        split_ifs with h1 h2
        · exact le_rfl
        · exfalso; apply h2
          exact le_trans h1 (by simp only [Fin.le_def, Fin.val_castSucc]; omega)
        · exact Nat.zero_le _
        · exact le_rfl
      have hbound : heightThrough x i.castSucc ≤ lineH r (m + 1) k (i.val + 1) := by
        have h2 := hin.2 i.castSucc (by simp)
        simp only [Fin.val_castSucc] at h2
        rw [lineH_succ]
        exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; omega)
      omega
    · have hjeq : i.succ = Fin.last m := Fin.ext (by simp; omega)
      rw [hjeq, snocVec_last]
      exact Nat.zero_le _

lemma areaVecToPath_mem_and_left_inv {r m k : ℕ} (hr : 2 ≤ r) (hm : 1 ≤ m) (hk : k = 1 ∨ k = 2)
    {A : Vec m} (hA : A ∈ validAreaVecs r m k) :
    areaVecToPath hr hm hk A ∈ triPaths r (m + 1) k ∧
      pathToAreaVec k (areaVecToPath hr hm hk A) = A := by
  obtain ⟨hAle, hAsnoc⟩ := mem_validAreaVecs.mp hA
  let C : Fin m → ℕ := fun i => lineH r (m + 1) k (i.val + 1) - A i
  have hmono : ∀ (i : Fin m) (hi : 0 < i.val), C ⟨i.val - 1, by omega⟩ ≤ C i := by
    intro i hi
    let prev : Fin m := ⟨i.val - 1, by omega⟩
    have hstep : snocVec A 0 prev.succ ≤ (bVec r (m + 1) k + consVec 0 A) prev.succ := hAsnoc prev.succ
    have hps : prev.succ = i.castSucc := Fin.ext (by simp [prev]; omega)
    rw [hps, snocVec_castSucc, Pi.add_apply, ← hps, consVec_succ] at hstep
    have hleH : lineH r (m + 1) k i.val ≤ lineH r (m + 1) k (i.val + 1) :=
      lineH_mono r (m + 1) k (Nat.le_succ _)
    have h1 := hAle prev
    have h2 := hAle i
    simp only [bVec, prev, Fin.val_succ] at hstep h1 ⊢
    have hpred : i.val - 1 + 1 = i.val := by omega
    rw [hpred] at hstep h1
    dsimp only [C, prev]
    rw [hpred]
    omega
  have hH : ∀ i : Fin m, heightThrough (areaVecToPath hr hm hk A) i.castSucc = C i := by
    apply heightThrough_eq_of_diffs hm (areaVecToPath hr hm hk A) C
    · simp [areaVecToPath, C]
    · intro i hi
      have hne0 : i.val ≠ 0 := by omega
      have hpred : i.val - 1 + 1 = i.val := by omega
      simp [areaVecToPath, hne0, i.isLt, C, hpred]
    · exact hmono
  have hsum : (∑ i : Fin (m + 1), (areaVecToPath hr hm hk A i).val) = r := by
    have hlast : (∑ i : Fin (m + 1), (areaVecToPath hr hm hk A i).val) =
        heightThrough (areaVecToPath hr hm hk A) (⟨m - 1, by omega⟩ : Fin m).castSucc +
        (areaVecToPath hr hm hk A (Fin.last m)).val := by
      unfold heightThrough
      have hsingle : (areaVecToPath hr hm hk A (Fin.last m)).val =
          ∑ t : Fin (m + 1), if t = Fin.last m then (areaVecToPath hr hm hk A t).val else 0 := by
        simp
      rw [hsingle, ← sum_add_distrib]
      refine sum_congr rfl fun t _ => ?_
      by_cases ht : t = Fin.last m
      · subst ht
        have hnle : ¬ (Fin.last m ≤ (⟨m - 1, by omega⟩ : Fin m).castSucc) := by
          simp only [Fin.le_def, Fin.val_last, Fin.val_castSucc]; omega
        rw [if_neg hnle, if_pos rfl, zero_add]
      · have hle : t ≤ (⟨m - 1, by omega⟩ : Fin m).castSucc := by
          simp only [Fin.le_def, Fin.val_castSucc]
          have : t.val ≠ m := fun hv => ht (Fin.ext hv)
          omega
        rw [if_pos hle, if_neg ht, add_zero]
    rw [hlast, hH ⟨m - 1, by omega⟩]
    have hne0 : (Fin.last m).val ≠ 0 := by simp; omega
    have hnlt : ¬ (Fin.last m).val < m := by simp
    simp only [areaVecToPath, hne0, hnlt, ↓reduceDIte, C]
    have htop := lineH_top (k := k) hr (by omega : 2 ≤ m + 1) hk
    have hleM : lineH r (m + 1) k m ≤ lineH r (m + 1) k (m + 1) := lineH_mono r (m + 1) k (by omega)
    have hpm : m - 1 + 1 = m := by omega
    rw [hpm]
    omega
  have hmem : areaVecToPath hr hm hk A ∈ triPaths r (m + 1) k := by
    rw [mem_triPaths]
    refine ⟨hsum, fun i hi => ?_⟩
    let i' : Fin m := ⟨i.val, by omega⟩
    have hieq : i = i'.castSucc := Fin.ext rfl
    rw [hieq, hH i']
    have hle : C i' ≤ lineH r (m + 1) k (i'.val + 1) := Nat.sub_le _ _
    have hmul : (m + 1) * C i' ≤ (m + 1) * ((r * (i'.val + 1) - k) / (m + 1)) :=
      Nat.mul_le_mul_left (m + 1) hle
    have hdiv := Nat.mul_div_le (r * (i'.val + 1) - k) (m + 1)
    have hk_le : k ≤ r * (i'.val + 1) := by
      have : r * 1 ≤ r * (i'.val + 1) := Nat.mul_le_mul_left r (Nat.succ_pos _)
      omega
    simp only [Fin.val_castSucc]
    omega
  refine ⟨hmem, ?_⟩
  ext i
  simp only [pathToAreaVec, hH i, C]
  have := hAle i
  omega

lemma areaVecToPath_right_inv {r m k : ℕ} (hr : 2 ≤ r) (hm : 1 ≤ m) (hk : k = 1 ∨ k = 2)
    {x : Steps r (m + 1)} (hx : x ∈ triPaths r (m + 1) k) :
    areaVecToPath hr hm hk (pathToAreaVec k x) = x := by
  have hin : InTriangle r (m + 1) k x := mem_triPaths.mp hx
  have hbound : ∀ i : Fin m, heightThrough x i.castSucc ≤ lineH r (m + 1) k (i.val + 1) := by
    intro i
    have h2 := hin.2 i.castSucc (by simp)
    simp only [Fin.val_castSucc] at h2
    rw [lineH_succ]
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; omega)
  have hcancel : ∀ i : Fin m, lineH r (m + 1) k (i.val + 1) - pathToAreaVec k x i =
      heightThrough x i.castSucc := fun i => by
    simp only [pathToAreaVec]; have := hbound i; omega
  funext i
  apply Fin.ext
  by_cases hi0 : i.val = 0
  · have h0c : lineH r (m + 1) k 1 - pathToAreaVec k x ⟨0, hm⟩ = heightThrough x (⟨0, hm⟩ : Fin m).castSucc := by
      simpa using hcancel ⟨0, hm⟩
    have h0eq : (⟨0, hm⟩ : Fin m).castSucc = (0 : Fin (m + 1)) := rfl
    simp only [areaVecToPath, hi0, ↓reduceDIte, h0c, h0eq]
    have hieq : i = 0 := Fin.ext hi0
    subst hieq
    unfold heightThrough
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hne
      have : ¬ (j ≤ (0 : Fin (m + 1))) := fun h => hne (Fin.le_zero_iff.mp h)
      simp [this]
    · intro h; exact (h (mem_univ 0)).elim
  · by_cases hilt : i.val < m
    · simp only [areaVecToPath, hi0, hilt, ↓reduceDIte, hcancel ⟨i.val, hilt⟩]
      have hpred : (i.val - 1) + 1 = i.val := by omega
      have hprev_c : lineH r (m + 1) k i.val - pathToAreaVec k x ⟨i.val - 1, by omega⟩ =
          heightThrough x (⟨i.val - 1, by omega⟩ : Fin m).castSucc := by
        have := hcancel ⟨i.val - 1, by omega⟩; rwa [hpred] at this
      rw [hprev_c]
      have hsplit : heightThrough x (⟨i.val, hilt⟩ : Fin m).castSucc =
          heightThrough x (⟨i.val - 1, by omega⟩ : Fin m).castSucc + (x i).val := by
        unfold heightThrough
        have hsingle : (x i).val = ∑ t : Fin (m + 1), if t = i then (x t).val else 0 := by simp
        rw [hsingle, ← sum_add_distrib]
        refine sum_congr rfl fun t _ => ?_
        by_cases h1 : t.val ≤ i.val - 1
        · have h2 : t ≠ i := fun h => by subst h; omega
          have h3 : t ≤ (⟨i.val, hilt⟩ : Fin m).castSucc := by simp only [Fin.le_def, Fin.val_castSucc]; omega
          have h4 : t ≤ (⟨i.val - 1, by omega⟩ : Fin m).castSucc := by simp only [Fin.le_def, Fin.val_castSucc]; omega
          rw [if_pos h3, if_pos h4, if_neg h2, add_zero]
        · by_cases h2 : t = i
          · subst h2
            have h3 : t ≤ (⟨t.val, hilt⟩ : Fin m).castSucc := by simp only [Fin.le_def, Fin.val_castSucc]; omega
            have h4 : ¬ (t ≤ (⟨t.val - 1, by omega⟩ : Fin m).castSucc) := by simp only [Fin.le_def, Fin.val_castSucc]; omega
            rw [if_pos h3, if_neg h4, if_pos rfl, zero_add]
          · have h3 : ¬ (t ≤ (⟨i.val, hilt⟩ : Fin m).castSucc) := by
              simp only [Fin.le_def, Fin.val_castSucc]
              have : t.val ≠ i.val := fun hv => h2 (Fin.ext hv)
              omega
            have h4 : ¬ (t ≤ (⟨i.val - 1, by omega⟩ : Fin m).castSucc) := by simp only [Fin.le_def, Fin.val_castSucc]; omega
            rw [if_neg h3, if_neg h4, if_neg h2, add_zero]
      rw [hsplit]; omega
    · simp only [areaVecToPath, hi0, hilt, ↓reduceDIte]
      have hpm : m - 1 + 1 = m := by omega
      have hprev_c : lineH r (m + 1) k m - pathToAreaVec k x ⟨m - 1, by omega⟩ =
          heightThrough x (⟨m - 1, by omega⟩ : Fin m).castSucc := by
        have := hcancel ⟨m - 1, by omega⟩; rwa [hpm] at this
      rw [hprev_c]
      have hieq : i = Fin.last m := Fin.ext (by simp; omega)
      subst hieq
      have hsplit : (∑ t : Fin (m + 1), (x t).val) =
          heightThrough x (⟨m - 1, by omega⟩ : Fin m).castSucc + (x (Fin.last m)).val := by
        unfold heightThrough
        have hsingle : (x (Fin.last m)).val =
            ∑ t : Fin (m + 1), if t = Fin.last m then (x t).val else 0 := by simp
        rw [hsingle, ← sum_add_distrib]
        refine sum_congr rfl fun t _ => ?_
        by_cases ht : t = Fin.last m
        · subst ht
          have hnle : ¬ (Fin.last m ≤ (⟨m - 1, by omega⟩ : Fin m).castSucc) := by
            simp only [Fin.le_def, Fin.val_last, Fin.val_castSucc]; omega
          rw [if_neg hnle, if_pos rfl, zero_add]
        · have hle : t ≤ (⟨m - 1, by omega⟩ : Fin m).castSucc := by
            simp only [Fin.le_def, Fin.val_castSucc]
            have : t.val ≠ m := fun hv => ht (Fin.ext hv)
            omega
          rw [if_pos hle, if_neg ht, add_zero]
      rw [hin.1] at hsplit
      omega

lemma triArea_eq_vecSum_pathToAreaVec {r m k : ℕ} (x : Steps r (m + 1)) :
    triArea r (m + 1) k x = vecSum (pathToAreaVec k x) := by
  unfold triArea vecSum pathToAreaVec
  rw [Fin.sum_univ_castSucc]
  have hi : ∀ i : Fin m, i.val + 1 < m + 1 := fun i => Nat.succ_lt_succ i.isLt
  simp [lineH_succ, hi]

/-- Lemma M7c (`dStar_eq_good`): 10-line `Z(u)` integer telescoping proof matching
    `dStar (posMod r (m+1) k) (snocVec A 0) (bVec + consVec 0 A) = good x`. -/
theorem dStar_eq_good {r m k : ℕ} (hr : 2 ≤ r) (hm : 1 ≤ m) (hk : k = 1 ∨ k = 2)
    {x : Steps r (m + 1)} (hx : x ∈ triPaths r (m + 1) k) :
    dStar (posMod r (m + 1) k) (snocVec (pathToAreaVec k x) 0)
      (bVec r (m + 1) k + consVec 0 (pathToAreaVec k x)) = good x := by
  have hs : 2 ≤ m + 1 := by omega
  have hin : InTriangle r (m + 1) k x := mem_triPaths.mp hx
  let A : Vec m := pathToAreaVec k x
  let A_big : Vec (m + 1) := snocVec A 0
  let B_big : Vec (m + 1) := bVec r (m + 1) k + consVec 0 A
  -- Prefix heights C u (0 ≤ u < m) = heightThrough x u.castSucc, C (Fin.last m) = r - 1
  let C : Fin (m + 1) → ℕ := fun u =>
    if hu : u.val < m then heightThrough x u else r - 1
  let Cprev : Fin (m + 1) → ℕ := fun u =>
    ∑ t : Fin (m + 1), if t < u then (x t).val else 0
  have hbound : ∀ u : Fin m, heightThrough x u.castSucc ≤ lineH r (m + 1) k (u.val + 1) := by
    intro u
    have h2 := hin.2 u.castSucc (by simp)
    simp only [Fin.val_castSucc] at h2
    rw [lineH_succ]
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; omega)
  have hC_mono : ∀ u : Fin m, C u.castSucc ≤ C u.succ := by
    intro u
    by_cases hlt : u.val + 1 < m
    · simp only [C, Fin.val_castSucc, Fin.val_succ, u.isLt, hlt, ↓reduceDIte]
      unfold heightThrough
      refine Finset.sum_le_sum fun t _ => ?_
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso; apply h2; exact le_trans h1 (by simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ]; omega)
      · exact Nat.zero_le _
      · exact le_rfl
    · simp only [C, Fin.val_castSucc, Fin.val_succ, u.isLt, hlt, ↓reduceDIte]
      have hle := hbound u
      have hleTop := lineH_mono r (m + 1) k (show u.val + 1 ≤ m + 1 by omega)
      have htop := lineH_top (k := k) hr hs hk
      omega
  have hA_big_eq : ∀ u : Fin m, A_big u.castSucc = lineH r (m + 1) k (u.val + 1) - C u.castSucc := by
    intro u; simp [A_big, A, pathToAreaVec, C, u.isLt]
  have hA_big_last : A_big (Fin.last m) = lineH r (m + 1) k (m + 1) - C (Fin.last m) := by
    have htop := lineH_top (k := k) hr hs hk
    simp [A_big, C, htop]
  have hB_big_eq : ∀ u : Fin (m + 1), B_big u = lineH r (m + 1) k (u.val + 1) - Cprev u := by
    intro u
    refine Fin.cases ?_ ?_ u
    · have hcp0 : Cprev 0 = 0 := by simp [Cprev]
      simp [B_big, bVec, lineH_zero, hcp0]
    · intro j
      have hcp : Cprev j.succ = heightThrough x j.castSucc := by
        unfold Cprev heightThrough
        refine sum_congr rfl fun t _ => ?_
        simp only [Fin.lt_def, Fin.le_def, Fin.val_succ, Fin.val_castSucc, Nat.lt_succ_iff]
      rw [hcp]
      simp only [B_big, Pi.add_apply, consVec_succ, bVec, A, pathToAreaVec, Fin.val_succ]
      have hleH : lineH r (m + 1) k (j.val + 1) ≤ lineH r (m + 1) k (j.val + 1 + 1) :=
        lineH_mono r (m + 1) k (Nat.le_succ _)
      have hleX := hbound j
      omega
  -- Key position identity: V(u, A_big u) = r*(u+1) - k - (m+1)*C u (in ℤ)
  have hV_A : ∀ u : Fin (m + 1),
      (posVal r (m + 1) k u (A_big u) : ℤ) =
        (r : ℤ) * ((u.val : ℤ) + 1) - (k : ℤ) - ((m + 1 : ℕ) : ℤ) * (C u : ℤ) := by
    intro u
    have h1 := s_mul_lineH_add_posMod (r := r) (s := m + 1) (k := k) u
    have hAu : A_big u = lineH r (m + 1) k (u.val + 1) - C u := by
      by_cases hu : u.val < m
      · have := hA_big_eq ⟨u.val, hu⟩; exact this
      · have hueq : u = Fin.last m := Fin.ext (by simp; omega)
        subst hueq; exact hA_big_last
    have hCu_le : C u ≤ lineH r (m + 1) k (u.val + 1) := by
      by_cases hu : u.val < m
      · simp only [C, hu, ↓reduceDIte]; exact hbound ⟨u.val, hu⟩
      · have hueq : u = Fin.last m := Fin.ext (by simp; omega)
        subst hueq; simp [C, lineH_top (k := k) hr hs hk]
    have hk_le : k ≤ r * (u.val + 1) := by
      have : r * 1 ≤ r * (u.val + 1) := Nat.mul_le_mul_left r (Nat.succ_pos _)
      omega
    have hmul_le : (m + 1) * C u ≤ (m + 1) * lineH r (m + 1) k (u.val + 1) :=
      Nat.mul_le_mul_left _ hCu_le
    have hnat : posVal r (m + 1) k u (A_big u) + (m + 1) * C u + k = r * (u.val + 1) := by
      unfold posVal
      rw [hAu, Nat.mul_sub]
      omega
    have hz : ((posVal r (m + 1) k u (A_big u) + (m + 1) * C u + k : ℕ) : ℤ) =
        ((r * (u.val + 1) : ℕ) : ℤ) := congrArg Nat.cast hnat
    push_cast at hz ⊢
    linarith
  have hV_B : ∀ u : Fin (m + 1),
      (posVal r (m + 1) k u (B_big u) : ℤ) =
        (r : ℤ) * ((u.val : ℤ) + 1) - (k : ℤ) - ((m + 1 : ℕ) : ℤ) * (Cprev u : ℤ) := by
    intro u
    have h1 := s_mul_lineH_add_posMod (r := r) (s := m + 1) (k := k) u
    have hCp_le : Cprev u ≤ lineH r (m + 1) k (u.val + 1) := by
      refine Fin.cases ?_ ?_ u
      · simp [Cprev]
      · intro j
        have hcp : Cprev j.succ = heightThrough x j.castSucc := by
          unfold Cprev heightThrough
          refine sum_congr rfl fun t _ => ?_
          simp only [Fin.lt_def, Fin.le_def, Fin.val_succ, Fin.val_castSucc, Nat.lt_succ_iff]
        rw [hcp]
        exact le_trans (hbound j) (lineH_mono r (m + 1) k (by simp))
    have hk_le : k ≤ r * (u.val + 1) := by
      have : r * 1 ≤ r * (u.val + 1) := Nat.mul_le_mul_left r (Nat.succ_pos _)
      omega
    have hmul_le : (m + 1) * Cprev u ≤ (m + 1) * lineH r (m + 1) k (u.val + 1) :=
      Nat.mul_le_mul_left _ hCp_le
    have hnat : posVal r (m + 1) k u (B_big u) + (m + 1) * Cprev u + k = r * (u.val + 1) := by
      unfold posVal
      rw [hB_big_eq u, Nat.mul_sub]
      omega
    have hz : ((posVal r (m + 1) k u (B_big u) + (m + 1) * Cprev u + k : ℕ) : ℤ) =
        ((r * (u.val + 1) : ℕ) : ℤ) := congrArg Nat.cast hnat
    push_cast at hz ⊢
    linarith
  -- Express dStar as double sum over i : Fin m, c ∈ Ico (Cprev i.castSucc) (C i.castSucc)
  have hCprev_le : ∀ i : Fin m, Cprev i.castSucc ≤ C i.castSucc := by
    intro i
    simp only [C, Fin.val_castSucc, i.isLt, ↓reduceDIte]
    unfold Cprev heightThrough
    refine Finset.sum_le_sum fun t _ => ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exact (h2 (le_of_lt h1)).elim
    · exact Nat.zero_le _
    · exact le_rfl
  have hBA_len : ∀ i : Fin m, B_big i.castSucc - A_big i.castSucc = C i.castSucc - Cprev i.castSucc := by
    intro i
    rw [hB_big_eq i.castSucc, hA_big_eq i]
    have h1 := hbound i
    have h2 := hCprev_le i
    simp only [C, Fin.val_castSucc, i.isLt, ↓reduceDIte] at h2 ⊢
    omega
  -- Core per-cell telescoping lemma: for i : Fin m and c ∈ Ico (Cprev i.castSucc) (C i.castSucc),
  -- the count of j > i.castSucc where (i, j, t) passes dStarPair equals the count of u ∈ [i, m) where goodCell holds!
  have hper_cell : ∀ (i : Fin m) (c : ℕ), Cprev i.castSucc ≤ c → c < C i.castSucc →
      (∑ j : Fin (m + 1),
        if i.castSucc < j ∧
          (A_big j < A_big i.castSucc + (C i.castSucc - 1 - c) + 1 ∨
            (A_big j = A_big i.castSucc + (C i.castSucc - 1 - c) + 1 ∧
              posMod r (m + 1) k j < posMod r (m + 1) k i.castSucc)) ∧
          (A_big i.castSucc + (C i.castSucc - 1 - c) < B_big j ∨
            (A_big i.castSucc + (C i.castSucc - 1 - c) = B_big j ∧
              posMod r (m + 1) k i.castSucc < posMod r (m + 1) k j))
        then 1 else 0) =
      ∑ u : Fin m,
        if i ≤ u ∧ (m + 1) * (C u.castSucc - 1 - c) < r * (u.val - i.val + 1) ∧
            r * (u.val - i.val) < (m + 1) * (C u.castSucc - 1 - c + 1)
        then 1 else 0 := by
    intro i c hlo hhi
    -- Define Z (v : Fin (m + 1)) : ℤ := (m + 1) * (C v - c) - r * (v - i)
    let Z : Fin (m + 1) → ℤ := fun v =>
      ((m + 1 : ℕ) : ℤ) * ((C v : ℤ) - (c : ℤ)) - (r : ℤ) * ((v.val : ℤ) - (i.val : ℤ))
    -- Step A: match each LHS term (j = u.succ, i ≤ u) with 0 < Z u.succ ∧ Z u.castSucc < (m+1) + r
    have hLHS_Z :
        (∑ j : Fin (m + 1),
          if i.castSucc < j ∧
            (A_big j < A_big i.castSucc + (C i.castSucc - 1 - c) + 1 ∨
              (A_big j = A_big i.castSucc + (C i.castSucc - 1 - c) + 1 ∧
                posMod r (m + 1) k j < posMod r (m + 1) k i.castSucc)) ∧
            (A_big i.castSucc + (C i.castSucc - 1 - c) < B_big j ∨
              (A_big i.castSucc + (C i.castSucc - 1 - c) = B_big j ∧
                posMod r (m + 1) k i.castSucc < posMod r (m + 1) k j))
          then 1 else 0) =
        ∑ u : Fin m, if i ≤ u ∧ 0 < Z u.succ ∧ Z u.castSucc < ((m + 1 : ℕ) : ℤ) + (r : ℤ) then 1 else 0 := by
      rw [Fin.sum_univ_succ]
      have h0 : ¬ (i.castSucc < (0 : Fin (m + 1))) := by simp
      rw [if_neg (fun h => h0 h.1), zero_add]
      refine sum_congr rfl fun u _ => ?_
      have hlt_iff : i.castSucc < u.succ ↔ i ≤ u := by
        simp only [Fin.lt_def, Fin.le_def, Fin.val_castSucc, Fin.val_succ]; omega
      have hcp_u : Cprev u.succ = C u.castSucc := by
        simp only [C, Fin.val_castSucc, u.isLt, ↓reduceDIte]
        unfold Cprev heightThrough
        refine sum_congr rfl fun t _ => ?_
        simp only [Fin.lt_def, Fin.le_def, Fin.val_succ, Fin.val_castSucc, Nat.lt_succ_iff]
      have hiff1 := posVal_lt_iff (r := r) (k := k) hs u.succ i.castSucc
        (A_big u.succ) (A_big i.castSucc + (C i.castSucc - 1 - c) + 1)
      have hiff2 := posVal_lt_iff (r := r) (k := k) hs i.castSucc u.succ
        (A_big i.castSucc + (C i.castSucc - 1 - c)) (B_big u.succ)
      have hsubC : ((C i.castSucc - 1 - c : ℕ) : ℤ) = (C i.castSucc : ℤ) - 1 - (c : ℤ) := by omega
      have hV1 : (posVal r (m + 1) k i.castSucc (A_big i.castSucc + (C i.castSucc - 1 - c) + 1) : ℤ) =
          (r : ℤ) * ((i.val : ℤ) + 1) - (k : ℤ) - ((m + 1 : ℕ) : ℤ) * (c : ℤ) := by
        have h := hV_A i.castSucc
        unfold posVal at h ⊢
        simp only [Fin.val_castSucc] at h
        push_cast at h ⊢
        rw [hsubC]
        linear_combination h
      have hV2 : (posVal r (m + 1) k i.castSucc (A_big i.castSucc + (C i.castSucc - 1 - c)) : ℤ) =
          (r : ℤ) * ((i.val : ℤ) + 1) - (k : ℤ) - ((m + 1 : ℕ) : ℤ) * ((c : ℤ) + 1) := by
        have h := hV_A i.castSucc
        unfold posVal at h ⊢
        simp only [Fin.val_castSucc] at h
        push_cast at h ⊢
        rw [hsubC]
        linear_combination h
      have hVAu := hV_A u.succ
      have hVBu := hV_B u.succ
      rw [hcp_u] at hVBu
      have hcond1 :
          (A_big u.succ < A_big i.castSucc + (C i.castSucc - 1 - c) + 1 ∨
            (A_big u.succ = A_big i.castSucc + (C i.castSucc - 1 - c) + 1 ∧
              posMod r (m + 1) k u.succ < posMod r (m + 1) k i.castSucc)) ↔
          0 < Z u.succ := by
        rw [← hiff1]
        have : posVal r (m + 1) k u.succ (A_big u.succ) <
            posVal r (m + 1) k i.castSucc (A_big i.castSucc + (C i.castSucc - 1 - c) + 1) ↔
            (posVal r (m + 1) k u.succ (A_big u.succ) : ℤ) <
            (posVal r (m + 1) k i.castSucc (A_big i.castSucc + (C i.castSucc - 1 - c) + 1) : ℤ) :=
          Int.ofNat_lt.symm
        rw [this, hVAu, hV1, ← sub_pos]
        have hring :
            ((r : ℤ) * ((i.val : ℤ) + 1) - (k : ℤ) - ((m + 1 : ℕ) : ℤ) * (c : ℤ)) -
            ((r : ℤ) * ((u.succ.val : ℤ) + 1) - (k : ℤ) - ((m + 1 : ℕ) : ℤ) * (C u.succ : ℤ)) =
            Z u.succ := by
          dsimp only [Z]; simp only [Fin.val_succ]; push_cast; ring
        rw [hring]
      have hcond2 :
          (A_big i.castSucc + (C i.castSucc - 1 - c) < B_big u.succ ∨
            (A_big i.castSucc + (C i.castSucc - 1 - c) = B_big u.succ ∧
              posMod r (m + 1) k i.castSucc < posMod r (m + 1) k u.succ)) ↔
          Z u.castSucc < ((m + 1 : ℕ) : ℤ) + (r : ℤ) := by
        rw [← hiff2]
        have : posVal r (m + 1) k i.castSucc (A_big i.castSucc + (C i.castSucc - 1 - c)) <
            posVal r (m + 1) k u.succ (B_big u.succ) ↔
            (posVal r (m + 1) k i.castSucc (A_big i.castSucc + (C i.castSucc - 1 - c)) : ℤ) <
            (posVal r (m + 1) k u.succ (B_big u.succ) : ℤ) :=
          Int.ofNat_lt.symm
        rw [this, hVBu, hV2, ← sub_pos]
        have hring :
            ((r : ℤ) * ((u.succ.val : ℤ) + 1) - (k : ℤ) - ((m + 1 : ℕ) : ℤ) * (C u.castSucc : ℤ)) -
            ((r : ℤ) * ((i.val : ℤ) + 1) - (k : ℤ) - ((m + 1 : ℕ) : ℤ) * ((c : ℤ) + 1)) =
            ((m + 1 : ℕ) : ℤ) + (r : ℤ) - Z u.castSucc := by
          dsimp only [Z]; simp only [Fin.val_castSucc, Fin.val_succ]; push_cast; ring
        rw [hring, sub_pos]
      simp only [hlt_iff, hcond1, hcond2]
    -- Step B: match each RHS term (i ≤ u) with 0 < Z u.castSucc ∧ Z u.castSucc < (m+1) + r
    have hRHS_Z :
        (∑ u : Fin m,
          if i ≤ u ∧ (m + 1) * (C u.castSucc - 1 - c) < r * (u.val - i.val + 1) ∧
              r * (u.val - i.val) < (m + 1) * (C u.castSucc - 1 - c + 1)
          then 1 else 0) =
        ∑ u : Fin m, if i ≤ u ∧ 0 < Z u.castSucc ∧ Z u.castSucc < ((m + 1 : ℕ) : ℤ) + (r : ℤ) then 1 else 0 := by
      refine sum_congr rfl fun u _ => ?_
      by_cases hiu : i ≤ u
      · have hcu : c < C u.castSucc := by
          have hmono_iu : C i.castSucc ≤ C u.castSucc := by
            simp only [C, Fin.val_castSucc, i.isLt, u.isLt, ↓reduceDIte]
            unfold heightThrough
            refine Finset.sum_le_sum fun t _ => ?_
            split_ifs with h1 h2
            · exact le_rfl
            · exact (h2 (le_trans h1 (Fin.castSucc_le_castSucc_iff.mpr hiu))).elim
            · exact Nat.zero_le _
            · exact le_rfl
          omega
        have hiff :
            ((m + 1) * (C u.castSucc - 1 - c) < r * (u.val - i.val + 1) ∧
              r * (u.val - i.val) < (m + 1) * (C u.castSucc - 1 - c + 1)) ↔
            (0 < Z u.castSucc ∧ Z u.castSucc < ((m + 1 : ℕ) : ℤ) + (r : ℤ)) := by
          have hle_val : i.val ≤ u.val := hiu
          have hsub1 : ((C u.castSucc - 1 - c : ℕ) : ℤ) = (C u.castSucc : ℤ) - (c : ℤ) - 1 := by omega
          have hsub2 : ((u.val - i.val : ℕ) : ℤ) = (u.val : ℤ) - (i.val : ℤ) := by omega
          have hring1 :
              (r : ℤ) * (((u.val - i.val : ℕ) : ℤ) + 1) -
                ((m + 1 : ℕ) : ℤ) * ((C u.castSucc - 1 - c : ℕ) : ℤ) =
              ((m + 1 : ℕ) : ℤ) + (r : ℤ) - Z u.castSucc := by
            rw [hsub1, hsub2]; dsimp only [Z]; simp only [Fin.val_castSucc]; push_cast; ring
          have hring2 :
              ((m + 1 : ℕ) : ℤ) * (((C u.castSucc - 1 - c : ℕ) : ℤ) + 1) -
                (r : ℤ) * ((u.val - i.val : ℕ) : ℤ) =
              Z u.castSucc := by
            rw [hsub1, hsub2]; dsimp only [Z]; simp only [Fin.val_castSucc]; push_cast; ring
          have ha_iff :
              (m + 1) * (C u.castSucc - 1 - c) < r * (u.val - i.val + 1) ↔
              Z u.castSucc < ((m + 1 : ℕ) : ℤ) + (r : ℤ) := by
            have hcast : (m + 1) * (C u.castSucc - 1 - c) < r * (u.val - i.val + 1) ↔
                ((m + 1 : ℕ) : ℤ) * ((C u.castSucc - 1 - c : ℕ) : ℤ) <
                (r : ℤ) * (((u.val - i.val : ℕ) : ℤ) + 1) := by
              constructor <;> intro h <;> exact_mod_cast h
            rw [hcast, ← sub_pos, hring1, sub_pos]
          have hb_iff :
              r * (u.val - i.val) < (m + 1) * (C u.castSucc - 1 - c + 1) ↔
              0 < Z u.castSucc := by
            have hcast : r * (u.val - i.val) < (m + 1) * (C u.castSucc - 1 - c + 1) ↔
                (r : ℤ) * ((u.val - i.val : ℕ) : ℤ) <
                ((m + 1 : ℕ) : ℤ) * (((C u.castSucc - 1 - c : ℕ) : ℤ) + 1) := by
              constructor <;> intro h <;> exact_mod_cast h
            rw [hcast, ← sub_pos, hring2]
          rw [ha_iff, hb_iff, and_comm]
        simp only [hiu, true_and, hiff]
      · simp [hiu]
    -- Step C: 10-line Z(u) telescoping!
    rw [hLHS_Z, hRHS_Z]
    apply Int.ofNat.inj
    push_cast
    let P : Fin (m + 1) → ℤ := fun v => if 0 < Z v then 1 else 0
    have hPi : P i.castSucc = 1 := by
      dsimp only [P, Z]; simp only [Fin.val_castSucc, sub_self, mul_zero, sub_zero]
      rw [if_pos (mul_pos (by omega) (by omega))]
    have hPlast : P (Fin.last m) = 1 := by
      dsimp only [P, Z]
      rw [if_pos]
      have hClast : C (Fin.last m) = r - 1 := by simp [C]
      rw [hClast, Fin.val_last]
      have htri := hin.2 i.castSucc (by simp)
      simp only [Fin.val_castSucc] at htri
      have hCi : C i.castSucc = heightThrough x i.castSucc := by simp [C, i.isLt]
      have h1 : (m + 1) * (c + 1) + k ≤ r * (i.val + 1) := by
        have : c + 1 ≤ heightThrough x i.castSucc := by omega
        have := Nat.mul_le_mul_left (m + 1) this
        omega
      have h1z : ((m + 1 : ℕ) : ℤ) * ((c : ℤ) + 1) + (k : ℤ) ≤ (r : ℤ) * ((i.val : ℤ) + 1) := by
        exact_mod_cast h1
      have hrz : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
      rw [hrz]
      have hring :
          ((m + 1 : ℕ) : ℤ) * ((r : ℤ) - 1 - (c : ℤ)) - (r : ℤ) * ((m : ℤ) - (i.val : ℤ)) =
          (r : ℤ) * ((i.val : ℤ) + 1) - ((m + 1 : ℕ) : ℤ) * ((c : ℤ) + 1) := by
        push_cast; ring
      rw [hring]
      omega
    have hdiff_u : ∀ u : Fin m,
        ((if 0 < Z u.succ ∧ Z u.castSucc < ((m + 1 : ℕ) : ℤ) + (r : ℤ) then (1 : ℤ) else 0) -
         (if 0 < Z u.castSucc ∧ Z u.castSucc < ((m + 1 : ℕ) : ℤ) + (r : ℤ) then (1 : ℤ) else 0)) =
        P u.succ - P u.castSucc := by
      intro u
      have hstep : Z u.castSucc - (r : ℤ) ≤ Z u.succ := by
        have hcm : (C u.castSucc : ℤ) ≤ (C u.succ : ℤ) := Int.ofNat_le.mpr (hC_mono u)
        have hring : Z u.succ - (Z u.castSucc - (r : ℤ)) =
            ((m + 1 : ℕ) : ℤ) * ((C u.succ : ℤ) - (C u.castSucc : ℤ)) := by
          dsimp only [Z]; simp only [Fin.val_castSucc, Fin.val_succ]; push_cast; ring
        have hnn : 0 ≤ Z u.succ - (Z u.castSucc - (r : ℤ)) := by
          rw [hring]; exact mul_nonneg (by omega) (by omega)
        omega
      dsimp only [P]
      split_ifs <;> omega
    let Pf : ℕ → ℤ := fun k => if hk : k ≤ m then P ⟨k, Nat.lt_succ_of_le hk⟩ else 0
    have htel_range : ∀ d,
        (∑ t ∈ range d, (Pf (i.val + t + 1) - Pf (i.val + t))) =
        Pf (i.val + d) - Pf i.val := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        rw [sum_range_succ, ih]
        have hadd : i.val + (d + 1) = i.val + d + 1 := by omega
        rw [hadd]
        ring
    have htelesc :
        (∑ u : Fin m, if i ≤ u then P u.succ - P u.castSucc else 0) =
        P (Fin.last m) - P i.castSucc := by
      rw [← sum_filter]
      have hbij :
          (∑ u ∈ univ.filter (fun u : Fin m => i ≤ u), (P u.succ - P u.castSucc)) =
          ∑ t ∈ range (m - i.val), (Pf (i.val + t + 1) - Pf (i.val + t)) := by
        symm
        refine Finset.sum_bij (fun (t : ℕ) (ht : t ∈ range (m - i.val)) =>
            (⟨i.val + t, by have := Finset.mem_range.mp ht; omega⟩ : Fin m)) ?_ ?_ ?_ ?_
        · intro t _; exact mem_filter.mpr ⟨mem_univ _, show i.val ≤ i.val + t from Nat.le_add_right _ _⟩
        · intro a _ b _ h; have := congrArg Fin.val h; dsimp only at this; omega
        · intro u hu
          have hiu : i.val ≤ u.val := (mem_filter.mp hu).2
          exact ⟨u.val - i.val, mem_range.mpr (by omega), Fin.ext (by dsimp only; omega)⟩
        · intro t ht
          have ht' : t < m - i.val := mem_range.mp ht
          have h1 : i.val + t + 1 ≤ m := by omega
          have h2 : i.val + t ≤ m := by omega
          simp only [Pf, dif_pos h1, dif_pos h2]
          rfl
      rw [hbij, htel_range (m - i.val)]
      have h1 : i.val + (m - i.val) = m := by omega
      have h2 : i.val ≤ m := le_of_lt i.isLt
      rw [h1]
      simp only [Pf, dif_pos (le_refl m), dif_pos h2]
      rfl
    have hsub_eq :
        (∑ u : Fin m, (if i ≤ u ∧ 0 < Z u.succ ∧ Z u.castSucc < ((m + 1 : ℕ) : ℤ) + (r : ℤ) then (1 : ℤ) else 0)) -
        (∑ u : Fin m, (if i ≤ u ∧ 0 < Z u.castSucc ∧ Z u.castSucc < ((m + 1 : ℕ) : ℤ) + (r : ℤ) then (1 : ℤ) else 0)) = 0 := by
      rw [← sum_sub_distrib]
      have hterm :
          (∑ u : Fin m,
            ((if i ≤ u ∧ 0 < Z u.succ ∧ Z u.castSucc < ((m + 1 : ℕ) : ℤ) + (r : ℤ) then (1 : ℤ) else 0) -
             (if i ≤ u ∧ 0 < Z u.castSucc ∧ Z u.castSucc < ((m + 1 : ℕ) : ℤ) + (r : ℤ) then (1 : ℤ) else 0))) =
          ∑ u : Fin m, if i ≤ u then P u.succ - P u.castSucc else 0 := by
        refine sum_congr rfl fun u _ => ?_
        by_cases hiu : i ≤ u
        · simp only [hiu, true_and, ↓reduceIte]; exact hdiff_u u
        · simp [hiu]
      rw [hterm, htelesc, hPlast, hPi, sub_self]
    exact sub_eq_zero.mp (by simpa [Nat.cast_ite] using hsub_eq)
  -- Sum hper_cell over all i : Fin m and c ∈ Ico (Cprev i.castSucc) (C i.castSucc)
  have hLHS_sum :
      dStar (posMod r (m + 1) k) A_big B_big =
        ∑ i : Fin m, ∑ c ∈ Ico (Cprev i.castSucc) (C i.castSucc),
          ∑ j : Fin (m + 1),
            if i.castSucc < j ∧
              (A_big j < A_big i.castSucc + (C i.castSucc - 1 - c) + 1 ∨
                (A_big j = A_big i.castSucc + (C i.castSucc - 1 - c) + 1 ∧
                  posMod r (m + 1) k j < posMod r (m + 1) k i.castSucc)) ∧
              (A_big i.castSucc + (C i.castSucc - 1 - c) < B_big j ∨
                (A_big i.castSucc + (C i.castSucc - 1 - c) = B_big j ∧
                  posMod r (m + 1) k i.castSucc < posMod r (m + 1) k j))
            then 1 else 0 := by
    unfold dStar
    rw [Fin.sum_univ_castSucc]
    have hlast0 : (∑ j : Fin (m + 1), if Fin.last m < j then dStarPair (posMod r (m + 1) k) A_big B_big (Fin.last m) j else 0) = 0 := by
      apply Finset.sum_eq_zero; intro j _; rw [if_neg (not_lt.mpr (Fin.le_last j))]
    rw [hlast0, add_zero]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    by_cases hij : i.castSucc < j
    · rw [if_pos hij]
      unfold dStarPair
      rw [hBA_len i, Finset.card_filter]
      refine Finset.sum_bij (fun t _ => C i.castSucc - 1 - t) ?_ ?_ ?_ ?_
      · intro t ht; simp only [mem_range] at ht; simp only [mem_Ico]; omega
      · intro t₁ h1 t₂ h2 heq; simp only [mem_range] at h1 h2; omega
      · intro c hc; simp only [mem_Ico] at hc
        exact ⟨C i.castSucc - 1 - c, mem_range.mpr (by omega), by omega⟩
      · intro t ht
        simp only [mem_range] at ht
        have hinv : C i.castSucc - 1 - (C i.castSucc - 1 - t) = t := by omega
        simp only [hij, true_and, hinv]
    · rw [if_neg hij]
      symm; apply Finset.sum_eq_zero; intro c _; simp [hij]
  -- Block decomposition of good x into i ≤ u and c ∈ Ico (Cprev i.castSucc) (C i.castSucc)
  have hsplit_col : ∀ (u : Fin m) (f : ℕ → ℕ),
      (∑ c ∈ range (C u.castSucc), f c) =
        ∑ i ∈ Iic u, ∑ c ∈ Ico (Cprev i.castSucc) (C i.castSucc), f c := by
    intro u f
    induction hn : u.val generalizing u with
    | zero =>
      have hI : Iic u = {u} := by
        ext t
        rw [mem_Iic, mem_singleton, Fin.le_def, Fin.ext_iff, hn]
        omega
      have hcp0 : Cprev u.castSucc = 0 := by
        unfold Cprev
        apply Finset.sum_eq_zero; intro t _
        have : ¬ (t < u.castSucc) := by simp only [Fin.lt_def, Fin.val_castSucc, hn]; omega
        simp [this]
      rw [hI, sum_singleton, hcp0, range_eq_Ico]
    | succ j ih =>
      let prev : Fin m := ⟨j, by omega⟩
      have hI : Iic u = insert u (Iic prev) := by
        ext t
        rw [mem_Iic, mem_insert, mem_Iic, Fin.le_def, Fin.ext_iff, Fin.le_def, hn]
        dsimp only [prev]
        omega
      have hnot : u ∉ Iic prev := by
        rw [mem_Iic, Fin.le_def, hn]; dsimp only [prev]; omega
      have hcp : Cprev u.castSucc = C prev.castSucc := by
        simp only [C, Fin.val_castSucc, prev.isLt, ↓reduceDIte]
        unfold Cprev heightThrough
        refine sum_congr rfl fun t _ => ?_
        have hiff : t < u.castSucc ↔ t ≤ prev.castSucc := by
          simp only [Fin.lt_def, Fin.le_def, Fin.val_castSucc, hn, prev]; omega
        simp only [hiff]
      have hmono_u : C prev.castSucc ≤ C u.castSucc := by
        have h := hC_mono prev
        have heq : prev.succ = u.castSucc := Fin.ext (by simp [prev, hn])
        rwa [heq] at h
      rw [hI, sum_insert hnot, ← ih prev rfl, hcp]
      exact (sum_range_add_sum_Ico f hmono_u).symm.trans (add_comm _ _)
  have hleg_eq : ∀ {i u : Fin m}, i ≤ u → ∀ {c : ℕ},
      c ∈ Ico (Cprev i.castSucc) (C i.castSucc) →
      (univ.filter fun t : Fin (m + 1) => t < u.castSucc ∧ c < heightThrough x t).card =
        u.val - i.val := by
    intro i u hiu c hc
    obtain ⟨hlo, hhi⟩ := mem_Ico.mp hc
    simp only [C, Fin.val_castSucc, i.isLt, ↓reduceDIte] at hhi
    have hset : (univ.filter fun t : Fin (m + 1) => t < u.castSucc ∧ c < heightThrough x t) =
        Ico i.castSucc u.castSucc := by
      ext t
      simp only [mem_filter, mem_univ, true_and, mem_Ico]
      by_cases hit : i.castSucc ≤ t
      · have hht : heightThrough x i.castSucc ≤ heightThrough x t := by
          unfold heightThrough
          refine Finset.sum_le_sum fun w _ => ?_
          split_ifs with h1 h2
          · exact le_rfl
          · exact (h2 (le_trans h1 hit)).elim
          · exact Nat.zero_le _
          · exact le_rfl
        have hct : c < heightThrough x t := lt_of_lt_of_le hhi hht
        simp [hit, hct]
      · have hti : heightThrough x t ≤ Cprev i.castSucc := by
          unfold heightThrough Cprev
          refine Finset.sum_le_sum fun w _ => ?_
          have hlt_ti : t < i.castSucc := not_le.mp hit
          split_ifs with h1 h2
          · exact le_rfl
          · exact (h2 (lt_of_le_of_lt h1 hlt_ti)).elim
          · exact Nat.zero_le _
          · exact le_rfl
        simp [hit, not_lt.mpr (le_trans hti hlo)]
    rw [hset, Fin.card_Ico]
    rfl
  calc
    dStar (posMod r (m + 1) k) A_big B_big
        = ∑ i : Fin m, ∑ c ∈ Ico (Cprev i.castSucc) (C i.castSucc),
            ∑ u : Fin m,
              if i ≤ u ∧ (m + 1) * (C u.castSucc - 1 - c) < r * (u.val - i.val + 1) ∧
                  r * (u.val - i.val) < (m + 1) * (C u.castSucc - 1 - c + 1)
              then 1 else 0 := by
          rw [hLHS_sum]
          refine sum_congr rfl fun i _ => sum_congr rfl fun c hc => ?_
          exact hper_cell i c (mem_Ico.mp hc).1 (mem_Ico.mp hc).2
    _ = ∑ i : Fin m, ∑ u : Fin m, ∑ c ∈ Ico (Cprev i.castSucc) (C i.castSucc),
          if i ≤ u ∧ (m + 1) * (C u.castSucc - 1 - c) < r * (u.val - i.val + 1) ∧
              r * (u.val - i.val) < (m + 1) * (C u.castSucc - 1 - c + 1)
          then 1 else 0 := by
          refine sum_congr rfl fun i _ => sum_comm
    _ = ∑ u : Fin m, ∑ i : Fin m, ∑ c ∈ Ico (Cprev i.castSucc) (C i.castSucc),
          if i ≤ u ∧ (m + 1) * (C u.castSucc - 1 - c) < r * (u.val - i.val + 1) ∧
              r * (u.val - i.val) < (m + 1) * (C u.castSucc - 1 - c + 1)
          then 1 else 0 := sum_comm
    _ = ∑ u : Fin m, ∑ c ∈ range (C u.castSucc),
          let arm := C u.castSucc - 1 - c
          let leg := (univ.filter fun t : Fin (m + 1) => t < u.castSucc ∧ c < heightThrough x t).card
          if (m + 1) * arm < r * (leg + 1) ∧ r * leg < (m + 1) * (arm + 1) then 1 else 0 := by
          refine sum_congr rfl fun u _ => ?_
          rw [hsplit_col u]
          have hsub :
              (∑ i : Fin m, ∑ c ∈ Ico (Cprev i.castSucc) (C i.castSucc),
                if i ≤ u ∧ (m + 1) * (C u.castSucc - 1 - c) < r * (u.val - i.val + 1) ∧
                    r * (u.val - i.val) < (m + 1) * (C u.castSucc - 1 - c + 1)
                then 1 else 0) =
              ∑ i ∈ Iic u, ∑ c ∈ Ico (Cprev i.castSucc) (C i.castSucc),
                if (m + 1) * (C u.castSucc - 1 - c) < r * (u.val - i.val + 1) ∧
                    r * (u.val - i.val) < (m + 1) * (C u.castSucc - 1 - c + 1)
                then 1 else 0 := by
            symm
            rw [← sum_subset (subset_univ (Iic u))]
            · refine sum_congr rfl fun i hi => sum_congr rfl fun c _ => by
                simp only [mem_Iic.mp hi, true_and]
            · intro i _ hni
              have hnot : ¬ (i ≤ u) := fun h => hni (mem_Iic.mpr h)
              apply Finset.sum_eq_zero; intro c _; simp [hnot]
          rw [hsub]
          refine sum_congr rfl fun i hi => sum_congr rfl fun c hc => ?_
          simp only [hleg_eq (mem_Iic.mp hi) hc]
    _ = good x := by
          unfold good
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_last, lt_self_iff_false, ↓reduceIte, add_zero]
          refine sum_congr rfl fun u _ => ?_
          have hu : u.val + 1 < m + 1 := Nat.succ_lt_succ u.isLt
          simp only [C, Fin.val_castSucc, u.isLt, hu, ↓reduceDIte, ↓reduceIte]

/-! ## Module M8: Final Assembly, Archive Factorization & Manifest `(q, t)`-Symmetry -/

/-- Embed `Poly = Polynomial ℤ` as `t = MvPolynomial.X 1` in `Bivariate = MvPolynomial (Fin 2) ℤ`. -/
noncomputable def embedT : Poly →+* Bivariate :=
  Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 1)

@[simp] lemma embedT_C (z : ℤ) : embedT (Polynomial.C z) = MvPolynomial.C z := by
  simp [embedT]

@[simp] lemma embedT_Tvar : embedT Tvar = MvPolynomial.X 1 := by
  simp [embedT, Tvar]

@[simp] lemma embedT_Tvar_pow (d : ℕ) : embedT (Tvar ^ d) = MvPolynomial.X 1 ^ d := by
  rw [map_pow, embedT_Tvar]

/-- Swap the two variables `q = X 0` and `t = X 1` in `Bivariate`. -/
noncomputable def swapQT : Bivariate →ₐ[ℤ] Bivariate :=
  MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1)

lemma swapQT_X0 : swapQT (MvPolynomial.X 0) = MvPolynomial.X 1 := by
  simp [swapQT]

lemma swapQT_X1 : swapQT (MvPolynomial.X 1) = MvPolynomial.X 0 := by
  simp [swapQT]

lemma swapQT_qtMonomial (a b : ℕ) : swapQT (qtMonomial a b) = qtMonomial b a := by
  unfold qtMonomial
  rw [map_mul, map_pow, map_pow, swapQT_X0, swapQT_X1, mul_comm]

/-- Diagonal-adjacent archive factor `Wdiag N = ∑_{a=0}^N q^{N - a} wT(a; t)`. -/
noncomputable def Wdiag (N : ℕ) : Bivariate :=
  ∑ a ∈ range (N + 1), MvPolynomial.X 0 ^ (N - a) * embedT (wT a)

/-- Off-diagonal archive factor `Woff N = ∑_{a=0}^N q^{N - a} wK(N - a; t) wT(a; t)`. -/
noncomputable def Woff (N : ℕ) : Bivariate :=
  ∑ a ∈ range (N + 1), MvPolynomial.X 0 ^ (N - a) * embedT (wK (N - a) * wT a)

lemma Wdiag_closed (N : ℕ) :
    Wdiag N =
      (∑ a ∈ range (N + 1), qtMonomial (N - a) a) -
        ∑ a ∈ range N, qtMonomial (N - 1 - a) a := by
  cases N with
  | zero => simp [Wdiag, wT, qtMonomial]
  | succ n =>
    unfold Wdiag
    conv_lhs => rw [sum_range_succ']
    conv_rhs => arg 1; rw [sum_range_succ']
    have hw0 : embedT (wT 0) = 1 := by simp [wT]
    rw [hw0, mul_one, Nat.sub_zero]
    have hrest :
        (∑ a ∈ range (n + 1), MvPolynomial.X 0 ^ (n + 1 - (a + 1)) * embedT (wT (a + 1))) =
        (∑ a ∈ range (n + 1), qtMonomial (n - a) (a + 1)) -
          ∑ a ∈ range (n + 1), qtMonomial (n - a) a := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun a _ => ?_
      have hwt : embedT (wT (a + 1)) = MvPolynomial.X 1 ^ (a + 1) - MvPolynomial.X 1 ^ a := by
        simp [wT]
      rw [hwt, Nat.succ_sub_succ_eq_sub, mul_sub]
      rfl
    rw [hrest]
    have htop : (MvPolynomial.X 0 : Bivariate) ^ (n + 1) = qtMonomial (n + 1) 0 := by
      simp [qtMonomial]
    rw [htop]
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
    ring

lemma swapQT_Wdiag (N : ℕ) : swapQT (Wdiag N) = Wdiag N := by
  rw [Wdiag_closed, map_sub, map_sum, map_sum]
  have h1 : (∑ a ∈ range (N + 1), swapQT (qtMonomial (N - a) a)) =
      ∑ a ∈ range (N + 1), qtMonomial (N - a) a := by
    refine Finset.sum_bij (fun a _ => N - a) ?_ ?_ ?_ ?_
    · intro a ha; simp only [mem_range] at ha ⊢; omega
    · intro a ha b hb heq; simp only [mem_range] at ha hb; omega
    · intro b hb; simp only [mem_range] at hb
      exact ⟨N - b, mem_range.mpr (by omega), by omega⟩
    · intro a ha
      simp only [mem_range] at ha
      rw [swapQT_qtMonomial, show N - (N - a) = a by omega]
  have h2 : (∑ a ∈ range N, swapQT (qtMonomial (N - 1 - a) a)) =
      ∑ a ∈ range N, qtMonomial (N - 1 - a) a := by
    refine Finset.sum_bij (fun a _ => N - 1 - a) ?_ ?_ ?_ ?_
    · intro a ha; simp only [mem_range] at ha ⊢; omega
    · intro a ha b hb heq; simp only [mem_range] at ha hb; omega
    · intro b hb; simp only [mem_range] at hb
      exact ⟨N - 1 - b, mem_range.mpr (by omega), by omega⟩
    · intro a ha
      simp only [mem_range] at ha
      rw [swapQT_qtMonomial, show N - 1 - (N - 1 - a) = a by omega]
  rw [h1, h2]

lemma Woff_eq_Wdiag_sub (N : ℕ) :
    Woff (N + 1) = Wdiag (N + 1) - MvPolynomial.X 0 * MvPolynomial.X 1 * Wdiag N := by
  unfold Woff Wdiag
  conv_lhs => rw [sum_range_succ]
  conv_rhs => arg 1; rw [sum_range_succ]
  rw [Nat.sub_self, pow_zero, one_mul, one_mul]
  have hwk0 : wK 0 = 1 := by simp [wK]
  rw [hwk0, one_mul, mul_sum]
  have hbody :
      (∑ a ∈ range (N + 1), MvPolynomial.X 0 ^ (N + 1 - a) * embedT (wK (N + 1 - a) * wT a)) =
      (∑ a ∈ range (N + 1), MvPolynomial.X 0 ^ (N + 1 - a) * embedT (wT a)) -
        ∑ a ∈ range (N + 1), MvPolynomial.X 0 * MvPolynomial.X 1 *
          (MvPolynomial.X 0 ^ (N - a) * embedT (wT a)) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun a ha => ?_
    have hlt : a < N + 1 := mem_range.mp ha
    have hpos : N + 1 - a ≠ 0 := by omega
    have hwk : wK (N + 1 - a) = 1 - Tvar := by simp [wK, hpos]
    have hpow : (MvPolynomial.X 0 : Bivariate) ^ (N + 1 - a) =
        MvPolynomial.X 0 * MvPolynomial.X 0 ^ (N - a) := by
      rw [show N + 1 - a = (N - a) + 1 by omega, pow_succ']
    rw [hwk, map_mul, map_sub, map_one, embedT_Tvar, hpow]
    ring
  rw [hbody]
  ring

lemma swapQT_Woff (N : ℕ) : swapQT (Woff N) = Woff N := by
  cases N with
  | zero => simp [Woff, wK, wT]
  | succ n =>
    rw [Woff_eq_Wdiag_sub, map_sub, map_mul, map_mul, swapQT_X0, swapQT_X1, swapQT_Wdiag,
      swapQT_Wdiag]
    ring

/-- Maximum possible `triArea` / archive sum `Emax = ∑_{i=0}^{m-1} H_{i+1}`. -/
def Emax (r m k : ℕ) : ℕ :=
  ∑ i : Fin m, lineH r (m + 1) k (i.val + 1)

/-- Valid strictly upper-triangular `(m+1) × (m+1)` archive matrix `S`. -/
def isValidArchive (r m k : ℕ) (S : Fin (m + 1) → Fin (m + 1) → ℕ) : Prop :=
  (∀ i j, j ≤ i → S i j = 0) ∧
  (∀ i, ∑ j : Fin (m + 1), S i j ≤ bVec r (m + 1) k i + ∑ p : Fin (m + 1), S p i)

instance instDecidableIsValidArchive (r m k : ℕ) (S : Fin (m + 1) → Fin (m + 1) → ℕ) :
    Decidable (isValidArchive r m k S) := by
  unfold isValidArchive; infer_instance

/-- Finite set of valid archives bounded by `Emax`. -/
def validArchives (r m k : ℕ) : Finset (Fin (m + 1) → Fin (m + 1) → ℕ) :=
  (boundedMats (m + 1) (Emax r m k)).filter (isValidArchive r m k)

/-- Telescoping bound: every valid archive has total entry sum `≤ Emax r m k`. -/
lemma isValidArchive_sum_le {r m k : ℕ} {S : Fin (m + 1) → Fin (m + 1) → ℕ}
    (hS : isValidArchive r m k S) :
    (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), S i j) ≤ Emax r m k := by
  -- Step 1: for every cut u : Fin m, flow crossing u is ≤ lineH (u + 1)
  have hcut : ∀ u : Fin m,
      (∑ p : Fin (m + 1), ∑ j : Fin (m + 1),
        if p.val ≤ u.val ∧ u.val < j.val then S p j else 0) ≤
      lineH r (m + 1) k (u.val + 1) := by
    intro u
    have hsum_le :
        (∑ p ∈ Iic u.castSucc, ∑ j : Fin (m + 1), S p j) ≤
        (∑ p ∈ Iic u.castSucc, bVec r (m + 1) k p) +
          ∑ p ∈ Iic u.castSucc, ∑ q : Fin (m + 1), S q p := by
      rw [← sum_add_distrib]
      exact Finset.sum_le_sum fun p _ => hS.2 p
    have hsplitL :
        (∑ p ∈ Iic u.castSucc, ∑ j : Fin (m + 1), S p j) =
        (∑ p ∈ Iic u.castSucc, ∑ j ∈ Iic u.castSucc, S p j) +
          ∑ p : Fin (m + 1), ∑ j : Fin (m + 1),
            if p.val ≤ u.val ∧ u.val < j.val then S p j else 0 := by
      have hinner : ∀ p : Fin (m + 1),
          (∑ j : Fin (m + 1), S p j) =
          (∑ j ∈ Iic u.castSucc, S p j) +
            ∑ j : Fin (m + 1), if u.val < j.val then S p j else 0 := by
        intro p
        rw [← sum_filter]
        have hcompl : (univ.filter fun j : Fin (m + 1) => u.val < j.val) = (Iic u.castSucc)ᶜ := by
          ext j; simp only [mem_filter, mem_univ, true_and, mem_compl, mem_Iic, Fin.le_def,
            Fin.val_castSucc]; omega
        rw [hcompl, sum_add_sum_compl]
      simp_rw [hinner]
      rw [sum_add_distrib]
      congr 1
      have hf : (univ.filter fun p : Fin (m + 1) => p ≤ u.castSucc) = Iic u.castSucc := by
        ext p; simp
      calc
        (∑ p ∈ Iic u.castSucc, ∑ j : Fin (m + 1), if u.val < j.val then S p j else 0)
            = ∑ p : Fin (m + 1), if p ≤ u.castSucc then
                ∑ j : Fin (m + 1), if u.val < j.val then S p j else 0 else 0 := by
              rw [← sum_filter, hf]
        _ = ∑ p : Fin (m + 1), ∑ j : Fin (m + 1),
              if p.val ≤ u.val ∧ u.val < j.val then S p j else 0 := by
              refine sum_congr rfl fun p _ => ?_
              by_cases hp : p.val ≤ u.val
              · have hp' : p ≤ u.castSucc := hp
                rw [if_pos hp']
                refine sum_congr rfl fun j _ => by simp [hp]
              · have hp' : ¬ (p ≤ u.castSucc) := hp
                rw [if_neg hp']
                symm; apply Finset.sum_eq_zero; intro j _; simp [hp]
    have hsplitR :
        (∑ p ∈ Iic u.castSucc, ∑ q : Fin (m + 1), S q p) =
        ∑ p ∈ Iic u.castSucc, ∑ q ∈ Iic u.castSucc, S p q := by
      rw [sum_comm]
      calc
        (∑ q : Fin (m + 1), ∑ p ∈ Iic u.castSucc, S q p)
            = ∑ q ∈ Iic u.castSucc, ∑ p ∈ Iic u.castSucc, S q p := by
              symm
              apply Finset.sum_subset (subset_univ _)
              intro q _ hnq
              apply Finset.sum_eq_zero
              intro p hp
              have hle : p ≤ q := by
                have h1 : p ≤ u.castSucc := mem_Iic.mp hp
                have h2 : ¬ (q ≤ u.castSucc) := fun h => hnq (mem_Iic.mpr h)
                exact le_trans h1 (le_of_lt (not_le.mp h2))
              exact hS.1 q p hle
        _ = ∑ p ∈ Iic u.castSucc, ∑ q ∈ Iic u.castSucc, S p q := rfl
    have hb_pref : (∑ p ∈ Iic u.castSucc, bVec r (m + 1) k p) = lineH r (m + 1) k (u.val + 1) := by
      have hbij : (∑ p ∈ Iic u.castSucc, bVec r (m + 1) k p) =
          ∑ t ∈ range (u.val + 1), (lineH r (m + 1) k (t + 1) - lineH r (m + 1) k t) := by
        symm
        refine Finset.sum_bij (fun t ht => (⟨t, by simp at ht; omega⟩ : Fin (m + 1))) ?_ ?_ ?_ ?_
        · intro t ht; simp only [mem_range] at ht; simp only [mem_Iic, Fin.le_def, Fin.val_castSucc]; omega
        · intro a _ b _ h; exact congrArg Fin.val h
        · intro p hp
          have hpu : p ≤ u.castSucc := mem_Iic.mp hp
          have hpu' : p.val ≤ u.val := by simpa [Fin.le_def, Fin.val_castSucc] using hpu
          exact ⟨p.val, mem_range.mpr (by omega), Fin.ext rfl⟩
        · intro _ _; rfl
      rw [hbij, vecSum_bVec_prefix r (m + 1) k (u.val + 1) (by omega)]
    rw [hsplitL, hsplitR, hb_pref] at hsum_le
    omega
  -- Step 2: sum hcut over u : Fin m; every pair p < j appears j - p ≥ 1 times!
  calc
    (∑ p : Fin (m + 1), ∑ j : Fin (m + 1), S p j)
        ≤ ∑ p : Fin (m + 1), ∑ j : Fin (m + 1),
            ∑ u : Fin m, if p.val ≤ u.val ∧ u.val < j.val then S p j else 0 := by
          refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun j _ => ?_
          by_cases hpj : p < j
          · let u0 : Fin m := ⟨p.val, by have : p.val < j.val := hpj; omega⟩
            have hle : (if p.val ≤ u0.val ∧ u0.val < j.val then S p j else 0) ≤
                ∑ u : Fin m, if p.val ≤ u.val ∧ u.val < j.val then S p j else 0 :=
              Finset.single_le_sum (f := fun u : Fin m => if p.val ≤ u.val ∧ u.val < j.val then S p j else 0)
                (fun _ _ => Nat.zero_le _) (mem_univ u0)
            have hcond : p.val ≤ u0.val ∧ u0.val < j.val := ⟨le_rfl, hpj⟩
            rwa [if_pos hcond] at hle
          · rw [hS.1 p j (not_lt.mp hpj)]
            exact Nat.zero_le _
    _ = ∑ u : Fin m, ∑ p : Fin (m + 1), ∑ j : Fin (m + 1),
          if p.val ≤ u.val ∧ u.val < j.val then S p j else 0 := by
          trans (∑ p : Fin (m + 1), ∑ u : Fin m, ∑ j : Fin (m + 1),
            if p.val ≤ u.val ∧ u.val < j.val then S p j else 0)
          · exact sum_congr rfl fun p _ => sum_comm
          · exact sum_comm
    _ ≤ ∑ u : Fin m, lineH r (m + 1) k (u.val + 1) := Finset.sum_le_sum fun u _ => hcut u
    _ = Emax r m k := rfl

lemma isValidArchive_mem {r m k : ℕ} {S : Fin (m + 1) → Fin (m + 1) → ℕ}
    (hS : isValidArchive r m k S) : S ∈ validArchives r m k := by
  unfold validArchives
  rw [mem_filter, mem_boundedMats]
  refine ⟨fun i j => ?_, hS⟩
  have h1 : S i j ≤ ∑ j' : Fin (m + 1), S i j' :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ j)
  have h2 : (∑ j' : Fin (m + 1), S i j') ≤ ∑ i' : Fin (m + 1), ∑ j' : Fin (m + 1), S i' j' :=
    Finset.single_le_sum (f := fun i' : Fin (m + 1) => ∑ j' : Fin (m + 1), S i' j')
      (fun _ _ => Nat.zero_le _) (mem_univ i)
  exact le_trans (le_trans h1 h2) (isValidArchive_sum_le hS)

/-- Helper: `snocVec A 0 ≤ b + consVec 0 A` implies `A ∈ validAreaVecs r m k`. -/
lemma mem_validAreaVecs_of_le {r m k : ℕ} {A : Vec m}
    (h : snocVec A 0 ≤ bVec r (m + 1) k + consVec 0 A) :
    A ∈ validAreaVecs r m k := by
  rw [mem_validAreaVecs]
  refine ⟨fun i => ?_, h⟩
  induction hn : i.val generalizing i with
  | zero =>
    have h0 : snocVec A 0 0 ≤ (bVec r (m + 1) k + consVec 0 A) 0 := h 0
    have h0' : (0 : Fin (m + 1)) = i.castSucc := Fin.ext hn.symm
    rw [Pi.add_apply, consVec_zero, add_zero] at h0
    rw [h0', snocVec_castSucc] at h0
    simpa [bVec, lineH_zero, hn] using h0
  | succ j ih =>
    let prev : Fin m := ⟨j, by omega⟩
    have hprev := ih prev rfl
    have hstep : snocVec A 0 prev.succ ≤ (bVec r (m + 1) k + consVec 0 A) prev.succ := h prev.succ
    have hps : prev.succ = i.castSucc := Fin.ext (by simp [prev, hn])
    rw [hps, snocVec_castSucc, Pi.add_apply, ← hps, consVec_succ] at hstep
    have hleH : lineH r (m + 1) k (j + 1) ≤ lineH r (m + 1) k (j + 1 + 1) :=
      lineH_mono r (m + 1) k (Nat.le_succ _)
    simp only [bVec, prev, Fin.val_succ] at hstep
    dsimp only [prev] at hprev
    omega

/-- Step M8.2: fixed-area `e` polynomial equals `∑ ρ, u', v', K(u', v') * T(b + (0,v'), (u',0) + ρ)`. -/
theorem area_coeff_eq_KT {r m k : ℕ} (hr : 2 ≤ r) (hm : 1 ≤ m)
    (hcop : Nat.Coprime r (m + 1)) (hk : k = 1 ∨ k = 2) (e : ℕ) :
    (∑ A ∈ (validAreaVecs r m k).filter (fun A => vecSum A = e),
        Tvar ^ dStar (posMod r (m + 1) k) (snocVec A 0)
          (bVec r (m + 1) k + consVec 0 A)) =
      ∑ ρ ∈ wordsFinset (m + 1) (r - 1),
        ∑ u' ∈ wordsFinset m e, ∑ v' ∈ wordsFinset m e,
          K m u' v' * T (m + 1) (bVec r (m + 1) k + consVec 0 v') (snocVec u' 0 + ρ) := by
  have hs : 2 ≤ m + 1 := by omega
  let pos₀ : Vec (m + 1) := posMod r (m + 1) k
  let b : Vec (m + 1) := bVec r (m + 1) k
  let n : ℕ := r - 1
  have hinj : Function.Injective pos₀ := posMod_inj hr hs hcop hk
  have hinj_drop : Function.Injective (dropLast pos₀) := pos₀_dropLast_inj hinj
  have hbn : vecSum b = n := vecSum_bVec hr hs hk
  have hsum_snoc : ∀ A : Vec m, vecSum (snocVec A 0) = vecSum A := fun A => by
    rw [vecSum_succ, dropLast_snocVec, snocVec_last, add_zero]
  have hsum_cons : ∀ A : Vec m, vecSum (consVec 0 A) = vecSum A := fun A => by
    rw [vecSum_succ_first, dropFirst_consVec, consVec_zero, zero_add]
  -- Step 1: rewrite LHS using Hn over wordsFinset m e
  have h1 :
      (∑ A ∈ (validAreaVecs r m k).filter (fun A => vecSum A = e),
        Tvar ^ dStar pos₀ (snocVec A 0) (b + consVec 0 A)) =
      ∑ A ∈ wordsFinset m e, Hn pos₀ n (snocVec A 0) (b + consVec 0 A) := by
    have hfilt : (validAreaVecs r m k).filter (fun A => vecSum A = e) =
        (wordsFinset m e).filter (fun A => snocVec A 0 ≤ b + consVec 0 A) := by
      ext A
      simp only [mem_filter, mem_wordsFinset]
      constructor
      · rintro ⟨hV, he⟩; exact ⟨he, (mem_validAreaVecs.mp hV).2⟩
      · rintro ⟨he, hle⟩; exact ⟨mem_validAreaVecs_of_le hle, he⟩
    rw [hfilt, sum_filter]
    refine sum_congr rfl fun A hA => ?_
    have hsumB : vecSum (b + consVec 0 A) = vecSum (snocVec A 0) + n := by
      rw [vecSum_add, hbn, hsum_cons, hsum_snoc]; omega
    unfold Hn
    simp only [hsumB, and_true]
  rw [h1]
  -- Step 2: insert psi_eq on wordsFinset (m + 1) (e + n)
  have h2 :
      (∑ A ∈ wordsFinset m e, Hn pos₀ n (snocVec A 0) (b + consVec 0 A)) =
      ∑ A ∈ wordsFinset m e, ∑ Z ∈ wordsFinset (m + 1) (e + n),
        Hn pos₀ n (snocVec A 0) Z *
          ∑ u ∈ wordsFinset (m + 1) (e + n), ∑ v ∈ wordsFinset (m + 1) (e + n),
            R (m + 1) pos₀ (b + consVec 0 A) u * T (m + 1) u v * L (m + 1) pos₀ Z v := by
    refine sum_congr rfl fun A hA => ?_
    have hAe : vecSum A = e := mem_wordsFinset.mp hA
    have hBmem : b + consVec 0 A ∈ wordsFinset (m + 1) (e + n) := by
      rw [mem_wordsFinset, vecSum_add, hbn, hsum_cons, hAe]; omega
    symm
    rw [Finset.sum_eq_single (b + consVec 0 A)]
    · rw [psi_eq hinj (b + consVec 0 A) (b + consVec 0 A) (mem_wordsFinset.mp hBmem)
        (mem_wordsFinset.mp hBmem), if_pos rfl, mul_one]
    · intro Z hZ hne
      rw [psi_eq hinj Z (b + consVec 0 A) (mem_wordsFinset.mp hZ) (mem_wordsFinset.mp hBmem),
        if_neg (Ne.symm hne), mul_zero]
    · intro hnot; exact (hnot hBmem).elim
  rw [h2]
  -- Step 3: pull (u, v) outside, apply Hn_intertwine on Z!
  have h3 :
      (∑ A ∈ wordsFinset m e, ∑ Z ∈ wordsFinset (m + 1) (e + n),
        Hn pos₀ n (snocVec A 0) Z *
          ∑ u ∈ wordsFinset (m + 1) (e + n), ∑ v ∈ wordsFinset (m + 1) (e + n),
            R (m + 1) pos₀ (b + consVec 0 A) u * T (m + 1) u v * L (m + 1) pos₀ Z v) =
      ∑ A ∈ wordsFinset m e,
        ∑ u ∈ wordsFinset (m + 1) (e + n), ∑ v ∈ wordsFinset (m + 1) (e + n),
          R (m + 1) pos₀ (b + consVec 0 A) u * T (m + 1) u v *
            ∑ ρ ∈ wordsFinset (m + 1) n, if ρ ≤ v then L (m + 1) pos₀ (snocVec A 0) (v - ρ) else 0 := by
    refine sum_congr rfl fun A hA => ?_
    have hAe : vecSum A = e := mem_wordsFinset.mp hA
    have hsnoc_sum : vecSum (snocVec A 0) + n = e + n := by rw [hsum_snoc, hAe]
    calc
      (∑ Z ∈ wordsFinset (m + 1) (e + n), Hn pos₀ n (snocVec A 0) Z *
          ∑ u ∈ wordsFinset (m + 1) (e + n), ∑ v ∈ wordsFinset (m + 1) (e + n),
            R (m + 1) pos₀ (b + consVec 0 A) u * T (m + 1) u v * L (m + 1) pos₀ Z v)
          = ∑ Z ∈ wordsFinset (m + 1) (e + n),
              ∑ u ∈ wordsFinset (m + 1) (e + n), ∑ v ∈ wordsFinset (m + 1) (e + n),
                R (m + 1) pos₀ (b + consVec 0 A) u * T (m + 1) u v *
                  (Hn pos₀ n (snocVec A 0) Z * L (m + 1) pos₀ Z v) := by
            refine sum_congr rfl fun Z _ => ?_
            rw [mul_sum]
            refine sum_congr rfl fun u _ => ?_
            rw [mul_sum]
            refine sum_congr rfl fun v _ => by ring
      _ = ∑ u ∈ wordsFinset (m + 1) (e + n), ∑ v ∈ wordsFinset (m + 1) (e + n),
            R (m + 1) pos₀ (b + consVec 0 A) u * T (m + 1) u v *
              ∑ Z ∈ wordsFinset (m + 1) (vecSum (snocVec A 0) + n),
                Hn pos₀ n (snocVec A 0) Z * L (m + 1) pos₀ Z v := by
            rw [sum_comm]
            refine sum_congr rfl fun u _ => ?_
            rw [sum_comm]
            refine sum_congr rfl fun v _ => ?_
            rw [hsnoc_sum, ← mul_sum]
      _ = _ := by
            refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
            rw [Hn_intertwine hinj n (snocVec A 0) v]
  rw [h3]
  -- Step 4: apply L_of_last_zero (re-indexing v = snocVec u' 0 + ρ) and slope_eq (re-indexing u = b + consVec 0 v')
  have h4 :
      (∑ A ∈ wordsFinset m e,
        ∑ u ∈ wordsFinset (m + 1) (e + n), ∑ v ∈ wordsFinset (m + 1) (e + n),
          R (m + 1) pos₀ (b + consVec 0 A) u * T (m + 1) u v *
            ∑ ρ ∈ wordsFinset (m + 1) n, if ρ ≤ v then L (m + 1) pos₀ (snocVec A 0) (v - ρ) else 0) =
      ∑ A ∈ wordsFinset m e,
        ∑ ρ ∈ wordsFinset (m + 1) n,
          ∑ u' ∈ wordsFinset m e, ∑ v' ∈ wordsFinset m e,
            (L m (dropLast pos₀) A u' * R m (dropLast pos₀) A v') *
              T (m + 1) (b + consVec 0 v') (snocVec u' 0 + ρ) := by
    refine sum_congr rfl fun A _ => ?_
    -- Pull ρ to the outside
    have hpull :
        (∑ u ∈ wordsFinset (m + 1) (e + n), ∑ v ∈ wordsFinset (m + 1) (e + n),
          R (m + 1) pos₀ (b + consVec 0 A) u * T (m + 1) u v *
            ∑ ρ ∈ wordsFinset (m + 1) n, if ρ ≤ v then L (m + 1) pos₀ (snocVec A 0) (v - ρ) else 0) =
        ∑ ρ ∈ wordsFinset (m + 1) n,
          ∑ v ∈ wordsFinset (m + 1) (e + n),
            (if ρ ≤ v then L (m + 1) pos₀ (snocVec A 0) (v - ρ) else 0) *
              ∑ u ∈ wordsFinset (m + 1) (e + n),
                R (m + 1) pos₀ (b + consVec 0 A) u * T (m + 1) u v := by
      calc
        _ = ∑ u ∈ wordsFinset (m + 1) (e + n), ∑ v ∈ wordsFinset (m + 1) (e + n),
              ∑ ρ ∈ wordsFinset (m + 1) n,
                (if ρ ≤ v then L (m + 1) pos₀ (snocVec A 0) (v - ρ) else 0) *
                  (R (m + 1) pos₀ (b + consVec 0 A) u * T (m + 1) u v) := by
              refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
              rw [mul_sum]
              refine sum_congr rfl fun ρ _ => by ring
        _ = ∑ u ∈ wordsFinset (m + 1) (e + n), ∑ ρ ∈ wordsFinset (m + 1) n,
              ∑ v ∈ wordsFinset (m + 1) (e + n),
                (if ρ ≤ v then L (m + 1) pos₀ (snocVec A 0) (v - ρ) else 0) *
                  (R (m + 1) pos₀ (b + consVec 0 A) u * T (m + 1) u v) := by
              refine sum_congr rfl fun u _ => sum_comm
        _ = ∑ ρ ∈ wordsFinset (m + 1) n, ∑ u ∈ wordsFinset (m + 1) (e + n),
              ∑ v ∈ wordsFinset (m + 1) (e + n),
                (if ρ ≤ v then L (m + 1) pos₀ (snocVec A 0) (v - ρ) else 0) *
                  (R (m + 1) pos₀ (b + consVec 0 A) u * T (m + 1) u v) := sum_comm
        _ = ∑ ρ ∈ wordsFinset (m + 1) n, ∑ v ∈ wordsFinset (m + 1) (e + n),
              ∑ u ∈ wordsFinset (m + 1) (e + n),
                (if ρ ≤ v then L (m + 1) pos₀ (snocVec A 0) (v - ρ) else 0) *
                  (R (m + 1) pos₀ (b + consVec 0 A) u * T (m + 1) u v) := by
              refine sum_congr rfl fun ρ _ => sum_comm
        _ = _ := by
              refine sum_congr rfl fun ρ _ => sum_congr rfl fun v _ => by rw [← mul_sum]
    rw [hpull]
    refine sum_congr rfl fun ρ hρ => ?_
    have hρn : vecSum ρ = n := mem_wordsFinset.mp hρ
    -- Re-index u via slope_eq
    have hu_reidx : ∀ v : Vec (m + 1),
        (∑ u ∈ wordsFinset (m + 1) (e + n),
          R (m + 1) pos₀ (b + consVec 0 A) u * T (m + 1) u v) =
        ∑ v' ∈ wordsFinset m e,
          R m (dropLast pos₀) A v' * T (m + 1) (b + consVec 0 v') v := by
      intro v
      have hfilt :
          (∑ u ∈ wordsFinset (m + 1) (e + n),
            R (m + 1) pos₀ (b + consVec 0 A) u * T (m + 1) u v) =
          ∑ u ∈ (wordsFinset (m + 1) (e + n)).filter (fun u => u 0 = b 0 ∧ dropFirst b ≤ dropFirst u),
            R m (dropLast pos₀) A (dropFirst u - dropFirst b) * T (m + 1) u v := by
        rw [sum_filter]
        refine sum_congr rfl fun u _ => ?_
        rw [slope_eq hr hm hk A u]
        by_cases hcond : u 0 = b 0 ∧ dropFirst b ≤ dropFirst u
        · simp [hcond, pos₀, b]
        · simp [hcond, pos₀, b]
      rw [hfilt]
      symm
      refine Finset.sum_bij (fun v' _ => b + consVec 0 v') ?_ ?_ ?_ ?_
      · intro v' hv'
        have hv'e : vecSum v' = e := mem_wordsFinset.mp hv'
        rw [mem_filter, mem_wordsFinset]
        refine ⟨by rw [vecSum_add, hbn, hsum_cons, hv'e]; omega, ?_, ?_⟩
        · simp
        · intro i; simp [dropFirst]
      · intro v₁ _ v₂ _ heq
        ext i
        have := congrFun heq i.succ
        simp only [Pi.add_apply, consVec_succ] at this
        omega
      · intro u hu
        rw [mem_filter, mem_wordsFinset] at hu
        rcases hu with ⟨husum, hu0, hule⟩
        let v' : Vec m := dropFirst u - dropFirst b
        have hu_eq : b + consVec 0 v' = u := by
          apply vec_ext_first
          · simp [hu0]
          · ext i; have h1 : dropFirst b i ≤ dropFirst u i := hule i; simp [v', dropFirst] at h1 ⊢; omega
        have hv'sum : vecSum v' = e := by
          have : vecSum (b + consVec 0 v') = e + n := by rw [hu_eq, husum]
          rw [vecSum_add, hbn, hsum_cons] at this; omega
        exact ⟨v', mem_wordsFinset.mpr hv'sum, hu_eq⟩
      · intro v' _
        have hdrop : dropFirst (b + consVec 0 v') - dropFirst b = v' := by
          ext i; simp [dropFirst]
        rw [hdrop]
    -- Re-index v via L_of_last_zero
    have hv_filt :
        (∑ v ∈ wordsFinset (m + 1) (e + n),
          (if ρ ≤ v then L (m + 1) pos₀ (snocVec A 0) (v - ρ) else 0) *
            ∑ u ∈ wordsFinset (m + 1) (e + n), R (m + 1) pos₀ (b + consVec 0 A) u * T (m + 1) u v) =
        ∑ v ∈ (wordsFinset (m + 1) (e + n)).filter (fun v => ρ ≤ v ∧ (v - ρ) (Fin.last m) = 0),
          L m (dropLast pos₀) A (dropLast (v - ρ)) *
            ∑ v' ∈ wordsFinset m e, R m (dropLast pos₀) A v' * T (m + 1) (b + consVec 0 v') v := by
      rw [sum_filter]
      refine sum_congr rfl fun v _ => ?_
      rw [hu_reidx v]
      by_cases h1 : ρ ≤ v
      · rw [if_pos h1, L_of_last_zero pos₀ (snocVec A 0) (v - ρ) (snocVec_last A 0), dropLast_snocVec]
        by_cases h2 : (v - ρ) (Fin.last m) = 0
        · rw [if_pos h2, if_pos ⟨h1, h2⟩]
        · rw [if_neg h2, if_neg (fun h => h2 h.2), zero_mul]
      · rw [if_neg h1, if_neg (fun h => h1 h.1), zero_mul]
    rw [hv_filt]
    symm
    refine Finset.sum_bij (fun u' _ => snocVec u' 0 + ρ) ?_ ?_ ?_ ?_
    · intro u' hu'
      have hu'e : vecSum u' = e := mem_wordsFinset.mp hu'
      rw [mem_filter, mem_wordsFinset]
      refine ⟨by rw [vecSum_add, hsum_snoc, hu'e, hρn], fun i => by simp, ?_⟩
      simp
    · intro u₁ _ u₂ _ heq
      ext i
      have := congrFun heq i.castSucc
      simp only [Pi.add_apply, snocVec_castSucc] at this
      omega
    · intro v hv
      rw [mem_filter, mem_wordsFinset] at hv
      rcases hv with ⟨hvsum, hρv, hlast0⟩
      let u' : Vec m := dropLast (v - ρ)
      have hv_eq : snocVec u' 0 + ρ = v := by
        apply vec_ext_last
        · ext i; have h1 : ρ i.castSucc ≤ v i.castSucc := hρv i.castSucc; simp [u', dropLast]; omega
        · have h1 : ρ (Fin.last m) ≤ v (Fin.last m) := hρv (Fin.last m); simp at hlast0 ⊢; omega
      have hu'sum : vecSum u' = e := by
        have : vecSum (snocVec u' 0 + ρ) = e + n := by rw [hv_eq, hvsum]
        rw [vecSum_add, hsum_snoc, hρn] at this; omega
      exact ⟨u', mem_wordsFinset.mpr hu'sum, hv_eq⟩
    · intro u' _
      have hdrop : dropLast (snocVec u' 0 + ρ - ρ) = u' := by
        ext i; simp [dropLast]
      rw [hdrop, mul_sum]
      refine sum_congr rfl fun v' _ => by ring
  rw [h4]
  -- Step 5: swap A to innermost sum and apply zeta_eq!
  calc
    (∑ A ∈ wordsFinset m e, ∑ ρ ∈ wordsFinset (m + 1) n,
        ∑ u' ∈ wordsFinset m e, ∑ v' ∈ wordsFinset m e,
          (L m (dropLast pos₀) A u' * R m (dropLast pos₀) A v') *
            T (m + 1) (b + consVec 0 v') (snocVec u' 0 + ρ))
        = ∑ ρ ∈ wordsFinset (m + 1) n, ∑ A ∈ wordsFinset m e,
            ∑ u' ∈ wordsFinset m e, ∑ v' ∈ wordsFinset m e,
              (L m (dropLast pos₀) A u' * R m (dropLast pos₀) A v') *
                T (m + 1) (b + consVec 0 v') (snocVec u' 0 + ρ) := sum_comm
    _ = ∑ ρ ∈ wordsFinset (m + 1) n, ∑ u' ∈ wordsFinset m e,
          ∑ A ∈ wordsFinset m e, ∑ v' ∈ wordsFinset m e,
            (L m (dropLast pos₀) A u' * R m (dropLast pos₀) A v') *
              T (m + 1) (b + consVec 0 v') (snocVec u' 0 + ρ) := by
          refine sum_congr rfl fun ρ _ => sum_comm
    _ = ∑ ρ ∈ wordsFinset (m + 1) n, ∑ u' ∈ wordsFinset m e, ∑ v' ∈ wordsFinset m e,
          (∑ A ∈ wordsFinset m e, L m (dropLast pos₀) A u' * R m (dropLast pos₀) A v') *
            T (m + 1) (b + consVec 0 v') (snocVec u' 0 + ρ) := by
          refine sum_congr rfl fun ρ _ => sum_congr rfl fun u' _ => ?_
          rw [sum_comm]
          refine sum_congr rfl fun v' _ => by rw [← sum_mul]
    _ = ∑ ρ ∈ wordsFinset (m + 1) n, ∑ u' ∈ wordsFinset m e, ∑ v' ∈ wordsFinset m e,
          K m u' v' * T (m + 1) (b + consVec 0 v') (snocVec u' 0 + ρ) := by
          refine sum_congr rfl fun ρ _ => sum_congr rfl fun u' hu' => sum_congr rfl fun v' hv' => ?_
          rw [zeta_eq hinj_drop u' v' (mem_wordsFinset.mp hu') (mem_wordsFinset.mp hv')]

/-- Shift a `K`-matrix (`m × m` upper triangular) to a strictly upper-triangular `(m+1) × (m+1)` matrix. -/
def shiftKMat {m : ℕ} (km : Fin m → Fin m → ℕ) : Fin (m + 1) → Fin (m + 1) → ℕ :=
  fun i j => if h : i < j then km ⟨i.val, by omega⟩ ⟨j.val - 1, by omega⟩ else 0

/-- Inverse shift: recover `m × m` matrix from a strictly upper-triangular `(m+1) × (m+1)` matrix. -/
def unshiftKMat {m : ℕ} (B : Fin (m + 1) → Fin (m + 1) → ℕ) : Fin m → Fin m → ℕ :=
  fun i j => B i.castSucc j.succ

lemma shiftKMat_unshiftKMat {m : ℕ} {B : Fin (m + 1) → Fin (m + 1) → ℕ}
    (hB : ∀ i j, j ≤ i → B i j = 0) :
    shiftKMat (unshiftKMat B) = B := by
  funext i j
  unfold shiftKMat unshiftKMat
  by_cases h : i < j
  · rw [dif_pos h]
    have hi : (⟨i.val, by omega⟩ : Fin m).castSucc = i := Fin.ext rfl
    have hj : (⟨j.val - 1, by omega⟩ : Fin m).succ = j := Fin.ext (by simp; omega)
    rw [hi, hj]
  · rw [dif_neg h, hB i j (not_lt.mp h)]

lemma unshiftKMat_shiftKMat {m : ℕ} {km : Fin m → Fin m → ℕ}
    (hkm : ∀ i j, j < i → km i j = 0) :
    unshiftKMat (shiftKMat km) = km := by
  funext i j
  unfold unshiftKMat shiftKMat
  by_cases h : i.castSucc < j.succ
  · rw [dif_pos h]
    have hi : (⟨i.castSucc.val, by omega⟩ : Fin m) = i := Fin.ext rfl
    have hj : (⟨j.succ.val - 1, by omega⟩ : Fin m) = j := Fin.ext (by simp)
    rw [hi, hj]
  · rw [dif_neg h]
    have hlt : j < i := by simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h ⊢; omega
    exact (hkm i j hlt).symm

/-- Archive factorization identity: expresses the path `(q, t)`-enumerator as a manifestly
    symmetric sum over `validArchives r m k`. -/
theorem paths_eq_archive_sum {r m k : ℕ} (hr : 2 ≤ r) (hm : 1 ≤ m)
    (hcop : Nat.Coprime r (m + 1)) (hk : k = 1 ∨ k = 2) :
    (∑ x ∈ triPaths r (m + 1) k, qtMonomial (triArea r (m + 1) k x) (good x)) =
      ∑ S ∈ validArchives r m k,
        ∏ i : Fin (m + 1), ∏ j : Fin (m + 1),
          if i < j then (if j.val = i.val + 1 then Wdiag (S i j) else Woff (S i j)) else 1 := by
  have hs : 2 ≤ m + 1 := by omega
  let b : Vec (m + 1) := bVec r (m + 1) k
  let n : ℕ := r - 1
  have hbn : vecSum b = n := vecSum_bVec hr hs hk
  -- Step 1: rewrite LHS via validAreaVecs, group by area e ∈ range (Emax + 1), apply area_coeff_eq_KT!
  have hLHS_KT :
      (∑ x ∈ triPaths r (m + 1) k, qtMonomial (triArea r (m + 1) k x) (good x)) =
      ∑ e ∈ range (Emax r m k + 1),
        ∑ ρ ∈ wordsFinset (m + 1) n,
          ∑ u' ∈ wordsFinset m e, ∑ v' ∈ wordsFinset m e,
            MvPolynomial.X 0 ^ e *
              embedT (K m u' v' * T (m + 1) (b + consVec 0 v') (snocVec u' 0 + ρ)) := by
    have hbij_paths :
        (∑ x ∈ triPaths r (m + 1) k, qtMonomial (triArea r (m + 1) k x) (good x)) =
        ∑ A ∈ validAreaVecs r m k,
          qtMonomial (vecSum A)
            (dStar (posMod r (m + 1) k) (snocVec A 0) (b + consVec 0 A)) := by
      refine Finset.sum_bij (fun x _ => pathToAreaVec k x)
        (fun x hx => pathToAreaVec_mem hr hm hk hx)
        (fun x₁ hx₁ x₂ hx₂ heq => by
          have := congrArg (areaVecToPath hr hm hk) heq
          rwa [areaVecToPath_right_inv hr hm hk hx₁, areaVecToPath_right_inv hr hm hk hx₂] at this)
        (fun A hA => ⟨areaVecToPath hr hm hk A, (areaVecToPath_mem_and_left_inv hr hm hk hA).1,
          (areaVecToPath_mem_and_left_inv hr hm hk hA).2⟩)
        (fun x hx => by rw [triArea_eq_vecSum_pathToAreaVec, dStar_eq_good hr hm hk hx])
    rw [hbij_paths]
    rw [← Finset.sum_fiberwise_of_maps_to (g := vecSum) (t := range (Emax r m k + 1))]
    · refine sum_congr rfl fun e _ => ?_
      have hfact :
          (∑ A ∈ (validAreaVecs r m k).filter (fun A => vecSum A = e),
            qtMonomial (vecSum A)
              (dStar (posMod r (m + 1) k) (snocVec A 0) (b + consVec 0 A))) =
          MvPolynomial.X 0 ^ e *
            embedT (∑ A ∈ (validAreaVecs r m k).filter (fun A => vecSum A = e),
              Tvar ^ dStar (posMod r (m + 1) k) (snocVec A 0) (b + consVec 0 A)) := by
        rw [map_sum, mul_sum]
        refine sum_congr rfl fun A hA => ?_
        rw [(mem_filter.mp hA).2, embedT_Tvar_pow]; rfl
      rw [hfact, area_coeff_eq_KT hr hm hcop hk e, map_sum, mul_sum]
      refine sum_congr rfl fun ρ _ => ?_
      rw [map_sum, mul_sum]
      refine sum_congr rfl fun u' _ => ?_
      rw [map_sum, mul_sum]
    · intro A hA
      rw [mem_range]
      exact Nat.lt_succ_of_le (Finset.sum_le_sum fun i _ => (mem_validAreaVecs.mp hA).1 i)
  rw [hLHS_KT]
  -- Step 2: expand K and T on LHS into a sum over valid pairs of strictly upper-triangular matrices (B, A)!
  let Mat := Fin (m + 1) → Fin (m + 1) → ℕ
  let PairSet : Finset (Mat × Mat) :=
    (boundedMats (m + 1) (Emax r m k) ×ˢ boundedMats (m + 1) (Emax r m k)).filter
      fun p => (∀ i j, j ≤ i → p.1 i j = 0) ∧ (∀ i j, j ≤ i → p.2 i j = 0) ∧
        isValidArchive r m k (fun i j => p.1 i j + p.2 i j)
  let pairWeight : Mat × Mat → Bivariate := fun p =>
    ∏ i : Fin (m + 1), ∏ j : Fin (m + 1),
      if i < j then
        MvPolynomial.X 0 ^ p.1 i j *
          embedT ((if j.val = i.val + 1 then 1 else wK (p.1 i j)) * wT (p.2 i j))
      else 1
  -- Show LHS = ∑ p ∈ PairSet, pairWeight p
  have hLHS_pairs :
      (∑ e ∈ range (Emax r m k + 1),
        ∑ ρ ∈ wordsFinset (m + 1) n,
          ∑ u' ∈ wordsFinset m e, ∑ v' ∈ wordsFinset m e,
            MvPolynomial.X 0 ^ e *
              embedT (K m u' v' * T (m + 1) (b + consVec 0 v') (snocVec u' 0 + ρ))) =
      ∑ p ∈ PairSet, pairWeight p := by
    -- Expand K and T inside the nested sum
    have hexpand :
        (∑ e ∈ range (Emax r m k + 1),
          ∑ ρ ∈ wordsFinset (m + 1) n,
            ∑ u' ∈ wordsFinset m e, ∑ v' ∈ wordsFinset m e,
              MvPolynomial.X 0 ^ e *
                embedT (K m u' v' * T (m + 1) (b + consVec 0 v') (snocVec u' 0 + ρ))) =
        ∑ q ∈ (range (Emax r m k + 1)).sigma (fun e =>
            (wordsFinset (m + 1) n).sigma fun ρ =>
              (wordsFinset m e).sigma fun u' =>
                (wordsFinset m e).sigma fun v' =>
                  ((boundedMats m e).filter (isKMat u' v')).sigma fun _km =>
                    (boundedMats (m + 1) (e + n)).filter (isTMat (b + consVec 0 v') (snocVec u' 0 + ρ))),
          pairWeight (shiftKMat q.2.2.2.2.1, q.2.2.2.2.2) := by
      simp_rw [Finset.sum_sigma]
      refine sum_congr rfl fun e _ => sum_congr rfl fun ρ _ =>
        sum_congr rfl fun u' hu' => sum_congr rfl fun v' hv' => ?_
      have hu'e : vecSum u' = e := mem_wordsFinset.mp hu'
      have hv'e : vecSum v' = e := mem_wordsFinset.mp hv'
      have hbv : vecSum (b + consVec 0 v') = e + n := by
        rw [vecSum_add, hbn, vecSum_succ_first, dropFirst_consVec, consVec_zero, zero_add, hv'e]; omega
      unfold K T
      rw [hu'e, hbv, sum_mul, map_sum, mul_sum]
      refine sum_congr rfl fun km hkm => ?_
      rw [mul_sum, map_sum, mul_sum]
      refine sum_congr rfl fun tm htm => ?_
      -- Show X 0 ^ e * embedT (prod wK * prod wT) = pairWeight (shiftKMat km, tm)
      have hkm_prop := (mem_filter.mp hkm).2
      have hB_sum : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), if i < j then shiftKMat km i j else 0) = e := by
        calc
          (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), if i < j then shiftKMat km i j else 0)
              = ∑ i : Fin m, ∑ j : Fin m, km i j := by
                rw [Fin.sum_univ_castSucc]
                have hlast0 : (∑ j : Fin (m + 1), if Fin.last m < j then shiftKMat km (Fin.last m) j else 0) = 0 := by
                  apply Finset.sum_eq_zero; intro j _; rw [if_neg (not_lt.mpr (Fin.le_last j))]
                rw [hlast0, add_zero]
                refine sum_congr rfl fun i _ => ?_
                rw [Fin.sum_univ_succ]
                rw [if_neg (not_lt.mpr (Fin.zero_le _)), zero_add]
                refine sum_congr rfl fun j _ => ?_
                by_cases hij : i.castSucc < j.succ
                · rw [if_pos hij]; unfold shiftKMat; rw [dif_pos hij]
                  have hi : (⟨i.castSucc.val, by omega⟩ : Fin m) = i := Fin.ext rfl
                  have hj : (⟨j.succ.val - 1, by omega⟩ : Fin m) = j := Fin.ext (by simp)
                  rw [hi, hj]
                · rw [if_neg hij]
                  have hlt : j < i := by simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hij ⊢; omega
                  exact (hkm_prop.1 i j hlt).symm
          _ = ∑ i : Fin m, u' i := sum_congr rfl fun i _ => hkm_prop.2.1 i
          _ = e := hu'e
      have hX0_prod : (MvPolynomial.X 0 : Bivariate) ^ e =
          ∏ i : Fin (m + 1), ∏ j : Fin (m + 1),
            if i < j then MvPolynomial.X 0 ^ shiftKMat km i j else 1 := by
        rw [← hB_sum, ← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_congr rfl fun j _ => by split_ifs <;> simp
      have hK_prod :
          (∏ i : Fin m, ∏ j : Fin m, if i < j then wK (km i j) else 1) =
          ∏ i : Fin (m + 1), ∏ j : Fin (m + 1),
            if i < j then (if j.val = i.val + 1 then 1 else wK (shiftKMat km i j)) else 1 := by
        symm
        rw [Fin.prod_univ_castSucc]
        have hlast1 : (∏ j : Fin (m + 1), if Fin.last m < j then
            (if j.val = (Fin.last m).val + 1 then (1 : Poly) else wK (shiftKMat km (Fin.last m) j)) else 1) = 1 := by
          apply Finset.prod_eq_one; intro j _; rw [if_neg (not_lt.mpr (Fin.le_last j))]
        rw [hlast1, mul_one]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Fin.prod_univ_succ]
        rw [if_neg (not_lt.mpr (Fin.zero_le _)), one_mul]
        refine Finset.prod_congr rfl fun j _ => ?_
        by_cases hij : i < j
        · have hij' : i.castSucc < j.succ := by simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hij ⊢; omega
          have hne : j.succ.val ≠ i.castSucc.val + 1 := by simp only [Fin.val_castSucc, Fin.val_succ]; simp only [Fin.lt_def] at hij; omega
          rw [if_pos hij, if_pos hij', if_neg hne]
          unfold shiftKMat; rw [dif_pos hij']
          have hi : (⟨i.castSucc.val, by omega⟩ : Fin m) = i := Fin.ext rfl
          have hj : (⟨j.succ.val - 1, by omega⟩ : Fin m) = j := Fin.ext (by simp)
          rw [hi, hj]
        · rw [if_neg hij]
          by_cases hij' : i.castSucc < j.succ
          · have heq : j.succ.val = i.castSucc.val + 1 := by
              simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hij hij' ⊢; omega
            rw [if_pos hij', if_pos heq]
          · rw [if_neg hij']
      dsimp only [pairWeight]
      rw [hK_prod, hX0_prod, map_mul, map_prod, map_prod]
      simp_rw [map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
      by_cases hij : i < j
      · simp only [if_pos hij, map_mul]
      · simp only [if_neg hij, map_one, mul_one]
    rw [hexpand]
    -- Bijection between the sigma set and PairSet!
    refine Finset.sum_bij (fun q _ => (shiftKMat q.2.2.2.2.1, q.2.2.2.2.2)) ?_ ?_ ?_ ?_
    · -- Maps into PairSet
      intro ⟨e, ρ, u', v', km, tm⟩ hq
      simp only [mem_sigma, mem_range, mem_wordsFinset, mem_filter, mem_boundedMats] at hq
      rcases hq with ⟨he_lt, hρn, hu'e, hv'e, ⟨_, hkm⟩, ⟨_, htm⟩⟩
      let B : Mat := shiftKMat km
      have hB0 : ∀ i j, j ≤ i → B i j = 0 := fun i j h => by unfold B shiftKMat; rw [dif_neg (not_lt.mpr h)]
      have hBrow : ∀ i : Fin (m + 1), ∑ j : Fin (m + 1), B i j = snocVec u' 0 i := by
        intro i
        refine Fin.lastCases ?_ ?_ i
        · rw [snocVec_last]; apply Finset.sum_eq_zero; intro j _; exact hB0 _ _ (Fin.le_last j)
        · intro i'
          rw [snocVec_castSucc, ← hkm.2.1 i', Fin.sum_univ_succ]
          rw [hB0 i'.castSucc 0 (Fin.zero_le _), zero_add]
          refine sum_congr rfl fun j _ => ?_
          have := congrFun (congrFun (unshiftKMat_shiftKMat hkm.1) i') j
          exact this
      have hBcol : ∀ j : Fin (m + 1), ∑ i : Fin (m + 1), B i j = consVec 0 v' j := by
        intro j
        refine Fin.cases ?_ ?_ j
        · rw [consVec_zero]; apply Finset.sum_eq_zero; intro i _; exact hB0 i 0 (Fin.zero_le i)
        · intro j'
          rw [consVec_succ, ← hkm.2.2 j', Fin.sum_univ_castSucc]
          rw [hB0 (Fin.last m) j'.succ (Fin.le_last _), add_zero]
          refine sum_congr rfl fun i _ => ?_
          have := congrFun (congrFun (unshiftKMat_shiftKMat hkm.1) i) j'
          exact this
      have hvalid : isValidArchive r m k (fun i j => B i j + tm i j) := by
        refine ⟨fun i j h => by dsimp only; rw [hB0 i j h, htm.1 i j h, add_zero], fun i => ?_⟩
        have ht := htm.2 i
        dsimp only [b] at ht
        simp only [Pi.add_apply] at ht
        dsimp only
        rw [sum_add_distrib, sum_add_distrib, hBrow i, hBcol i]
        omega
      have hSbound := isValidArchive_sum_le hvalid
      have hle_entry : ∀ i j : Fin (m + 1), B i j + tm i j ≤ Emax r m k := fun i j => by
        have h1 : B i j + tm i j ≤ ∑ j' : Fin (m + 1), (B i j' + tm i j') :=
          Finset.single_le_sum (f := fun j' : Fin (m + 1) => B i j' + tm i j')
            (fun _ _ => Nat.zero_le _) (mem_univ j)
        have h2 : (∑ j' : Fin (m + 1), (B i j' + tm i j')) ≤
            ∑ i' : Fin (m + 1), ∑ j' : Fin (m + 1), (B i' j' + tm i' j') :=
          Finset.single_le_sum (f := fun i' : Fin (m + 1) => ∑ j' : Fin (m + 1), (B i' j' + tm i' j'))
            (fun _ _ => Nat.zero_le _) (mem_univ i)
        exact le_trans (le_trans h1 h2) hSbound
      simp only [PairSet, mem_filter, mem_product, mem_boundedMats]
      refine ⟨⟨fun i j => le_trans (Nat.le_add_right _ _) (hle_entry i j),
        fun i j => le_trans (Nat.le_add_left _ _) (hle_entry i j)⟩, hB0, htm.1, hvalid⟩
    · -- Injective: (shiftKMat km, tm) uniquely determines (e, ρ, u', v', km, tm)!
      intro ⟨e₁, ρ₁, u₁, v₁, km₁, tm₁⟩ h1 ⟨e₂, ρ₂, u₂, v₂, km₂, tm₂⟩ h2 heq
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨hB_eq, rfl⟩
      simp only [mem_sigma, mem_range, mem_wordsFinset, mem_filter] at h1 h2
      rcases h1 with ⟨_, _, hu1, hv1, ⟨_, hkm1⟩, ⟨_, htm1⟩⟩
      rcases h2 with ⟨_, _, hu2, hv2, ⟨_, hkm2⟩, ⟨_, htm2⟩⟩
      have hkm_eq : km₁ = km₂ := by
        have := congrArg unshiftKMat hB_eq
        rwa [unshiftKMat_shiftKMat hkm1.1, unshiftKMat_shiftKMat hkm2.1] at this
      subst hkm_eq
      have hu_eq : u₁ = u₂ := by ext i; rw [← hkm1.2.1 i, hkm2.2.1 i]
      subst hu_eq
      have hv_eq : v₁ = v₂ := by ext j; rw [← hkm1.2.2 j, hkm2.2.2 j]
      subst hv_eq
      have he_eq : e₁ = e₂ := hu1.symm.trans hu2
      subst he_eq
      have hρ_eq : ρ₁ = ρ₂ := by
        ext i
        have t1 := htm1.2 i
        have t2 := htm2.2 i
        simp only [Pi.add_apply] at t1 t2
        omega
      subst hρ_eq
      rfl
    · -- Surjective onto PairSet!
      intro ⟨B, tm⟩ hp
      simp only [PairSet, mem_filter, mem_product, mem_boundedMats] at hp
      rcases hp with ⟨⟨_, _⟩, hB0, htm0, hvalid⟩
      let km : Fin m → Fin m → ℕ := unshiftKMat B
      let u' : Vec m := fun i => ∑ j : Fin m, km i j
      let v' : Vec m := fun j => ∑ i : Fin m, km i j
      let e : ℕ := vecSum u'
      let ρ : Vec (m + 1) := fun i =>
        b i + (∑ p : Fin (m + 1), (B p i + tm p i)) - ∑ j : Fin (m + 1), (B i j + tm i j)
      have hkm_lt : ∀ i j : Fin m, j < i → km i j = 0 := fun i j h =>
        hB0 i.castSucc j.succ (by simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ]; simp only [Fin.lt_def] at h; omega)
      have hkm_isK : isKMat u' v' km := ⟨hkm_lt, fun _ => rfl, fun _ => rfl⟩
      have hv'_sum : vecSum v' = e := (isKMat_sum_eq hkm_isK).symm
      have hBrow : ∀ i : Fin (m + 1), ∑ j : Fin (m + 1), B i j = snocVec u' 0 i := by
        intro i
        refine Fin.lastCases ?_ ?_ i
        · rw [snocVec_last]; apply Finset.sum_eq_zero; intro j _; exact hB0 _ _ (Fin.le_last j)
        · intro i'
          rw [snocVec_castSucc, Fin.sum_univ_succ, hB0 i'.castSucc 0 (Fin.zero_le _), zero_add]
          rfl
      have hBcol : ∀ j : Fin (m + 1), ∑ i : Fin (m + 1), B i j = consVec 0 v' j := by
        intro j
        refine Fin.cases ?_ ?_ j
        · rw [consVec_zero]; apply Finset.sum_eq_zero; intro i _; exact hB0 i 0 (Fin.zero_le i)
        · intro j'
          rw [consVec_succ, Fin.sum_univ_castSucc, hB0 (Fin.last m) j'.succ (Fin.le_last _), add_zero]
          rfl
      have hsum_snoc : vecSum (snocVec u' 0) = e := by
        rw [vecSum_succ, dropLast_snocVec, snocVec_last, add_zero]
      have hsum_cons : vecSum (consVec 0 v') = e := by
        rw [vecSum_succ_first, dropFirst_consVec, consVec_zero, zero_add, hv'_sum]
      have he_le : e ≤ Emax r m k := by
        have hsumB : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), B i j) = e := by
          simp_rw [hBrow]
          exact hsum_snoc
        have hleS : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), B i j) ≤
            ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (B i j + tm i j) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Nat.le_add_right _ _
        exact le_trans (hsumB ▸ hleS) (isValidArchive_sum_le hvalid)
      have htm_isT : isTMat (b + consVec 0 v') (snocVec u' 0 + ρ) tm := by
        refine ⟨htm0, fun i => ?_⟩
        simp only [Pi.add_apply, ρ]
        dsimp only [b]
        have hle := hvalid.2 i
        rw [sum_add_distrib, sum_add_distrib, hBrow i, hBcol i] at hle ⊢
        omega
      have hρ_sum : vecSum ρ = n := by
        have hsumT := isTMat_sum_eq htm_isT
        rw [vecSum_add, vecSum_add, hbn, hsum_snoc, hsum_cons] at hsumT
        omega
      refine ⟨⟨e, ρ, u', v', km, tm⟩, ?_, ?_⟩
      · simp only [mem_sigma, mem_range, mem_wordsFinset, mem_filter, mem_boundedMats]
        refine ⟨Nat.lt_succ_of_le he_le, hρ_sum, rfl, hv'_sum,
          ⟨fun i j => isKMat_bound hkm_isK i j, hkm_isK⟩,
          ⟨fun i j => ?_, htm_isT⟩⟩
        have hb := isTMat_bound htm_isT i j
        rw [vecSum_add, hbn, hsum_cons] at hb
        omega
      · exact Prod.ext (shiftKMat_unshiftKMat hB0) rfl
    · intro _ _; rfl
  rw [hLHS_pairs]
  -- Step 3: group PairSet by S = B + tm ∈ validArchives r m k and factor over pairs (i < j)!
  have hgroup :
      (∑ p ∈ PairSet, pairWeight p) =
      ∑ S ∈ validArchives r m k,
        ∑ tm ∈ (Fintype.piFinset fun i : Fin (m + 1) => Fintype.piFinset fun j : Fin (m + 1) =>
            range (S i j + 1)),
          pairWeight (fun i j => S i j - tm i j, tm) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : Mat × Mat => fun i j => p.1 i j + p.2 i j)
      (t := validArchives r m k)]
    · refine sum_congr rfl fun S hS => ?_
      have hSvalid := (mem_filter.mp hS).2
      have hSbound := mem_boundedMats.mp (mem_filter.mp hS).1
      refine Finset.sum_bij (fun p _ => p.2) ?_ ?_ ?_ ?_
      · intro ⟨B, tm⟩ hp
        rw [mem_filter] at hp
        rcases hp with ⟨_, hsum⟩
        simp only [Fintype.mem_piFinset, mem_range]
        intro i j
        have := congrFun (congrFun hsum i) j
        simp only at this
        omega
      · intro ⟨B₁, tm₁⟩ h1 ⟨B₂, tm₂⟩ h2 htm_eq
        simp only at htm_eq
        subst htm_eq
        have hs1 := (mem_filter.mp h1).2
        have hs2 := (mem_filter.mp h2).2
        refine Prod.ext ?_ rfl
        funext i j
        have e1 := congrFun (congrFun hs1 i) j
        have e2 := congrFun (congrFun hs2 i) j
        simp only at e1 e2
        change B₁ i j = B₂ i j
        exact Nat.add_right_cancel (e1.trans e2.symm)
      · intro tm htm
        simp only [Fintype.mem_piFinset, mem_range] at htm
        have htm_le : ∀ i j, tm i j ≤ S i j := fun i j => Nat.lt_succ_iff.mp (htm i j)
        refine ⟨(fun i j => S i j - tm i j, tm), ?_, rfl⟩
        rw [mem_filter]
        have hadd : (fun i j => (S i j - tm i j) + tm i j) = S := by
          funext i j; exact Nat.sub_add_cancel (htm_le i j)
        refine ⟨?_, hadd⟩
        simp only [PairSet, mem_filter, mem_product, mem_boundedMats]
        refine ⟨⟨fun i j => le_trans (Nat.sub_le _ _) (hSbound i j),
          fun i j => le_trans (htm_le i j) (hSbound i j)⟩,
          fun i j h => by rw [hSvalid.1 i j h]; simp,
          fun i j h => by have := htm_le i j; rw [hSvalid.1 i j h] at this; omega,
          by rwa [hadd]⟩
      · intro ⟨B, tm⟩ hp
        have hsum := (mem_filter.mp hp).2
        have hB_eq : B = fun i j => S i j - tm i j := by
          funext i j
          have := congrFun (congrFun hsum i) j
          simp only at this
          omega
        rw [hB_eq]
    · intro p hp
      simp only [PairSet, mem_filter] at hp
      exact isValidArchive_mem hp.2.2.2
  rw [hgroup]
  -- Step 4: factor the sum over tm into a product over (i, j) using Finset.prod_univ_sum!
  refine sum_congr rfl fun S hS => ?_
  have hfactor : ∀ (f : Fin (m + 1) → Fin (m + 1) → ℕ → Bivariate),
      (∑ tm ∈ (Fintype.piFinset fun i : Fin (m + 1) => Fintype.piFinset fun j : Fin (m + 1) =>
          range (S i j + 1)),
        ∏ i : Fin (m + 1), ∏ j : Fin (m + 1), f i j (tm i j)) =
      ∏ i : Fin (m + 1), ∏ j : Fin (m + 1), ∑ a ∈ range (S i j + 1), f i j a := by
    intro f
    calc
      (∑ tm ∈ Fintype.piFinset (fun i : Fin (m + 1) => Fintype.piFinset fun j : Fin (m + 1) => range (S i j + 1)),
          ∏ i : Fin (m + 1), ∏ j : Fin (m + 1), f i j (tm i j))
          = ∏ i : Fin (m + 1),
              ∑ row ∈ Fintype.piFinset (fun j : Fin (m + 1) => range (S i j + 1)),
                ∏ j : Fin (m + 1), f i j (row j) :=
            (Finset.prod_univ_sum (t := fun i => Fintype.piFinset fun j => range (S i j + 1))
              (f := fun i row => ∏ j : Fin (m + 1), f i j (row j))).symm
      _ = ∏ i : Fin (m + 1), ∏ j : Fin (m + 1), ∑ a ∈ range (S i j + 1), f i j a := by
            refine Finset.prod_congr rfl fun i _ => ?_
            exact (Finset.prod_univ_sum (t := fun j => range (S i j + 1))
              (f := fun j a => f i j a)).symm
  -- Apply hfactor directly to pairWeight!
  let f : Fin (m + 1) → Fin (m + 1) → ℕ → Bivariate := fun i j a =>
    if i < j then
      MvPolynomial.X 0 ^ (S i j - a) *
        embedT ((if j.val = i.val + 1 then 1 else wK (S i j - a)) * wT a)
    else 1
  change (∑ tm ∈ (Fintype.piFinset fun i : Fin (m + 1) => Fintype.piFinset fun j : Fin (m + 1) =>
      range (S i j + 1)), ∏ i : Fin (m + 1), ∏ j : Fin (m + 1), f i j (tm i j)) = _
  rw [hfactor f]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  by_cases hij : i < j
  · simp only [f, if_pos hij]
    by_cases hadj : j.val = i.val + 1
    · simp only [if_pos hadj, one_mul]; rfl
    · simp only [if_neg hadj]; rfl
  · simp only [f, if_neg hij]
    have hS0 : S i j = 0 := (mem_filter.mp hS).2.1 i j (not_lt.mp hij)
    rw [hS0]
    simp

/-- Main unified symmetry theorem closing `HawkesScaffold.triangle_qt_symmetry`! -/
theorem triangle_qt_symmetry_proved (r s k : ℕ) (hr : 2 ≤ r) (hs : 2 ≤ s)
    (hcop : Nat.Coprime r s) (hk : k = 1 ∨ k = 2) :
    (∑ x ∈ triPaths r s k, qtMonomial (triArea r s k x) (good x)) =
      ∑ x ∈ triPaths r s k, qtMonomial (good x) (triArea r s k x) := by
  obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  have harch := paths_eq_archive_sum hr hm hcop hk
  have hsymm :
      swapQT (∑ x ∈ triPaths r (m + 1) k, qtMonomial (triArea r (m + 1) k x) (good x)) =
      ∑ x ∈ triPaths r (m + 1) k, qtMonomial (triArea r (m + 1) k x) (good x) := by
    rw [harch, map_sum]
    refine sum_congr rfl fun S _ => ?_
    rw [map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    split_ifs
    · exact swapQT_Wdiag (S i j)
    · exact swapQT_Woff (S i j)
    · exact map_one swapQT
  rw [map_sum] at hsymm
  calc
    (∑ x ∈ triPaths r (m + 1) k, qtMonomial (triArea r (m + 1) k x) (good x))
        = ∑ x ∈ triPaths r (m + 1) k, swapQT (qtMonomial (triArea r (m + 1) k x) (good x)) :=
          hsymm.symm
    _ = ∑ x ∈ triPaths r (m + 1) k, qtMonomial (good x) (triArea r (m + 1) k x) :=
          sum_congr rfl fun x _ => swapQT_qtMonomial _ _

end OMA.SymLine

namespace HawkesScaffold

open OMA.S_arxiv_2208_00577 Finset

theorem triangle_qt_symmetry (r s k : ℕ) (hr : 2 ≤ r) (hs : 2 ≤ s)
    (hcop : Nat.Coprime r s) (hk : k = 1 ∨ k = 2) :
    (∑ x ∈ triPaths r s k, qtMonomial (triArea r s k x) (good x)) =
      ∑ x ∈ triPaths r s k, qtMonomial (good x) (triArea r s k x) :=
  OMA.SymLine.triangle_qt_symmetry_proved r s k hr hs hcop hk

/-! ## Section 6: Assembly of H1, H2, and the full conjecture -/

private lemma case_r_eq_one_H1 (s : ℕ) (hs : 2 ≤ s) :
    (∑ x ∈ paths 1 s, qtMonomial (area x) (dinv x)) =
      ∑ x ∈ paths 1 s, qtMonomial (dinv x) (area x) := by
  have htri : triangleCells 1 s = 0 := by
    unfold triangleCells
    apply Finset.sum_eq_zero
    intro i _
    split_ifs with hi
    · exact Nat.div_eq_of_lt (by omega)
    · rfl
  apply sum_congr rfl
  intro x _
  have ha : area x = 0 := by unfold area; rw [htri]; omega
  have hd : dinv x = 0 := by unfold dinv; rw [htri]; omega
  rw [ha, hd]

private lemma case_r_eq_one_H2 (s : ℕ) (hs : 2 ≤ s) :
    MvPolynomial.X 1 * (∑ x ∈ paths 1 s \ maximalPaths 1 s, qtMonomial (area x) (dinv x)) =
      MvPolynomial.X 0 * (∑ x ∈ paths 1 s \ maximalPaths 1 s, qtMonomial (dinv x) (area x)) := by
  classical
  have hemp : paths 1 s \ maximalPaths 1 s = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    rw [mem_sdiff] at hx
    rcases hx with ⟨hpath, hnotmax⟩
    have hdyck : IsDyck x := by unfold paths at hpath; exact (mem_filter.mp hpath).2
    apply hnotmax
    unfold maximalPaths
    rw [mem_filter]
    refine ⟨hpath, ⟨0, by omega⟩, by simp; omega, ?_⟩
    have h0 := hdyck.2 ⟨0, by omega⟩ (by simp; omega)
    dsimp only at h0 ⊢
    simp only [zero_add, one_mul] at h0 ⊢
    have hz : heightThrough x ⟨0, by omega⟩ = 0 := by
      by_contra hne
      have : s * 1 ≤ s * heightThrough x ⟨0, by omega⟩ := Nat.mul_le_mul_left s (by omega)
      omega
    rw [hz, mul_zero]
  rw [hemp]
  simp

private lemma full_triangle_symmetry (r s : ℕ) (hr : 1 ≤ r) (hs : 2 ≤ s) (co : Nat.Coprime r s) :
    (∑ x ∈ paths r s, qtMonomial (area x) (dinv x)) =
      ∑ x ∈ paths r s, qtMonomial (dinv x) (area x) := by
  classical
  rcases (show r = 1 ∨ 2 ≤ r by omega) with rfl | hr2
  · exact case_r_eq_one_H1 s hs
  · have hset : paths r s = triPaths r s 1 := by
      apply Finset.ext
      intro x
      rw [mem_triPaths]
      unfold paths
      simp only [mem_filter, mem_univ, true_and, IsDyck, InTriangle]
      constructor
      · rintro ⟨hsum, hlt⟩
        exact ⟨hsum, fun i hi => by have := hlt i hi; omega⟩
      · rintro ⟨hsum, hle⟩
        exact ⟨hsum, fun i hi => by have := hle i hi; omega⟩
    have stats (x : Steps r s) (hx : x ∈ paths r s) :
        area x = triArea r s 1 x ∧ dinv x = good x := by
      have path : IsDyck x := by unfold paths at hx; exact (mem_filter.mp hx).2
      have hsh := shift_one hs co x (fun i hi => by have := path.2 i hi; omega)
      have hhk := hook_identity hs path
      unfold dinv area
      omega
    calc
      (∑ x ∈ paths r s, qtMonomial (area x) (dinv x))
          = ∑ x ∈ paths r s, qtMonomial (triArea r s 1 x) (good x) := by
            apply sum_congr rfl
            intro x hx
            rw [(stats x hx).1, (stats x hx).2]
      _ = ∑ x ∈ triPaths r s 1, qtMonomial (triArea r s 1 x) (good x) := by
            rw [hset]
      _ = ∑ x ∈ triPaths r s 1, qtMonomial (good x) (triArea r s 1 x) :=
            triangle_qt_symmetry r s 1 hr2 hs co (Or.inl rfl)
      _ = ∑ x ∈ paths r s, qtMonomial (good x) (triArea r s 1 x) := by
            rw [← hset]
      _ = ∑ x ∈ paths r s, qtMonomial (dinv x) (area x) := by
            apply sum_congr rfl
            intro x hx
            rw [(stats x hx).1, (stats x hx).2]

private lemma smaller_triangle_symmetry (r s : ℕ) (hr : 1 ≤ r) (hs : 2 ≤ s) (co : Nat.Coprime r s) :
    MvPolynomial.X 1 * (∑ x ∈ paths r s \ maximalPaths r s, qtMonomial (area x) (dinv x)) =
      MvPolynomial.X 0 * (∑ x ∈ paths r s \ maximalPaths r s, qtMonomial (dinv x) (area x)) := by
  rcases (show r = 1 ∨ 2 ≤ r by omega) with rfl | hr2
  · exact case_r_eq_one_H2 s hs
  · have mem : paths r s \ maximalPaths r s = triPaths r s 2 := by
      apply Finset.ext
      intro x
      rw [mem_sdiff, mem_triPaths]
      unfold maximalPaths paths
      simp only [mem_filter, mem_univ, true_and, IsDyck, IsMaximal, InTriangle]
      constructor
      · rintro ⟨⟨hsum, hlt⟩, hno⟩
        refine ⟨hsum, fun i hi => ?_⟩
        have h := hlt i hi
        by_contra! hgt
        exact hno ⟨⟨hsum, hlt⟩, i, hi, by omega⟩
      · rintro ⟨hsum, hle⟩
        refine ⟨⟨hsum, fun i hi => by have := hle i hi; omega⟩, ?_⟩
        rintro ⟨_, i, hi, heq⟩
        have := hle i hi
        omega
    have stats (x : Steps r s) (hx : x ∈ triPaths r s 2) :
        area x = triArea r s 2 x + 1 ∧ dinv x = good x := by
      have hin : InTriangle r s 2 x := mem_triPaths.mp hx
      have path : IsDyck x := ⟨hin.1, fun i hi => by have := hin.2 i hi; omega⟩
      have hsh := shift_two hs co x hin.2
      have hhk := hook_identity hs path
      unfold dinv area
      omega
    have symm := triangle_qt_symmetry r s 2 hr2 hs co (Or.inr rfl)
    have lhs : (∑ x ∈ triPaths r s 2, qtMonomial (area x) (dinv x)) =
        MvPolynomial.X 0 * (∑ x ∈ triPaths r s 2, qtMonomial (triArea r s 2 x) (good x)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro x hx
      rw [(stats x hx).1, (stats x hx).2]
      simp only [qtMonomial, pow_succ]
      ring
    have rhs : (∑ x ∈ triPaths r s 2, qtMonomial (dinv x) (area x)) =
        MvPolynomial.X 1 * (∑ x ∈ triPaths r s 2, qtMonomial (good x) (triArea r s 2 x)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro x hx
      rw [(stats x hx).1, (stats x hx).2]
      simp only [qtMonomial, pow_succ]
      ring
    rw [mem, lhs, rhs, symm, mul_left_comm]

end HawkesScaffold

open Finset OMA.S_arxiv_2208_00577 HawkesScaffold in
theorem OMA.solution : type_of% @OMA.S_arxiv_2208_00577.main := by
  classical
  intro r s hr hs hrs
  have h := smaller_triangle_symmetry r s hr hs hrs
  have sub : maximalPaths r s ⊆ paths r s := by
    unfold maximalPaths
    exact filter_subset _ _
  rw [sum_sdiff_eq_sub sub, sum_sdiff_eq_sub sub, ← full_triangle_symmetry r s hr hs hrs] at h
  have ne : (MvPolynomial.X 1 - MvPolynomial.X 0 : Bivariate) ≠ 0 :=
    sub_ne_zero.mpr (MvPolynomial.X_injective.ne (by decide))
  apply mul_left_cancel₀ ne
  rw [sub_mul, mul_sum, mul_sum, mul_sum]
  simp only [telescope, sum_sub_distrib, ← mul_sum]
  linear_combination h
