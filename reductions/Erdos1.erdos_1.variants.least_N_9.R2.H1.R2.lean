import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R2

/-! Folded distances, a middle-layer moment bound, and a six-element gap test. -/

namespace OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H1_R2

open Finset Erdos1

/-- Fix the number of selected entries above 64 to half their count, rounded down.
Allow every choice of the small entries. These sums lie in an interval of length
at most the sum of the folded distances. -/
def H1 : Prop :=
  ∀ B : Finset ℕ, IsSumDistinctSet B 128 → B.card ≤ 9 →
    B.card.choose (B.card / 2) ≤ (∑ x ∈ B, min x (128 - x)) + 1

/-- Packing only the 420 sums from layers 3 through 6. The sum of their squared
doubled deviations is 448 times the square sum minus 28 times the squared total. -/
def H2 : Prop :=
  ∀ A : Finset ℕ, IsSumDistinctSet A 151 → A.card = 9 →
    881995 + (A.sum id) ^ 2 ≤ 16 * ∑ a ∈ A, a ^ 2

/-- For a six-element core, tabulate differences between its 64 subset sums.
The vertices avoid the difference table, and the edges avoid it at both the
sum and the difference. Each surviving triangle must fail a three-term test. -/
def H3 : Prop :=
  ∀ (B : Finset ℕ) (x y z : ℕ), IsSumDistinctSet B 151 → B.card = 6 →
    (∃ b ∈ B, 129 ≤ b) → 0 < x → x < y → y < z → (∀ b ∈ B, z < b) →
    511 ≤ B.sum id + x + y + z →
    87381 ≤ (∑ b ∈ B, b ^ 2) + x ^ 2 + y ^ 2 + z ^ 2 →
    881995 + (B.sum id + x + y + z) ^ 2 ≤
      16 * ((∑ b ∈ B, b ^ 2) + x ^ 2 + y ^ 2 + z ^ 2) →
    let hit := fun u v : ℕ => ∃ S ⊆ B, ∃ T ⊆ B, S.sum id + u = T.sum id + v
    let edge := fun u v : ℕ => ¬ hit u v ∧ ¬ hit (u + v) 0
    ¬ hit x 0 → ¬ hit y 0 → ¬ hit z 0 → edge x y → edge x z → edge y z →
      hit (x + y + z) 0 ∨ hit (x + y) z ∨ hit (x + z) y ∨ hit (y + z) x

theorem restrict_distinct {A B : Finset ℕ} {m n : ℕ}
    (h : IsSumDistinctSet A m) (hs : B ⊆ A) (hb : B ⊆ Icc 1 n) :
    IsSumDistinctSet B n := by
  refine ⟨hb, ?_⟩
  intro S T he
  exact Subtype.ext (congrArg (fun U : A.powerset => U.val)
    (@h.2 ⟨S.val, mem_powerset.mpr ((mem_powerset.mp S.property).trans hs)⟩
      ⟨T.val, mem_powerset.mpr ((mem_powerset.mp T.property).trans hs)⟩ he))

-- Weak majorization for the concave cost t ↦ b*t - t². Remove a largest
-- distance, lowering the slope b to the sum of the two last entries.
private theorem compare_cost (d c e : ℕ → ℕ)
    (hzero : c 0 = 0) (hstep : ∀ i : Fin 9, c (i.val + 1) = c i.val + e i.val)
    (hmono : ∀ i : Fin 9, e (i.val - 1) ≤ e i.val)
    (n : ℕ) (hn : n ≤ 9) (A : Finset ℕ) (hc : A.card = n)
    (hp : ∀ S ⊆ A, c S.card ≤ S.sum d)
    (b : ℕ) (hb : ∀ x ∈ A, d x + e (n - 1) ≤ b) :
    (∑ x ∈ A, d x ^ 2) + b * c n ≤ (∑ i ∈ range n, e i ^ 2) + b * A.sum d := by
  induction n generalizing A b with
  | zero =>
    rw [card_eq_zero.mp hc]
    simp [hzero]
  | succ n ih =>
    obtain ⟨x, hx, hmax⟩ := exists_max_image A d (card_pos.mp (by omega))
    let B := A.erase x
    have sub : B ⊆ A := erase_subset _ _
    have bc : B.card = n := by simp [B, card_erase_of_mem hx, hc]
    have hn' : n < 9 := by omega
    have he : e (n - 1) ≤ e n := hmono ⟨n, hn'⟩
    have recBound := ih (by omega) B bc (fun S h => hp S (h.trans sub))
      (d x + e n) (fun y hy => Nat.add_le_add (hmax y (sub hy)) he)
    have total := hp A (Subset.refl A)
    rw [hc] at total
    have slope : d x + e n ≤ b := hb x hx
    have hs : c (n+1) = c n + e n := hstep ⟨n, hn'⟩
    have sm : B.sum d + d x = A.sum d := sum_erase_add _ _ hx
    have sq : (∑ y ∈ B, d y ^ 2) + d x ^ 2 = ∑ y ∈ A, d y ^ 2 :=
      sum_erase_add _ (fun y => d y ^ 2) hx
    have base : (∑ y ∈ A, d y ^ 2) + (d x + e n) * c (n + 1) ≤
        (∑ i ∈ range (n+1), e i ^ 2) + (d x + e n) * A.sum d := by
      rw [← sq, ← sm, hs, sum_range_succ]
      linarith only [recBound]
    nlinarith only [base, Nat.mul_le_mul_left (b - (d x + e n)) total,
      Nat.sub_add_cancel slope, congrArg (fun t => t * A.sum d) (Nat.sub_add_cancel slope),
      congrArg (fun t => t * c (n + 1)) (Nat.sub_add_cancel slope)]

private theorem large_entry (pack : H1) {A : Finset ℕ}
    (ha : IsSumDistinctSet A 151) (hc : A.card = 9)
    (moment : 881995 + (A.sum id) ^ 2 ≤ 16 * ∑ a ∈ A, a ^ 2) :
    ∃ x ∈ A, 129 ≤ x := by
  by_contra! small
  let d := fun x : ℕ => min x (128 - x)
  let c := fun n : ℕ => n.choose (n / 2) - 1
  let e := fun n : ℕ => c (n+1) - c n
  have hp : ∀ S ⊆ A, c S.card ≤ S.sum d := by
    intro S hs
    have hb : S ⊆ Icc 1 128 := fun x hx => mem_Icc.mpr
      ⟨(mem_Icc.mp (ha.1 (hs hx))).1, Nat.le_of_lt_succ (small x (hs hx))⟩
    exact Nat.sub_le_iff_le_add.mpr (pack S (restrict_distinct ha hs hb)
      ((card_le_card hs).trans hc.le))
  have he : e 8 = 56 := by decide +kernel
  have costs := compare_cost d c e (by decide +kernel) (by decide +kernel)
    (by decide +kernel) 9 le_rfl A hc hp 128 (by
      intro x hx
      change min x (128 - x) + e 8 ≤ 128
      omega)
  have ref : ∑ i ∈ range 9, e i ^ 2 = 4713 := by decide +kernel
  have cnt : c 9 = 125 := by decide +kernel
  rw [ref, cnt] at costs
  have ident : (∑ x ∈ A, x ^ 2) + 128 * A.sum d =
      (∑ x ∈ A, d x ^ 2) + 128 * A.sum id := by
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    simp only [d, id_eq]
    rcases le_total x (128 - x) with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h]
      have hx' := small x hx
      have eq : 128 - x + x = 128 := by omega
      nlinarith [congrArg (fun t : ℕ => t * (128 - x)) eq,
        congrArg (fun t : ℕ => t * x) eq]
  have sq : 2 * 1024 * A.sum id ≤ (A.sum id) ^ 2 + 1024 ^ 2 := by
    suffices h : ∀ n : ℕ, 2 * 1024 * n ≤ n ^ 2 + 1024 ^ 2 from h _
    intro n
    zify
    linarith only [sq_nonneg ((n : ℤ) - 1024)]
  linarith only [sq, costs, ident, moment]

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos1_erdos_1_variants_least_N_9_R2.H1 := by
  intro pack middle triangles A ha _ hc hq ht
  by_contra hn
  have inj : ∀ S ⊆ A, ∀ T ⊆ A, S.sum id = T.sum id → S = T :=
    fun S hs T hT h => Classical.byContradiction fun hne => hn ⟨S, hs, T, hT, hne, h⟩
  have good : IsSumDistinctSet A 151 := by
    refine ⟨ha, ?_⟩
    intro S T he
    exact Subtype.ext (inj _ (mem_powerset.mp S.property) _ (mem_powerset.mp T.property) he)
  have moment := middle A good hc
  obtain ⟨w, hw, hw'⟩ := large_entry pack good hc moment
  let x := A.min' (card_pos.mp (by omega))
  have hx : x ∈ A := min'_mem _ _
  let C := A.erase x
  have cc : C.card = 8 := by simp [C, card_erase_of_mem hx, hc]
  let y := C.min' (card_pos.mp (by omega))
  have hy : y ∈ C := min'_mem _ _
  let D := C.erase y
  have dc : D.card = 7 := by simp [D, card_erase_of_mem hy, cc]
  let z := D.min' (card_pos.mp (by omega))
  have hz : z ∈ D := min'_mem _ _
  let B := D.erase z
  have bc : B.card = 6 := by simp [B, card_erase_of_mem hz, dc]
  have sub : B ⊆ A := (erase_subset z D).trans ((erase_subset y C).trans (erase_subset x A))
  have xy : x < y := lt_of_le_of_ne (min'_le _ _ (mem_erase.mp hy).2) (mem_erase.mp hy).1.symm
  have yz : y < z := lt_of_le_of_ne (min'_le _ _ (mem_erase.mp hz).2) (mem_erase.mp hz).1.symm
  have above : ∀ b ∈ B, z < b := fun b hb =>
    lt_of_le_of_ne (min'_le _ _ (mem_erase.mp hb).2) (mem_erase.mp hb).1.symm
  have big : ∃ b ∈ B, 129 ≤ b := by
    by_cases h : z < w
    · exact ⟨w, mem_erase.mpr ⟨h.ne', mem_erase.mpr ⟨(yz.trans h).ne',
        mem_erase.mpr ⟨(xy.trans (yz.trans h)).ne', hw⟩⟩⟩, hw'⟩
    obtain ⟨b, hb⟩ := card_pos.mp (show 0 < B.card by omega)
    exact ⟨b, hb, hw'.trans ((le_of_not_gt h).trans (above b hb).le)⟩
  have splitSum (f : ℕ → ℕ) : A.sum f = B.sum f + f x + f y + f z := by
    have s₁ : C.sum f + f x = A.sum f := sum_erase_add _ f hx
    have s₂ : D.sum f + f y = C.sum f := sum_erase_add _ f hy
    have s₃ : B.sum f + f z = D.sum f := sum_erase_add _ f hz
    omega
  rw [splitSum id] at ht moment
  rw [splitSum (fun a => a ^ 2)] at hq moment
  have test := triangles B x y z (restrict_distinct good sub (sub.trans ha)) bc big
    (mem_Icc.mp (ha hx)).1 xy yz above ht hq moment
  let hit := fun u v : ℕ => ∃ S ⊆ B, ∃ T ⊆ B, S.sum id + u = T.sum id + v
  have low : {x, y, z} ⊆ A := by
    have hya : y ∈ A := (mem_erase.mp hy).2
    have hza : z ∈ A := (mem_erase.mp (mem_erase.mp hz).2).2
    exact insert_subset hx (insert_subset hya (singleton_subset_iff.mpr hza))
  have dis : Disjoint B ({x, y, z} : Finset ℕ) := by
    refine disjoint_left.mpr fun a hab hal => ?_
    have := above a hab
    simp only [mem_insert, mem_singleton] at hal
    omega
  have miss (U V : Finset ℕ) (hu : U ⊆ {x, y, z}) (hv : V ⊆ {x, y, z}) (hne : U ≠ V) :
      ¬ hit (U.sum id) (V.sum id) := by
    rintro ⟨S, hs, T, hT, he⟩
    have eq : S ∪ U = T ∪ V := inj _ (union_subset (hs.trans sub) (hu.trans low))
      _ (union_subset (hT.trans sub) (hv.trans low)) (by
        rw [sum_union (dis.mono hs hu), sum_union (dis.mono hT hv)]
        exact he)
    apply hne
    ext a
    constructor
    · intro h
      have ht' : a ∈ T ∪ V := eq ▸ mem_union_right S h
      exact (mem_union.mp ht').resolve_left (fun h' => disjoint_left.mp dis (hT h') (hu h))
    · intro h
      have hs' : a ∈ S ∪ U := eq.symm ▸ mem_union_right T h
      exact (mem_union.mp hs').resolve_left (fun h' => disjoint_left.mp dis (hs h') (hv h))
  have single (a : ℕ) (h : a ∈ ({x, y, z} : Finset ℕ)) : ¬ hit a 0 := by
    simpa using miss {a} ∅ (singleton_subset_iff.mpr h) (empty_subset _) (by simp)
  have pair (a b : ℕ) (ha' : a ∈ ({x, y, z} : Finset ℕ))
      (hb' : b ∈ ({x, y, z} : Finset ℕ)) (ne : a ≠ b) : ¬ hit a b ∧ ¬ hit (a+b) 0 := by
    constructor
    · simpa using miss {a} {b} (singleton_subset_iff.mpr ha') (singleton_subset_iff.mpr hb') (by simp [ne])
    · simpa [ne] using miss {a,b} ∅ (insert_subset ha' (singleton_subset_iff.mpr hb')) (empty_subset _) (by simp)
  have mx : x ∈ ({x,y,z} : Finset ℕ) := by simp
  have my : y ∈ ({x,y,z} : Finset ℕ) := by simp
  have mz : z ∈ ({x,y,z} : Finset ℕ) := by simp
  have xz := xy.trans yz
  rcases test (single x mx) (single y my) (single z mz) (pair x y mx my xy.ne)
    (pair x z mx mz xz.ne) (pair y z my mz yz.ne) with h | h | h | h
  · apply miss {x,y,z} ∅ (Subset.refl _) (empty_subset _) (by simp)
    simpa [hit, xy.ne, xz.ne, yz.ne, add_assoc] using h
  · apply miss {x,y} {z} (by simp) (by simp) (by
      intro e
      have : x ∈ ({z} : Finset ℕ) := e ▸ mem_insert_self x {y}
      exact xz.ne (mem_singleton.mp this))
    simpa [hit, xy.ne] using h
  · apply miss {x,z} {y} (by simp) (by simp) (by
      intro e
      have : x ∈ ({y} : Finset ℕ) := e ▸ mem_insert_self x {z}
      exact xy.ne (mem_singleton.mp this))
    simpa [hit, xz.ne] using h
  · apply miss {y,z} {x} (by simp) (by simp) (by
      intro e
      have : y ∈ ({x} : Finset ℕ) := e ▸ mem_insert_self y {z}
      exact xy.ne' (mem_singleton.mp this))
    simpa [hit, yz.ne] using h

end OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H1_R2
