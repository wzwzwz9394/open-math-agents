import OMAStatements.S_g_ip_proximity_delta_minus_1

-- Credit: @Qwert-ly
-- Least mass as in R1, following Kuhlmann–Xu and @brownjasonlee.
namespace OMA.R_g_ip_proximity_delta_minus_1_R2

open OMA.S_g_ip_proximity_delta_minus_1

-- Normalize the marked column, reflect signs and maximize price on the projected box.
def H1 : Prop :=
  ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) (D : ℕ), 3 ≤ m → 2 ≤ D →
    (A.map (Int.cast : ℤ → ℚ)).rank = m → (∀ e, |minor A e| ≤ D) →
    ∀ y : Fin n → ℝ, (∀ i, ∑ j, (A i j : ℝ) * y j = 0) →
    ∀ k, (∃ i, A i k ≠ 0) →
    ∃ (g : ℕ) (B : Matrix (Fin (m - 1)) (Fin (n - 1)) ℤ)
      (c : Fin (n - 1) → ℤ) (u : Fin (n - 1) → ℝ),
      0 < g ∧ g ≤ D ∧ (∃ e, minor B e ≠ 0) ∧
      (∀ e, (g : ℤ) * |minor B e| ≤ D) ∧
      (∀ e, |minor (Matrix.of (Fin.cons c (fun i => B i))) e| ≤ D) ∧
      (∀ j, 0 ≤ u j) ∧ (∀ i, ∑ j, (B i j : ℝ) * u j = 0) ∧
      (∀ d : Fin (n - 1) → ℝ, (∀ i, ∑ j, (B i j : ℝ) * d j = 0) →
        (∀ j, (∃ a : ℤ, u j = a) → d j = 0) → d = 0) ∧
      (g : ℝ) * |y k| ≤ (∑ j, (c j : ℝ) * u j) ∧
      ∀ x : Fin (n - 1) → ℤ, (∀ i, ∑ j, B i j * x j = 0) →
        (∀ j, 0 ≤ x j ∧ x j ≤ ⌈u j⌉) →
        (g : ℤ) ∣ (∑ j, c j * x j) →
        0 < (∑ j, c j * x j) → (∑ j, c j * x j) ≤ (g : ℤ) * ⌈|y k|⌉ →
        ∃ w : Fin n → ℤ, w ≠ 0 ∧ (∀ i, ∑ j, (A i j : ℝ) * (w j : ℝ) = 0) ∧
          ∀ j, ⌊min 0 (y j)⌋ ≤ w j ∧ w j ≤ ⌈max 0 (y j)⌉

-- Aggregate atom estimate via a collision of prefix sums modulo g.
def H2 : Prop :=
  ∀ (r s g D : ℕ) (B : Matrix (Fin r) (Fin s) ℤ) (c : Fin s → ℤ),
    0 < g → g ≤ D → (∃ e, minor B e ≠ 0) →
      (∀ e, (g : ℤ) * |minor B e| ≤ D) →
      (∀ e, |minor (Matrix.of (Fin.cons c (fun i => B i))) e| ≤ D) →
    ∀ w : Fin s → ℤ, (∀ i, ∑ j, B i j * w j = 0) → (∀ j, 0 ≤ w j) →
      ((g : ℤ) - 1) * D < (∑ j, c j * w j) →
      ∃ x : Fin s → ℤ, (∀ i, ∑ j, B i j * x j = 0) ∧
        (∀ j, 0 ≤ x j ∧ x j ≤ w j) ∧ (g : ℤ) ∣ (∑ j, c j * x j) ∧
        0 < (∑ j, c j * x j) ∧ (∑ j, c j * x j) ≤ (g : ℤ) * D

-- Signed fractional remainder with independent fractional columns.
def H3 : Prop :=
  ∀ (r s g D : ℕ) (B : Matrix (Fin r) (Fin s) ℤ) (c : Fin s → ℤ),
    0 < g → g ≤ D → (∃ e, minor B e ≠ 0) →
      (∀ e, (g : ℤ) * |minor B e| ≤ D) →
      (∀ e, |minor (Matrix.of (Fin.cons c (fun i => B i))) e| ≤ D) →
    ∀ v : Fin s → ℝ, (∀ i, ∑ j, (B i j : ℝ) * v j = 0) →
      (∀ d : Fin s → ℝ, (∀ i, ∑ j, (B i j : ℝ) * d j = 0) →
        (∀ j, (∃ a : ℤ, v j = a) → d j = 0) → d = 0) →
      (∀ x : Fin s → ℤ, (∀ i, ∑ j, B i j * x j = 0) →
        (∀ j, ⌊min 0 (v j)⌋ ≤ x j ∧ x j ≤ ⌈max 0 (v j)⌉) → x = 0) →
      (∑ j, (c j : ℝ) * v j) ≤ (D : ℝ) - g

lemma least_weight {α : Type} (P : α → Prop) (f : α → ℕ) (h : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, P y → f x ≤ f y := by
  classical
  have ex : ∃ k : ℕ, ∃ x, P x ∧ f x = k := by
    obtain ⟨x, hx⟩ := h
    exact ⟨f x, x, hx, rfl⟩
  obtain ⟨x, hx, he⟩ := Nat.find_spec ex
  refine ⟨x, hx, fun y hy => ?_⟩
  rw [he]
  exact Nat.find_min' ex ⟨y, hy, rfl⟩

lemma shift_sum {n : ℕ} (a x v : Fin n → ℝ) (t : ℝ) :
    (∑ j, a j * (x j + t * v j)) =
      (∑ j, a j * x j) + t * ∑ j, a j * v j := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

-- A single radius works for both signs on every positive coordinate.
lemma small_radius {n : ℕ} (x v : Fin n → ℝ) (hx : ∀ j, 0 ≤ x j) :
    ∃ t : ℝ, 0 < t ∧ ∀ j, x j ≠ 0 → t * |v j| ≤ x j := by
  let r : Fin n → ℝ := fun j => if x j = 0 then 1 else x j / (|v j| + 1)
  have hr : ∀ j, 0 < r j := by
    intro j
    dsimp [r]
    split
    · exact zero_lt_one
    · rename_i h
      exact div_pos (lt_of_le_of_ne (hx j) (Ne.symm h)) (by positivity)
  by_cases hs : (Finset.univ : Finset (Fin n)).Nonempty
  · obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ r hs
    refine ⟨r i, hr i, fun j hj => ?_⟩
    have h := hi j (Finset.mem_univ j)
    rw [show r j = x j / (|v j| + 1) from if_neg hj] at h
    have hu := (le_div_iff₀ (by positivity : 0 < |v j| + 1)).mp h
    rw [mul_add, mul_one] at hu
    exact (le_add_of_nonneg_right (hr i).le).trans hu
  · exact ⟨1, zero_lt_one, fun j _ => (hs ⟨j, Finset.mem_univ j⟩).elim⟩

lemma feasible_shift {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ} {b : Fin m → ℤ}
    {x v : Fin n → ℝ} (hx : x ∈ feasible A b)
    (hv : ∀ i, ∑ j, (A i j : ℝ) * v j = 0)
    (t : ℝ) (hn : ∀ j, 0 ≤ x j + t * v j) :
    (fun j => x j + t * v j) ∈ feasible A b := by
  refine ⟨fun i => ?_, hn⟩
  rw [shift_sum (fun j => (A i j : ℝ)) x v t, hv i, hx.1 i, mul_zero, add_zero]

-- A kernel direction pointing inward at every zero has nonpositive gain.
-- If it vanishes at all zeros, both signs are feasible and extremality kills it.
lemma vertex_direction {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ} {b : Fin m → ℤ}
    {x c v : Fin n → ℝ} (hx : x ∈ Set.extremePoints ℝ (feasible A b))
    (ho : ∀ y ∈ feasible A b, obj c y ≤ obj c x)
    (hv : ∀ i, ∑ j, (A i j : ℝ) * v j = 0)
    (hz : ∀ j, x j = 0 → 0 ≤ v j) :
    obj c v ≤ 0 ∧ ((∀ j, x j = 0 → v j = 0) → v = 0) := by
  have xf : x ∈ feasible A b := hx.1
  obtain ⟨t, ht, small⟩ := small_radius x v xf.2
  have plus : (fun j => x j + t * v j) ∈ feasible A b := by
    apply feasible_shift xf hv t
    intro j
    by_cases h : x j = 0
    · rw [h, zero_add]
      exact mul_nonneg ht.le (hz j h)
    · have hneg := mul_le_mul_of_nonneg_left (neg_le_abs (v j)) ht.le
      rw [mul_neg] at hneg
      linarith only [small j h, hneg]
  constructor
  · have hp := ho _ plus
    unfold obj at hp ⊢
    rw [shift_sum c x v t] at hp
    by_contra! h
    exact (not_lt_of_ge hp) (lt_add_of_pos_right _ (mul_pos ht h))
  · intro vanish
    have minus : (fun j => x j + (-t) * v j) ∈ feasible A b := by
      apply feasible_shift xf hv (-t)
      intro j
      by_cases h : x j = 0
      · simp [h, vanish j h]
      · have hpos := mul_le_mul_of_nonneg_left (le_abs_self (v j)) ht.le
        rw [neg_mul]
        linarith only [small j h, hpos]
    have he : (fun j => x j + t * v j) = x := by
      apply hx.2 plus minus
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      funext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    funext j
    have h : x j + t * v j = x j := congrFun he j
    exact (mul_eq_zero.mp (show t * v j = 0 by linarith only [h])).resolve_left ht.ne'

-- The upper rounded endpoint is bounded by the integer coordinate itself.
lemma box_bounds {x : ℝ} {z w : ℤ} (hx : 0 ≤ x) (hz : 0 ≤ (z : ℝ))
    (hw : ⌊min 0 ((z : ℝ) - x)⌋ ≤ w ∧ w ≤ ⌈max 0 ((z : ℝ) - x)⌉) :
    w ≤ z ∧ (x = 0 → 0 ≤ w) := by
  constructor
  · exact hw.2.trans (Int.ceil_le.mpr (max_le hz (sub_le_self _ hx)))
  · intro h
    refine le_trans ?_ hw.1
    apply Int.le_floor.mpr
    rw [h, sub_zero, Int.cast_zero]
    exact le_min le_rfl hz

lemma delete_optimal {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ} {b : Fin m → ℤ}
    {c : Fin n → ℝ} {z w : Fin n → ℤ}
    (hz : (fun j => (z j : ℝ)) ∈ feasible A b)
    (ho : ∀ u : Fin n → ℤ, (fun j => (u j : ℝ)) ∈ feasible A b →
      obj c (fun j => (u j : ℝ)) ≤ obj c (fun j => (z j : ℝ)))
    (hw : ∀ i, ∑ j, (A i j : ℝ) * (w j : ℝ) = 0)
    (hle : ∀ j, w j ≤ z j) (hc : obj c (fun j => (w j : ℝ)) ≤ 0) :
    (fun j => ((z j - w j : ℤ) : ℝ)) ∈ feasible A b ∧
      ∀ u : Fin n → ℤ, (fun j => (u j : ℝ)) ∈ feasible A b →
        obj c (fun j => (u j : ℝ)) ≤ obj c (fun j => ((z j - w j : ℤ) : ℝ)) := by
  constructor
  · constructor
    · intro i
      simp only [Int.cast_sub, mul_sub, Finset.sum_sub_distrib]
      rw [hw i, sub_zero]
      exact hz.1 i
    · intro j
      have hn : 0 ≤ z j - w j := sub_nonneg.mpr (hle j)
      change (0 : ℝ) ≤ ((z j - w j : ℤ) : ℝ)
      exact_mod_cast hn
  · intro u hu
    refine (ho u hu).trans ?_
    simp only [obj, Int.cast_sub, mul_sub, Finset.sum_sub_distrib]
    exact (le_sub_self_iff _).mpr hc

-- Measure mass only on a designated set of coordinates.
lemma mass_rigid {n : ℕ} (S : Finset (Fin n)) (z w : Fin n → ℤ)
    (hle : ∀ j, w j ≤ z j) (hn : ∀ j ∈ S, 0 ≤ w j)
    (hmin : (∑ j ∈ S, (z j).toNat) ≤ ∑ j ∈ S, (z j - w j).toNat) :
    ∀ j ∈ S, w j = 0 := by
  intro j hj
  by_contra hne
  apply (not_lt_of_ge hmin)
  apply Finset.sum_lt_sum
  · intro i hi
    have := hn i hi
    omega
  · refine ⟨j, hj, ?_⟩
    have h₁ := hn j hj
    have h₂ := hle j
    omega

lemma remainder_bound (rem : H3) {r s g D : ℕ} (B : Matrix (Fin r) (Fin s) ℤ)
    (c : Fin s → ℤ) (hg : 0 < g) (hle : g ≤ D) (hr : ∃ e, minor B e ≠ 0)
    (hb : ∀ e, (g : ℤ) * |minor B e| ≤ D)
    (hc : ∀ e, |minor (Matrix.of (Fin.cons c (fun i => B i))) e| ≤ D)
    (u : Fin s → ℝ) (hu : ∀ j, 0 ≤ u j) (hk : ∀ i, ∑ j, (B i j : ℝ) * u j = 0)
    (hi : ∀ d : Fin s → ℝ, (∀ i, ∑ j, (B i j : ℝ) * d j = 0) →
      (∀ j, (∃ a : ℤ, u j = a) → d j = 0) → d = 0) :
    ∃ w : Fin s → ℤ, (∀ i, ∑ j, B i j * w j = 0) ∧
      (∀ j, 0 ≤ w j ∧ w j ≤ ⌈u j⌉) ∧
      (∑ j, (c j : ℝ) * u j) - ((∑ j, c j * w j : ℤ) : ℝ) ≤ (D : ℝ) - g := by
  classical
  let T := Finset.univ.filter (fun j => ∃ a : ℤ, u j = a)
  let P := fun w : Fin s → ℤ => (∀ i, ∑ j, B i j * w j = 0) ∧
    (∀ j, 0 ≤ w j ∧ w j ≤ ⌈u j⌉)
  have ex : ∃ w, P w := ⟨0, by simp, fun j => ⟨le_rfl, Int.ceil_nonneg (hu j)⟩⟩
  obtain ⟨w, hw, hmin⟩ := least_weight P
    (fun w => ∑ j ∈ T, (⌈u j⌉ - w j).toNat) ex
  refine ⟨w, hw.1, hw.2, ?_⟩
  let v := fun j => u j - (w j : ℝ)
  have castKer : ∀ x : Fin s → ℤ, (∀ i, ∑ j, B i j * x j = 0) →
      ∀ i, ∑ j, (B i j : ℝ) * (x j : ℝ) = 0 := by
    intro x hx i
    exact_mod_cast hx i
  have hv : ∀ i, ∑ j, (B i j : ℝ) * v j = 0 := by
    intro i
    simp only [v, mul_sub, Finset.sum_sub_distrib, hk i, castKer w hw.1 i, sub_self]
  have eq : (∑ j, (c j : ℝ) * v j) =
      (∑ j, (c j : ℝ) * u j) - ((∑ j, c j * w j : ℤ) : ℝ) := by
    simp [v, mul_sub, Finset.sum_sub_distrib]
  rw [← eq]
  apply rem r s g D B c hg hle hr hb hc v hv
  · intro d hd hd0
    apply hi d hd
    rintro j ⟨a, ha⟩
    exact hd0 j ⟨a - w j, by simp [v, ha]⟩
  intro x hx box
  have bounds : ∀ j, 0 ≤ w j + x j ∧ w j + x j ≤ ⌈u j⌉ := by
    intro j
    obtain ⟨h₀, h₁⟩ := hw.2 j
    have lo : -w j ≤ ⌊min 0 (v j)⌋ := by
      apply Int.le_floor.mpr
      rw [Int.cast_neg]
      have hw0 : (0 : ℝ) ≤ w j := by exact_mod_cast h₀
      exact le_min (neg_nonpos.mpr hw0) (by unfold v; linarith [hu j])
    have up : ⌈max 0 (v j)⌉ ≤ ⌈u j⌉ - w j := by
      apply Int.ceil_le.mpr
      rw [Int.cast_sub]
      have hw1 : (w j : ℝ) ≤ (⌈u j⌉ : ℝ) := by exact_mod_cast h₁
      exact max_le (sub_nonneg.mpr hw1) (sub_le_sub (Int.le_ceil _) le_rfl)
    have := box j
    omega
  have hp : P (fun j => w j + x j) := by
    refine ⟨?_, bounds⟩
    intro i
    simp only [mul_add, Finset.sum_add_distrib, hw.1 i, hx i, add_zero]
  have nn : ∀ j ∈ T, 0 ≤ x j := by
    intro j hj
    obtain ⟨a, ha⟩ := (Finset.mem_filter.mp hj).2
    have h := (hw.2 j).2
    rw [ha, Int.ceil_intCast] at h
    apply le_trans _ (box j).1
    apply Int.le_floor.mpr
    rw [Int.cast_zero]
    exact le_min le_rfl (sub_nonneg.mpr (ha.symm ▸ (by exact_mod_cast h : (w j : ℝ) ≤ a)))
  have vanish := mass_rigid T (fun j => ⌈u j⌉ - w j) x
    (fun j => by have := bounds j; omega) nn
    (by simpa only [← sub_sub] using hmin _ hp)
  have hzero := hi (fun j => (x j : ℝ)) (castKer x hx)
    (fun j hj => by rw [vanish j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩), Int.cast_zero])
  funext j
  have hj : (x j : ℝ) = 0 := congrFun hzero j
  exact_mod_cast hj

theorem main : H1 → H2 → H3 → type_of% @OMA.S_g_ip_proximity_delta_minus_1.main := by
  classical
  intro proj atoms rem m n A Δ hm hΔ hr _hg hb _attain b c xs hx ho hex
  let S : Finset (Fin n) := Finset.univ.filter (fun j => xs j = 0)
  let mass : (Fin n → ℤ) → ℕ := fun z => ∑ j ∈ S, (z j).toNat
  obtain ⟨z, hz, hmin⟩ := least_weight _ mass hex
  refine ⟨z, hz.1, hz.2, ?_⟩
  let y : Fin n → ℝ := fun j => (z j : ℝ) - xs j
  have xf : xs ∈ feasible A b := hx.1
  have hy : ∀ i, ∑ j, (A i j : ℝ) * y j = 0 := by
    intro i
    simp only [y, mul_sub, Finset.sum_sub_distrib]
    rw [hz.1.1 i, xf.1 i, sub_self]
  have isolated : ∀ w : Fin n → ℤ, (∀ i, ∑ j, (A i j : ℝ) * (w j : ℝ) = 0) →
      (∀ j, ⌊min 0 (y j)⌋ ≤ w j ∧ w j ≤ ⌈max 0 (y j)⌉) → w = 0 := by
    intro w hw hbox
    have bounds : ∀ j, w j ≤ z j ∧ (xs j = 0 → 0 ≤ w j) :=
      fun j => box_bounds (xf.2 j) (hz.1.2 j) (hbox j)
    have hle : ∀ j, w j ≤ z j := fun j => (bounds j).1
    have hn : ∀ j, xs j = 0 → 0 ≤ (w j : ℝ) := by
      intro j hj
      exact_mod_cast (bounds j).2 hj
    obtain ⟨hc, rigid⟩ := vertex_direction (v := fun j => (w j : ℝ)) hx ho hw hn
    have hd := delete_optimal (z := z) (w := w) hz.1 hz.2 hw hle hc
    have hmass := hmin (fun j => z j - w j) hd
    have vanish := mass_rigid S z w hle
      (fun j hj => (bounds j).2 (Finset.mem_filter.mp hj).2) hmass
    have hv : (fun j => (w j : ℝ)) = 0 := by
      apply rigid
      intro j hj
      rw [vanish j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩), Int.cast_zero]
    funext j
    have hj : (w j : ℝ) = 0 := congrFun hv j
    exact_mod_cast hj
  intro k
  rw [abs_sub_comm]
  change |y k| ≤ (Δ : ℝ) - 1
  by_contra! bad
  have nz : ∃ i, A i k ≠ 0 := by
    by_contra! zero
    let a : ℤ := if 0 ≤ y k then 1 else -1
    let w : Fin n → ℤ := fun j => if j = k then a else 0
    have wk : ∀ i, ∑ j, (A i j : ℝ) * (w j : ℝ) = 0 := by
      intro i
      simp [w, mul_ite, zero]
    have ww : w = 0 := by
      apply isolated w wk
      intro j
      by_cases h : j = k
      · subst j
        have hd : (2 : ℝ) ≤ Δ := by exact_mod_cast hΔ
        simp only [w, if_pos rfl, a]
        split
        · constructor
          · exact (Int.floor_le_floor (min_le_left _ _)).trans (by norm_num)
          · rename_i hp
            rw [abs_of_nonneg hp] at bad
            have h : (1 : ℝ) ≤ max 0 (y k) := le_trans (by linarith) (le_max_right _ _)
            simpa using Int.ceil_le_ceil h
        · rename_i hn
          rw [abs_of_neg (lt_of_not_ge hn)] at bad
          constructor
          · have h : min 0 (y k) ≤ (-1 : ℝ) := (min_le_right _ _).trans (by linarith)
            have h' : min 0 (y k) ≤ ((-1 : ℤ) : ℝ) := by simpa using h
            exact (Int.floor_le_floor h').trans_eq (Int.floor_intCast (-1 : ℤ))
          · exact le_trans (by norm_num : (-1 : ℤ) ≤ 0) (Int.ceil_nonneg (le_max_left _ _))
      · simp only [w, if_neg h]
        exact ⟨by simpa using Int.floor_le_floor (min_le_left (0 : ℝ) (y j)), Int.ceil_nonneg (le_max_left _ _)⟩
    have ha : a = 0 := by simpa [w] using congrFun ww k
    unfold a at ha
    split at ha <;> omega
  obtain ⟨g, B, p, u, gp, gd, br, bm, pm, un, uk, ui, price, lift⟩ :=
    proj m n A Δ hm hΔ hr hb y hy k nz
  obtain ⟨w, wk, wb, gap⟩ := remainder_bound rem B p gp gd br bm pm u un uk ui
  have big : ((g : ℤ) - 1) * Δ < (∑ j, p j * w j) := by
    have t := mul_lt_mul_of_pos_left bad (show (0 : ℝ) < g by exact_mod_cast gp)
    have h : ((g : ℝ) - 1) * Δ < ((∑ j, p j * w j : ℤ) : ℝ) := by
      linarith only [t, price, gap]
    exact_mod_cast h
  obtain ⟨x, xk, xb, xd, xp, xu⟩ :=
    atoms _ _ g Δ B p gp gd br bm pm w wk (fun j => (wb j).1) big
  have cap : (Δ : ℤ) ≤ ⌈|y k|⌉ := by
    have h := Int.le_ceil |y k|
    have h' : (Δ : ℤ) - 1 < ⌈|y k|⌉ := by exact_mod_cast bad.trans_le h
    omega
  obtain ⟨q, nq, qk, qb⟩ := lift x xk
    (fun j => ⟨(xb j).1, (xb j).2.trans (wb j).2⟩) xd xp
    (xu.trans (mul_le_mul_of_nonneg_left cap (by positivity)))
  exact nq (isolated q qk qb)

end OMA.R_g_ip_proximity_delta_minus_1_R2
