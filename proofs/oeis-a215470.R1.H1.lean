import OMAReductions.R_oeis_a215470_R1

-- Credit: @para1lel

namespace OMA.S_oeis_a215470

private def corner (t : ℕ) : ℕ := (t + 1) ^ 2 / 4

private theorem corner_mono : Monotone corner := by
  intro a b hab
  exact Nat.div_le_div_right (Nat.pow_le_pow_left (Nat.add_le_add_right hab 1) 2)

private theorem dir_of_corners {n k : ℕ} (hk : k < 2 * n)
    (hlo : corner k < n) (hhi : n ≤ corner (k + 1)) :
    dir n = (match k % 4 with
      | 0 => (1, 0)
      | 1 => (0, 1)
      | 2 => (-1, 0)
      | _ => (0, -1)) := by
  have hfilter : (Finset.range (2 * n)).filter
      (fun t => 1 ≤ t ∧ corner t < n) = Finset.Icc 1 k := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro ⟨_, ht, htn⟩
      refine ⟨ht, ?_⟩
      by_contra! hkt
      exact (not_lt_of_ge (hhi.trans (corner_mono (by omega)))) htn
    · rintro ⟨ht, htk⟩
      exact ⟨htk.trans_lt hk, ht, (corner_mono htk).trans_lt hlo⟩
  unfold dir
  change (match ((Finset.range (2 * n)).filter (fun t => 1 ≤ t ∧ corner t < n)).card % 4 with
    | 0 => (1, 0) | 1 => (0, 1) | 2 => (-1, 0) | _ => (0, -1)) = _
  rw [hfilter, Nat.card_Icc, Nat.add_sub_cancel]

private theorem corner_even (a : ℕ) : corner (2 * a) = a ^ 2 + a := by
  unfold corner
  apply Nat.div_eq_of_lt_le <;> nlinarith

private theorem corner_odd (a : ℕ) : corner (2 * a + 1) = (a + 1) ^ 2 := by
  unfold corner
  apply Nat.div_eq_of_lt_le <;> nlinarith

-- The ring of radius `s + 1` begins just after `base s`.
private def base (s : ℕ) : ℕ := (2 * s + 1) ^ 2

private theorem base_le (s : ℕ) : 2 * s + 1 ≤ base s := by
  unfold base
  nlinarith

private theorem ring_corners (s : ℕ) :
    corner (4 * s) < base s ∧
    corner (4 * s + 1) = base s ∧
    corner (4 * s + 2) + 1 = base s + 2 * (s + 1) ∧
    corner (4 * s + 3) + 1 = base s + 4 * (s + 1) ∧
    corner (4 * s + 4) + 1 = base s + 6 * (s + 1) ∧
    corner (4 * s + 5) = base (s + 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 4 * s = 2 * (2 * s) by omega, corner_even]
    unfold base
    nlinarith
  · rw [show 4 * s + 1 = 2 * (2 * s) + 1 by omega, corner_odd]
    rfl
  · rw [show 4 * s + 2 = 2 * (2 * s + 1) by omega, corner_even]
    unfold base
    ring
  · rw [show 4 * s + 3 = 2 * (2 * s + 1) + 1 by omega, corner_odd]
    unfold base
    ring
  · rw [show 4 * s + 4 = 2 * (2 * s + 2) by omega, corner_even]
    unfold base
    ring
  · rw [show 4 * s + 5 = 2 * (2 * (s + 1)) + 1 by omega, corner_odd]
    rfl

private theorem base_succ (s : ℕ) : base (s + 1) = base s + 8 * (s + 1) := by
  unfold base
  ring

private theorem dir_base (s : ℕ) : dir (base s) = (1, 0) := by
  obtain ⟨h0, h1, _, _, _, _⟩ := ring_corners s
  have hb := base_le s
  rw [dir_of_corners (k := 4 * s) (by omega) h0 (by omega)]
  rw [show (4 * s) % 4 = 0 by omega]
  rfl

private theorem dir_right_edge (s j : ℕ) (hj : 1 ≤ j) (hj' : j < 2 * (s + 1)) :
    dir (base s + j) = (0, 1) := by
  obtain ⟨_, h1, h2, _, _, _⟩ := ring_corners s
  have hb := base_le s
  have hhi : base s + j ≤ corner (4 * s + 1 + 1) := by
    rw [show 4 * s + 1 + 1 = 4 * s + 2 by omega]
    omega
  rw [dir_of_corners (k := 4 * s + 1) (by omega) (by omega) hhi,
    show (4 * s + 1) % 4 = 1 by omega]
  rfl

private theorem dir_top_edge (s j : ℕ) (hj : j < 2 * (s + 1)) :
    dir (base s + 2 * (s + 1) + j) = (-1, 0) := by
  obtain ⟨_, _, h2, h3, _, _⟩ := ring_corners s
  have hb := base_le s
  have hhi : base s + 2 * (s + 1) + j ≤ corner (4 * s + 2 + 1) := by
    rw [show 4 * s + 2 + 1 = 4 * s + 3 by omega]
    omega
  rw [dir_of_corners (k := 4 * s + 2) (by omega) (by omega) hhi,
    show (4 * s + 2) % 4 = 2 by omega]
  rfl

private theorem dir_left_edge (s j : ℕ) (hj : j < 2 * (s + 1)) :
    dir (base s + 4 * (s + 1) + j) = (0, -1) := by
  obtain ⟨_, _, _, h3, h4, _⟩ := ring_corners s
  have hb := base_le s
  have hhi : base s + 4 * (s + 1) + j ≤ corner (4 * s + 3 + 1) := by
    rw [show 4 * s + 3 + 1 = 4 * s + 4 by omega]
    omega
  rw [dir_of_corners (k := 4 * s + 3) (by omega) (by omega) hhi,
    show (4 * s + 3) % 4 = 3 by omega]
  rfl

private theorem dir_bottom_edge (s j : ℕ) (hj : j < 2 * (s + 1)) :
    dir (base s + 6 * (s + 1) + j) = (1, 0) := by
  obtain ⟨_, _, _, _, h4, h5⟩ := ring_corners s
  have hb := base_le s
  rw [base_succ] at h5
  have hhi : base s + 6 * (s + 1) + j ≤ corner (4 * s + 4 + 1) := by
    rw [show 4 * s + 4 + 1 = 4 * s + 5 by omega]
    omega
  rw [dir_of_corners (k := 4 * s + 4) (by omega) (by omega) hhi,
    show (4 * s + 4) % 4 = 0 by omega]
  rfl

theorem pos_one : pos 1 = (0, 0) := by
  simp [pos]

private theorem pos_succ {n : ℕ} (hn : 1 ≤ n) :
    pos (n + 1) = ((pos n).1 + (dir n).1, (pos n).2 + (dir n).2) := by
  have hIcc : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : n ∉ Finset.Icc 1 (n - 1) := by
    simp only [Finset.mem_Icc]
    omega
  simp [pos, hIcc, Finset.sum_insert hnot, add_comm]

private theorem pos_add_steps (n len : ℕ) (hn : 1 ≤ n) (d : ℤ × ℤ)
    (hd : ∀ i < len, dir (n + i) = d) :
    pos (n + len) = ((pos n).1 + (len : ℤ) * d.1, (pos n).2 + (len : ℤ) * d.2) := by
  induction len with
  | zero => simp
  | succ len ih =>
    rw [Nat.add_succ, pos_succ (by omega), ih (fun i hi => hd i (by omega)), hd len (by omega)]
    apply Prod.ext <;> simp only [Int.natCast_succ] <;> ring

private theorem pos_ring (s : ℕ) (hbase : pos (base s) = (↑s, -(s : ℤ))) :
    (∀ j : ℕ, 1 ≤ j → j ≤ 2 * (s + 1) →
      pos (base s + j) = (↑(s + 1), -(↑(s + 1) : ℤ) + j)) ∧
    (∀ j : ℕ, j ≤ 2 * (s + 1) →
      pos (base s + 2 * (s + 1) + j) = ((↑(s + 1) : ℤ) - j, ↑(s + 1))) ∧
    (∀ j : ℕ, j ≤ 2 * (s + 1) →
      pos (base s + 4 * (s + 1) + j) = (-(↑(s + 1) : ℤ), (↑(s + 1) : ℤ) - j)) ∧
    (∀ j : ℕ, j ≤ 2 * (s + 1) →
      pos (base s + 6 * (s + 1) + j) = (-(↑(s + 1) : ℤ) + j, -(↑(s + 1) : ℤ))) := by
  let r := s + 1
  have hb := base_le s
  have hstart : pos (base s + 1) = (↑r, -(r : ℤ) + 1) := by
    rw [pos_succ (by omega), hbase, dir_base]
    simp [r]
  have hright (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 2 * r) :
      pos (base s + j) = (↑r, -(r : ℤ) + j) := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    have hsteps := pos_add_steps (base s + 1) i (by omega) (0, 1) (by
      intro t ht
      rw [Nat.add_assoc]
      exact dir_right_edge s (1 + t) (by omega) (by omega))
    rw [show base s + i.succ = base s + 1 + i by omega, hsteps, hstart]
    simp only [mul_zero, add_zero, mul_one, Int.natCast_succ, Prod.mk.injEq, true_and]
    omega
  have htop (j : ℕ) (hj : j ≤ 2 * r) :
      pos (base s + 2 * r + j) = ((r : ℤ) - j, ↑r) := by
    rw [pos_add_steps _ j (by omega) (-1, 0) (fun i hi => dir_top_edge s i (by omega)),
      hright _ (by omega) (by omega)]
    simp only [Int.natCast_mul, Prod.mk.injEq]
    constructor <;> ring
  have hleft (j : ℕ) (hj : j ≤ 2 * r) :
      pos (base s + 4 * r + j) = (-(r : ℤ), (r : ℤ) - j) := by
    rw [pos_add_steps _ j (by omega) (0, -1) (fun i hi => dir_left_edge s i (by omega)),
      show base s + 4 * r = base s + 2 * r + 2 * r by omega, htop _ (by omega)]
    simp only [Int.natCast_mul, Prod.mk.injEq]
    constructor <;> ring
  have hbottom (j : ℕ) (hj : j ≤ 2 * r) :
      pos (base s + 6 * r + j) = (-(r : ℤ) + j, -(r : ℤ)) := by
    rw [pos_add_steps _ j (by omega) (1, 0) (fun i hi => dir_bottom_edge s i (by omega)),
      show base s + 6 * r = base s + 4 * r + 2 * r by omega, hleft _ (by omega)]
    simp only [Int.natCast_mul, Prod.mk.injEq]
    constructor <;> ring
  exact ⟨hright, htop, hleft, hbottom⟩

private theorem pos_base (s : ℕ) : pos (base s) = (↑s, -(s : ℤ)) := by
  induction s with
  | zero => simpa [base] using pos_one
  | succ s ih =>
    rw [base_succ, show base s + 8 * (s + 1) = base s + 6 * (s + 1) + 2 * (s + 1) by omega,
      (pos_ring s ih).2.2.2 _ le_rfl]
    simp only [Int.natCast_mul, Prod.mk.injEq, and_true]
    ring

theorem pos_right {r j : ℕ} (hr : 1 ≤ r) (hj : 1 ≤ j) (hj' : j ≤ 2 * r) :
    pos ((2 * r - 1)^2 + j) = (↑r, -(r : ℤ) + j) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  change pos (base s + j) = _
  exact (pos_ring s (pos_base s)).1 j hj hj'

theorem pos_top {r j : ℕ} (hr : 1 ≤ r) (_hj : 1 ≤ j) (hj' : j ≤ 2 * r) :
    pos ((2 * r - 1)^2 + 2 * r + j) = ((r : ℤ) - j, ↑r) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  change pos (base s + 2 * (s + 1) + j) = _
  exact (pos_ring s (pos_base s)).2.1 j hj'

theorem pos_left {r j : ℕ} (hr : 1 ≤ r) (_hj : 1 ≤ j) (hj' : j ≤ 2 * r) :
    pos ((2 * r - 1)^2 + 4 * r + j) = (-(r : ℤ), (r : ℤ) - j) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  change pos (base s + 4 * (s + 1) + j) = _
  exact (pos_ring s (pos_base s)).2.2.1 j hj'

theorem pos_bottom {r j : ℕ} (hr : 1 ≤ r) (_hj : 1 ≤ j) (hj' : j ≤ 2 * r) :
    pos ((2 * r - 1)^2 + 6 * r + j) = (-(r : ℤ) + j, -(r : ℤ)) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  change pos (base s + 6 * (s + 1) + j) = _
  exact (pos_ring s (pos_base s)).2.2.2 j hj'

end OMA.S_oeis_a215470

namespace OMA.S_oeis_a215470

/-- The label of a lattice point, counted backwards from the bottom-right corner of its ring. -/
def label (x y : ℤ) : ℕ :=
  let r : ℤ := ↑(max x.natAbs y.natAbs)
  let q := (2 * r + 1) ^ 2
  (if y = -r then q - (r - x)
   else if x = -r then q - 2 * r - (y + r)
   else if y = r then q - 4 * r - (x + r)
   else q - 6 * r - (r - y)).toNat

private theorem natAbs_cast_le {z r : ℤ} (hz₁ : -r ≤ z) (hz₂ : z ≤ r) :
    (z.natAbs : ℤ) ≤ r := by
  rcases Int.natAbs_eq z with h | h <;> omega

private theorem ringRadius_row {r x : ℤ} (hr : 0 ≤ r) (hx₁ : -r ≤ x) (hx₂ : x ≤ r) :
    (↑(max x.natAbs r.natAbs) : ℤ) = r := by
  have hrAbs := Int.natAbs_of_nonneg hr
  have hxAbs := natAbs_cast_le hx₁ hx₂
  rw [max_eq_right (by omega), hrAbs]

theorem label_bottom {r x : ℤ} (hr : 0 ≤ r) (hx₁ : -r ≤ x) (hx₂ : x ≤ r) :
    (label x (-r) : ℤ) = (2 * r + 1) ^ 2 - (r - x) := by
  unfold label
  dsimp only
  rw [Int.natAbs_neg, ringRadius_row hr hx₁ hx₂, if_pos rfl,
    Int.toNat_of_nonneg (by nlinarith [sq_nonneg (2 * r - 1)])]

theorem label_left {r y : ℤ} (hr : 0 ≤ r) (hy₁ : -r ≤ y) (hy₂ : y ≤ r) :
    (label (-r) y : ℤ) = (2 * r + 1) ^ 2 - 2 * r - (y + r) := by
  by_cases h : y = -r
  · subst y
    rw [label_bottom hr (le_refl _) (by omega)]
    ring
  · unfold label
    dsimp only
    rw [Int.natAbs_neg, max_comm r.natAbs y.natAbs, ringRadius_row hr hy₁ hy₂, if_neg h,
      if_pos rfl, Int.toNat_of_nonneg (by nlinarith [sq_nonneg (2 * r - 1)])]

theorem label_top {r x : ℤ} (hr : 0 ≤ r) (hx₁ : -r ≤ x) (hx₂ : x ≤ r) :
    (label x r : ℤ) = (2 * r + 1) ^ 2 - 4 * r - (x + r) := by
  by_cases h : x = -r
  · subst x
    rw [label_left hr (by omega) (le_refl _)]
    ring
  · unfold label
    dsimp only
    rw [ringRadius_row hr hx₁ hx₂, if_neg (show r ≠ -r by omega), if_neg h, if_pos rfl,
      Int.toNat_of_nonneg (by nlinarith [sq_nonneg (2 * r - 1)])]

theorem label_right {r y : ℤ} (hr : 0 ≤ r) (hy₁ : -r < y) (hy₂ : y ≤ r) :
    (label r y : ℤ) = (2 * r + 1) ^ 2 - 6 * r - (r - y) := by
  by_cases h : y = r
  · subst y
    rw [label_top hr (by omega) (le_refl _)]
    ring
  · unfold label
    dsimp only
    rw [max_comm r.natAbs y.natAbs, ringRadius_row hr hy₁.le hy₂, if_neg (ne_of_gt hy₁),
      if_neg (show r ≠ -r by omega), if_neg h,
      Int.toNat_of_nonneg (by nlinarith [sq_nonneg (2 * r - 1)])]

end OMA.S_oeis_a215470

namespace OMA.S_oeis_a215470

private theorem ring_width {r : ℕ} (hr : 1 ≤ r) :
    (2 * r + 1) ^ 2 = (2 * r - 1) ^ 2 + 8 * r := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  simp only [Nat.succ_eq_add_one]
  rw [show 2 * (s + 1) - 1 = 2 * s + 1 by omega]
  ring

private theorem ring_base_cast {r : ℕ} (hr : 1 ≤ r) :
    (↑((2 * r - 1) ^ 2 : ℕ) : ℤ) = (2 * (r : ℤ) + 1) ^ 2 - 8 * r := by
  have h := congrArg (fun n : ℕ => (n : ℤ)) (ring_width hr)
  push_cast at h ⊢
  omega

private theorem label_origin : label 0 0 = 1 := by
  decide

/-- On the positive integers, `label` recovers the index of a spiral position. -/
theorem label_pos {n : ℕ} (hn : 1 ≤ n) : label (pos n).1 (pos n).2 = n := by
  by_cases h : n = 1
  · simpa [h, pos_one] using label_origin
  let p (r : ℕ) : Prop := n ≤ (2 * r + 1) ^ 2
  have hex : ∃ r, p r := ⟨n, by dsimp [p]; nlinarith⟩
  let r := Nat.find hex
  have hhi : n ≤ (2 * r + 1) ^ 2 := Nat.find_spec hex
  have hr : 1 ≤ r := by
    by_contra! hzero
    have : r = 0 := by omega
    rw [this] at hhi
    norm_num at hhi
    omega
  have hlo : (2 * r - 1) ^ 2 < n := by
    have hmin : ¬ p (r - 1) := Nat.find_min hex (by change r - 1 < r; omega)
    dsimp [p] at hmin
    rwa [show 2 * (r - 1) + 1 = 2 * r - 1 by omega, not_le] at hmin
  let b := (2 * r - 1) ^ 2
  change b < n at hlo
  have hcast : (b : ℤ) = (2 * (r : ℤ) + 1) ^ 2 - 8 * r := ring_base_cast hr
  rw [ring_width hr] at hhi
  change n ≤ b + 8 * r at hhi
  by_cases hright : n ≤ b + 2 * r
  · let j := n - b
    have hj : 1 ≤ j := by dsimp [j]; omega
    have hj' : j ≤ 2 * r := by dsimp [j]; omega
    have hn' : n = b + j := by dsimp [j]; omega
    have hpos : pos n = (↑r, -(r : ℤ) + j) := hn' ▸ pos_right hr hj hj'
    apply Int.ofNat_inj.mp
    rw [hpos]
    change (label (r : ℤ) (-(r : ℤ) + j) : ℤ) = n
    rw [label_right (by omega) (by omega) (by omega), hn']
    push_cast
    omega
  by_cases htop : n ≤ b + 4 * r
  · let j := n - (b + 2 * r)
    have hj : 1 ≤ j := by dsimp [j]; omega
    have hj' : j ≤ 2 * r := by dsimp [j]; omega
    have hn' : n = b + 2 * r + j := by dsimp [j]; omega
    have hpos : pos n = ((r : ℤ) - j, ↑r) := hn' ▸ pos_top hr hj hj'
    apply Int.ofNat_inj.mp
    rw [hpos]
    change (label ((r : ℤ) - j) (r : ℤ) : ℤ) = n
    rw [label_top (by omega) (by omega) (by omega), hn']
    push_cast
    omega
  by_cases hleft : n ≤ b + 6 * r
  · let j := n - (b + 4 * r)
    have hj : 1 ≤ j := by dsimp [j]; omega
    have hj' : j ≤ 2 * r := by dsimp [j]; omega
    have hn' : n = b + 4 * r + j := by dsimp [j]; omega
    have hpos : pos n = (-(r : ℤ), (r : ℤ) - j) := hn' ▸ pos_left hr hj hj'
    apply Int.ofNat_inj.mp
    rw [hpos]
    change (label (-(r : ℤ)) ((r : ℤ) - j) : ℤ) = n
    rw [label_left (by omega) (by omega) (by omega), hn']
    push_cast
    omega
  · let j := n - (b + 6 * r)
    have hj : 1 ≤ j := by dsimp [j]; omega
    have hj' : j ≤ 2 * r := by dsimp [j]; omega
    have hn' : n = b + 6 * r + j := by dsimp [j]; omega
    have hpos : pos n = (-(r : ℤ) + j, -(r : ℤ)) := hn' ▸ pos_bottom hr hj hj'
    apply Int.ofNat_inj.mp
    rw [hpos]
    change (label (-(r : ℤ) + j) (-(r : ℤ)) : ℤ) = n
    rw [label_bottom (by omega) (by omega) (by omega), hn']
    push_cast
    omega

private theorem positions_cover (x y : ℤ) :
    ∃ n, 1 ≤ n ∧ n ≤ (2 * max x.natAbs y.natAbs + 1) ^ 2 ∧ pos n = (x, y) := by
  let r := max x.natAbs y.natAbs
  let R : ℤ := r
  change ∃ n, 1 ≤ n ∧ n ≤ (2 * r + 1) ^ 2 ∧ pos n = (x, y)
  have bounds {z : ℤ} (hz : z.natAbs ≤ r) : -R ≤ z ∧ z ≤ R := by
    have hz' : (z.natAbs : ℤ) ≤ R := Int.ofNat_le.mpr hz
    rcases Int.natAbs_eq z with h | h <;> omega
  obtain ⟨hx₁, hx₂⟩ := bounds (le_max_left x.natAbs y.natAbs)
  obtain ⟨hy₁, hy₂⟩ := bounds (le_max_right x.natAbs y.natAbs)
  by_cases hzero : r = 0
  · have hR : R = 0 := by simp [R, hzero]
    have hx : x = 0 := by omega
    have hy : y = 0 := by omega
    exact ⟨1, le_rfl, by simp [hzero], by simpa [hx, hy] using pos_one⟩
  have hr : 1 ≤ r := by omega
  have hsides : x = R ∨ y = R ∨ x = -R ∨ y = -R := by
    rcases le_total x.natAbs y.natAbs with h | h
    · have h' : y.natAbs = r := (max_eq_right h).symm
      rcases Int.natAbs_eq_iff.mp h' with h' | h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr (Or.inr h'))
    · have h' : x.natAbs = r := (max_eq_left h).symm
      rcases Int.natAbs_eq_iff.mp h' with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inr (Or.inl h'))
  rw [ring_width hr]
  let b := (2 * r - 1) ^ 2
  change ∃ n, 1 ≤ n ∧ n ≤ b + 8 * r ∧ pos n = (x, y)
  have offset {z : ℤ} (hz : 1 ≤ z) (hz' : z ≤ 2 * R) :
      1 ≤ z.toNat ∧ z.toNat ≤ 2 * r ∧ (z.toNat : ℤ) = z := by
    have hc := Int.toNat_of_nonneg (show 0 ≤ z by omega)
    change z ≤ 2 * (r : ℤ) at hz'
    exact ⟨by omega, by omega, hc⟩
  by_cases hright : x = R ∧ -R < y
  · obtain ⟨hj, hj', hc⟩ := offset (z := y + R) (by omega) (by omega)
    refine ⟨b + (y + R).toNat, by omega, by omega, ?_⟩
    rw [pos_right hr hj hj']
    change (R, -R + ↑(y + R).toNat) = (x, y)
    rw [hc, hright.1]
    congr 1
    omega
  by_cases htop : y = R ∧ x < R
  · obtain ⟨hj, hj', hc⟩ := offset (z := R - x) (by omega) (by omega)
    refine ⟨b + 2 * r + (R - x).toNat, by omega, by omega, ?_⟩
    rw [pos_top hr hj hj']
    change (R - ↑(R - x).toNat, R) = (x, y)
    rw [hc, htop.1]
    congr 1
    omega
  by_cases hleft : x = -R ∧ y < R
  · obtain ⟨hj, hj', hc⟩ := offset (z := R - y) (by omega) (by omega)
    refine ⟨b + 4 * r + (R - y).toNat, by omega, by omega, ?_⟩
    rw [pos_left hr hj hj']
    change (-R, R - ↑(R - y).toNat) = (x, y)
    rw [hc, hleft.1]
    congr 1
    omega
  · have hR : 1 ≤ R := Int.ofNat_le.mpr hr
    have hbottom : y = -R ∧ -R < x := by omega
    obtain ⟨hj, hj', hc⟩ := offset (z := x + R) (by omega) (by omega)
    refine ⟨b + 6 * r + (x + R).toNat, by omega, by omega, ?_⟩
    rw [pos_bottom hr hj hj']
    change (-R + ↑(x + R).toNat, -R) = (x, y)
    rw [hc, hbottom.1]
    congr 1
    omega

private theorem label_spec (x y : ℤ) :
    1 ≤ label x y ∧ label x y ≤ (2 * max x.natAbs y.natAbs + 1) ^ 2 ∧
      pos (label x y) = (x, y) := by
  obtain ⟨n, hn, hupper, hpos⟩ := positions_cover x y
  have hlabel := label_pos hn
  rw [hpos] at hlabel
  rw [show label x y = n from hlabel]
  exact ⟨hn, hupper, hpos⟩

theorem pos_label (x y : ℤ) : pos (label x y) = (x, y) := (label_spec x y).2.2

theorem label_pos_nat (x y : ℤ) : 1 ≤ label x y := (label_spec x y).1

theorem label_upper (x y : ℤ) : label x y ≤ (2 * max x.natAbs y.natAbs + 1) ^ 2 :=
  (label_spec x y).2.1

end OMA.S_oeis_a215470

namespace OMA.S_oeis_a215470

theorem spiral_checkerboard {n : ℕ} (hn : 1 ≤ n) :
    ((pos n).1 + (pos n).2 + 1) % 2 = (n : ℤ) % 2 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  induction k with
  | zero => decide +kernel
  | succ k ih =>
    have step : pos (k+2) = ((pos (k+1)).1 + (dir (k+1)).1,
        (pos (k+1)).2 + (dir (k+1)).2) := by
      simp [pos,Finset.sum_Icc_succ_top]
    change ((pos (k+2)).1 + (pos (k+2)).2 + 1) % 2 = ((k+2 : ℕ) : ℤ) % 2
    rw [step]; simp only [Nat.cast_add,Nat.cast_ofNat]
    have h := ih (by omega)
    change ((pos (k+1)).1 + (pos (k+1)).2 + 1) % 2 = ((k : ℤ)+1) % 2 at h
    unfold dir; split <;> simp <;> omega

def diagonalCoords (a b : ℤ) : Finset (ℤ × ℤ) :=
  {(a-1,b-1),(a-1,b+1),(a+1,b-1),(a+1,b+1)}

private theorem mem_diagonal {a b u v : ℤ} : (u,v) ∈ diagonalCoords a b ↔
    (u = a-1 ∨ u = a+1) ∧ (v = b-1 ∨ v = b+1) := by
  simp only [diagonalCoords,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq]
  tauto

private theorem card_diagonal (a b : ℤ) : (diagonalCoords a b).card = 4 := by
  have ha : a-1 ≠ a+1 := by omega
  have hb : b-1 ≠ b+1 := by omega
  simp [diagonalCoords, Finset.card_insert_of_notMem, ha, hb]

private theorem diagonal_of_parity {u v a b : ℤ} (hx : |u-a| ≤ 1) (hy : |v-b| ≤ 1)
    (hn : u ≠ a ∨ v ≠ b) (he : (u+v+1)%2 = (a+b+1)%2) :
    (u = a-1 ∨ u = a+1) ∧ (v = b-1 ∨ v = b+1) := by
  rw [abs_le] at hx hy
  omega

private def primeNeighborsSet (p : ℕ) := {m : ℕ | 1 ≤ m ∧ m ≠ p ∧ m.Prime ∧
  |(pos m).1 - (pos p).1| ≤ 1 ∧ |(pos m).2 - (pos p).2| ≤ 1}

theorem four_iff_diagonal (l : ℤ × ℤ → ℕ)
    (hpos : ∀ c, pos (l c) = c) (hl : ∀ n, 1 ≤ n → l (pos n) = n)
    (hpositive : ∀ c, 1 ≤ l c) {p : ℕ} (hp : p.Prime)
    (hfar : 3 ≤ max (pos p).1.natAbs (pos p).2.natAbs) :
    primeNbrs p = 4 ↔ ∀ c ∈ diagonalCoords (pos p).1 (pos p).2, (l c).Prime := by
  classical
  have h2 : pos 2 = (1,0) := by decide +kernel
  have neq2 : p ≠ 2 := by rintro rfl; simp [h2] at hfar
  let d := diagonalCoords (pos p).1 (pos p).2
  let labels := d.image l
  have hinj : Function.Injective l := fun a b h => by simpa only [hpos] using congrArg pos h
  have count : (labels : Set ℕ).ncard = 4 := by
    simpa only [labels,Set.ncard_coe_finset,Finset.card_image_of_injective _ hinj] using card_diagonal (pos p).1 (pos p).2
  have sub : primeNeighborsSet p ⊆ (labels : Set ℕ) := by
    rintro m ⟨hm,hmp,hprime,hx,hy⟩
    have hm2 : m ≠ 2 := by
      rintro rfl
      rw [h2] at hx hy
      simp only [abs_le] at hx hy
      omega
    have hpar := spiral_checkerboard hp.pos
    have hmar := spiral_checkerboard hm
    have hpodd := hp.eq_two_or_odd.resolve_left neq2
    have hmodd := hprime.eq_two_or_odd.resolve_left hm2
    have diff : pos m ≠ pos p := by intro e; exact hmp (by simpa [hl m hm,hl p hp.pos] using congrArg l e)
    have diff' : (pos m).1 ≠ (pos p).1 ∨ (pos m).2 ≠ (pos p).2 := by simpa only [ne_eq,Prod.ext_iff,not_and_or] using diff
    have he : ((pos m).1+(pos m).2+1)%2 = ((pos p).1+(pos p).2+1)%2 := by rw [hpar,hmar]; omega
    exact Finset.mem_image.mpr ⟨pos m,mem_diagonal.mpr (diagonal_of_parity hx hy diff' he),hl m hm⟩
  change (primeNeighborsSet p).ncard = 4 ↔ _
  constructor
  · intro h c hc
    have e := Set.eq_of_subset_of_ncard_le sub (by omega : (labels : Set ℕ).ncard ≤ (primeNeighborsSet p).ncard)
    have hc' : l c ∈ primeNeighborsSet p := e ▸ (Finset.mem_image_of_mem l hc : l c ∈ labels)
    exact hc'.2.2.1
  · intro H
    suffices e : primeNeighborsSet p = (labels : Set ℕ) by rwa [e]
    apply Set.Subset.antisymm sub
    intro m hm
    obtain ⟨⟨u,v⟩,hc,rfl⟩ := Finset.mem_image.mp hm
    have hd := mem_diagonal.mp hc
    refine ⟨hpositive _,?_,H _ hc,?_,?_⟩
    · intro e; have eq := congrArg Prod.fst ((hpos (u,v)).symm.trans (congrArg pos e)); simp only at eq; omega
    · rw [hpos]; simp only [abs_le]; omega
    · rw [hpos]; simp only [abs_le]; omega
end OMA.S_oeis_a215470

namespace OMA.S_oeis_a215470

theorem primeNbrs_iff_labels {p : ℕ} (hp : p.Prime)
    (hr : 3 ≤ max (pos p).1.natAbs (pos p).2.natAbs) :
    primeNbrs p = 4 ↔ ∀ c ∈ diagonalCoords (pos p).1 (pos p).2, (label c.1 c.2).Prime :=
  four_iff_diagonal (fun c => label c.1 c.2) (fun c => pos_label c.1 c.2) (fun _ => label_pos)
    (fun c => label_pos_nat c.1 c.2) hp hr

private theorem right_formula (t y : ℤ) (ht : 0 ≤ t) (hlo : -t < y) (hhi : y ≤ t) :
    (4*t^2-3*t+1+y).toNat = label t y := by
  have h := label_right ht hlo hhi
  have h' : (label t y : ℤ) = 4*t^2-3*t+1+y := by rw [h]; ring
  rw [← h',Int.toNat_natCast]

theorem right_row_geometry (r : ℕ) (hr : 3 ≤ r) :
    let f (t y : ℤ) := (4*t^2-3*t+1+y).toNat
    (f r 1).Prime → (f ((r:ℤ)-1) 0).Prime → (f ((r:ℤ)-1) 2).Prime →
    (f ((r:ℤ)+1) 0).Prime → (f ((r:ℤ)+1) 2).Prime → primeNbrs (f r 1) = 4 := by
  dsimp only
  rw [right_formula (r:ℤ) 1 (by omega) (by omega) (by omega),
    right_formula ((r:ℤ)-1) 0 (by omega) (by omega) (by omega),
    right_formula ((r:ℤ)-1) 2 (by omega) (by omega) (by omega),
    right_formula ((r:ℤ)+1) 0 (by omega) (by omega) (by omega),
    right_formula ((r:ℤ)+1) 2 (by omega) (by omega) (by omega)]
  intro hp ha hb hc hd
  apply (primeNbrs_iff_labels hp (by rw [pos_label]; simpa using (le_trans hr (le_max_left r 1)))).mpr
  rw [pos_label]; simp [diagonalCoords,ha,hb,hc,hd]

end OMA.S_oeis_a215470

theorem OMA.solution : OMA.R_oeis_a215470_R1.H1 := by
  intro r hr
  exact OMA.S_oeis_a215470.right_row_geometry r hr
