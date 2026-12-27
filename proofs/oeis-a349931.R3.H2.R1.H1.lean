import OMAReductions.R_oeis_a349931_R3_H2_R1

-- Step oeis-a349931.R3.H2.R1.H1: hypothesis H1 of reduction oeis-a349931.R3.H2.R1
-- Credit: @chrisneeley

private lemma period2 (u : ℕ → ZMod 2)
    (hu : ∀ n, u (n + 4) = u (n + 2) + u n) (n : ℕ) : u (n + 6) = u n := by
  have h1 := hu (n + 2)
  have h2 := hu n
  have h0 : ∀ x : ZMod 2, x + x = 0 := by decide
  calc
    u (n + 6) = u (n + 4) + u (n + 2) := by simpa [Nat.add_assoc] using h1
    _ = (u (n + 2) + u n) + u (n + 2) := by rw [h2]
    _ = (u (n + 2) + u (n + 2)) + u n := by ring
    _ = u n := by rw [h0, zero_add]

private lemma wilf_weighted_succ_bin {R : Type*} [CommRing R] (f : R → R) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1 + 1), f (k : R) * (-1) ^ k * (Nat.stirlingSecond (n + 1) k : R)) =
    ∑ k ∈ Finset.range (n + 1), ((k : R) * f (k : R) - f ((k : R) + 1)) *
      (-1) ^ k * (Nat.stirlingSecond n k : R) := by
  let A (k : ℕ) : R :=
    f (k : R) * (-1) ^ k * ((k : R) * (Nat.stirlingSecond n k : R))
  let B (k : ℕ) : R :=
    f ((k : R) + 1) * (-1) ^ k * (Nat.stirlingSecond n k : R)
  have f₀ : A 0 = 0 := by simp [A]
  have f₁ : A (n + 1) = 0 := by
    simp [A, Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self n)]
  have shifted : (∑ k ∈ Finset.range (n + 1), A (k + 1)) =
      ∑ k ∈ Finset.range (n + 1), A k := by
    have s₁ := Finset.sum_range_succ' A (n + 1)
    have s₂ := Finset.sum_range_succ A (n + 1)
    rw [f₀, add_zero] at s₁
    rw [f₁, add_zero] at s₂
    exact s₁.symm.trans s₂
  calc
    (∑ k ∈ Finset.range (n + 1 + 1), f (k : R) * (-1) ^ k * (Nat.stirlingSecond (n + 1) k : R)) =
        ∑ k ∈ Finset.range (n + 1), (A (k + 1) - B k) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.stirlingSecond_succ_zero, Nat.cast_zero, mul_zero, add_zero]
      apply Finset.sum_congr rfl
      intro k _
      rw [Nat.stirlingSecond_succ_succ]
      simp only [A, B, Nat.cast_add, Nat.cast_one, Nat.cast_mul, pow_succ]
      ring
    _ = (∑ k ∈ Finset.range (n + 1), A k) -
        ∑ k ∈ Finset.range (n + 1), B k := by rw [Finset.sum_sub_distrib, shifted]
    _ = ∑ k ∈ Finset.range (n + 1), ((k : R) * f (k : R) - f ((k : R) + 1)) *
          (-1) ^ k * (Nat.stirlingSecond n k : R) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k _
      simp only [A, B]
      ring

private def System2 (a b : ℕ → ℕ → ℤ) : Prop :=
  ∀ n k,
    a (n + 1) k = b n k + (2 * (k : ℤ) - 1) * a n k - k * b n (k - 1) ∧
    b (n + 1) k = 2 * a n (k + 1) + (2 * (k : ℤ)) * b n k - (2 * (k : ℤ) + 1) * a n k

private def Good2 (x : ℕ → ℤ) : Prop :=
  ∃ a b, System2 a b ∧ ∀ n, a n 0 = x n

private def Gain2 (d e : ℕ) : Prop :=
  ∀ x, Good2 x → ∃ y, Good2 y ∧ ∀ n, x (n + d) - x n = 2 ^ e * y n

private lemma gain48 : Gain2 48 4 := by
  let lower (v : ℕ → ℕ → ℤ) : ℕ → ℕ → ℤ :=
    fun n k => v (n + 2) k + v (n + 1) k + v n k
  have lower_system {a b : ℕ → ℕ → ℤ} (h : System2 a b) :
      System2 (lower a) (lower b) := by
    intro n k
    obtain ⟨ha, hb⟩ := h n k
    obtain ⟨ia, ib⟩ := h (n + 1) k
    obtain ⟨ja, jb⟩ := h (n + 2) k
    simp only [lower, show n + 1 + 2 = n + 2 + 1 by omega]
    constructor
    · linear_combination ja + ia + ha
    · linear_combination jb + ib + hb
  have lower_congr {a b : ℕ → ℕ → ℤ} (h : System2 a b) (n k : ℕ) :
      ((lower a n k : ℤ) : ZMod 2) = k * (a n (k - 1) : ZMod 2) ∧
      ((lower b n k : ℤ) : ZMod 2) = k * (b n (k - 1) : ZMod 2) := by
    have ha (m j : ℕ) : (a (m + 1) j : ZMod 2) =
        (b m j : ZMod 2) + (a m j : ZMod 2) + j * (b m (j - 1) : ZMod 2) := by
      have h1 := congrArg (Int.cast (R := ZMod 2)) (h m j).1
      push_cast at h1
      have h2 : (2 : ZMod 2) = 0 := by decide
      have hsub : ∀ x y : ZMod 2, x - y = x + y := by decide
      simp only [h2, zero_mul, hsub, zero_add, one_mul] at h1
      exact h1
    have hb (m j : ℕ) : (b (m + 1) j : ZMod 2) = (a m j : ZMod 2) := by
      have h1 := congrArg (Int.cast (R := ZMod 2)) (h m j).2
      push_cast at h1
      have h2 : (2 : ZMod 2) = 0 := by decide
      have hsub : ∀ x y : ZMod 2, x - y = x + y := by decide
      simp only [h2, zero_mul, zero_add, one_mul, hsub] at h1
      exact h1
    have h0 : ∀ x : ZMod 2, x + x = 0 := by decide
    simp only [lower, Int.cast_add, show n + 2 = n + 1 + 1 by omega, ha, hb]
    constructor
    · calc
        ((a n k : ZMod 2) + ((b n k : ZMod 2) + (a n k : ZMod 2) + k * (b n (k - 1) : ZMod 2)) +
            k * (a n (k - 1) : ZMod 2)) +
          ((b n k : ZMod 2) + (a n k : ZMod 2) + k * (b n (k - 1) : ZMod 2)) + (a n k : ZMod 2)
          = ((a n k : ZMod 2) + (a n k : ZMod 2)) + ((a n k : ZMod 2) + (a n k : ZMod 2)) +
            ((b n k : ZMod 2) + (b n k : ZMod 2)) +
            (k * (b n (k - 1) : ZMod 2) + k * (b n (k - 1) : ZMod 2)) +
            k * (a n (k - 1) : ZMod 2) := by ring
        _ = k * (a n (k - 1) : ZMod 2) := by simp only [h0, zero_add]
    · calc
        ((b n k : ZMod 2) + (a n k : ZMod 2) + k * (b n (k - 1) : ZMod 2)) +
          (a n k : ZMod 2) + (b n k : ZMod 2)
          = ((a n k : ZMod 2) + (a n k : ZMod 2)) + ((b n k : ZMod 2) + (b n k : ZMod 2)) +
            k * (b n (k - 1) : ZMod 2) := by ring
        _ = k * (b n (k - 1) : ZMod 2) := by simp only [h0, zero_add]
  have double_congr {a b : ℕ → ℕ → ℤ} (h : System2 a b) (n k : ℕ) :
      (a (n + 4) k : ZMod 2) = (a (n + 2) k : ZMod 2) + (a n k : ZMod 2) ∧
      (b (n + 4) k : ZMod 2) = (b (n + 2) k : ZMod 2) + (b n k : ZMod 2) := by
    have hp : (k : ZMod 2) * ((k - 1 : ℕ) : ZMod 2) = 0 := by
      rcases k with _ | k
      · simp
      · rw [Nat.succ_sub_one]
        push_cast
        exact (by decide : ∀ t : ZMod 2, (t + 1) * t = 0) k
    obtain ⟨x, y⟩ := lower_congr (lower_system h) n k
    obtain ⟨x', y'⟩ := lower_congr h n (k - 1)
    rw [x', ← mul_assoc, hp, zero_mul] at x
    rw [y', ← mul_assoc, hp, zero_mul] at y
    have hsimp (v : ℕ → ℕ → ℤ) (hv : ((lower (lower v) n k : ℤ) : ZMod 2) = 0) :
        (v (n + 4) k : ZMod 2) = (v (n + 2) k : ZMod 2) + (v n k : ZMod 2) := by
      simp only [lower, Int.cast_add, Nat.add_assoc] at hv
      have h0 : ∀ t : ZMod 2, t + t = 0 := by decide
      have h2 : (v (n + 4) k : ZMod 2) + (v (n + 2) k : ZMod 2) + (v n k : ZMod 2) = 0 := by
        calc
          (v (n + 4) k : ZMod 2) + (v (n + 2) k : ZMod 2) + (v n k : ZMod 2)
            = ((v (n + 4) k : ZMod 2) + (v (n + 3) k : ZMod 2) + (v (n + 2) k : ZMod 2)) +
              ((v (n + 3) k : ZMod 2) + (v (n + 2) k : ZMod 2) + (v (n + 1) k : ZMod 2)) +
              ((v (n + 2) k : ZMod 2) + (v (n + 1) k : ZMod 2) + (v n k : ZMod 2)) -
              ((v (n + 3) k : ZMod 2) + (v (n + 3) k : ZMod 2)) -
              ((v (n + 2) k : ZMod 2) + (v (n + 2) k : ZMod 2)) -
              ((v (n + 1) k : ZMod 2) + (v (n + 1) k : ZMod 2)) := by ring
          _ = 0 := by rw [hv, h0, h0, h0]; simp
      calc
        (v (n + 4) k : ZMod 2)
          = ((v (n + 4) k : ZMod 2) + (v (n + 2) k : ZMod 2) + (v n k : ZMod 2)) +
            (v (n + 2) k : ZMod 2) + (v n k : ZMod 2) -
            ((v (n + 2) k : ZMod 2) + (v (n + 2) k : ZMod 2)) -
            ((v n k : ZMod 2) + (v n k : ZMod 2)) := by ring
        _ = (v (n + 2) k : ZMod 2) + (v n k : ZMod 2) := by rw [h2, h0, h0]; simp
    exact ⟨hsimp a x, hsimp b y⟩
  have gain6 : Gain2 6 1 := by
    intro x ⟨a, b, h, hx⟩
    let diff (v : ℕ → ℕ → ℤ) : ℕ → ℕ → ℤ := fun n k => (v (n + 6) k - v n k) / 2
    have inv (v : ℕ → ℕ → ℤ)
        (hv : ∀ n k, (v (n + 4) k : ZMod 2) = (v (n + 2) k : ZMod 2) + (v n k : ZMod 2))
        (n k : ℕ) : 2 * diff v n k = v (n + 6) k - v n k := by
      have he := period2 (fun i => (v i k : ZMod 2)) (fun i => hv i k) n
      have hdiv : ((2 : ℕ) : ℤ) ∣ v (n + 6) k - v n k := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
        exact he
      exact Int.mul_ediv_cancel' hdiv
    have ha := inv a (fun n k => (double_congr h n k).1)
    have hb := inv b (fun n k => (double_congr h n k).2)
    refine ⟨fun n => diff a n 0, ⟨diff a, diff b, ?_, fun _ => rfl⟩, ?_⟩
    · intro n k
      obtain ⟨ia, ib⟩ := h (n + 6) k
      obtain ⟨ja, jb⟩ := h n k
      have eq : n + 1 + 6 = n + 6 + 1 := by omega
      rw [← eq] at ia ib
      constructor
      · apply mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0)
        linear_combination ha (n + 1) k + ia - ja - hb n k - (2 * (k : ℤ) - 1) * ha n k + k * hb n (k - 1)
      · apply mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0)
        linear_combination hb (n + 1) k + ib - jb - 2 * ha n (k + 1) - (2 * (k : ℤ)) * hb n k + (2 * (k : ℤ) + 1) * ha n k
    · intro n
      rw [pow_one, ha, hx, hx]
  have gain_double {d e : ℕ} (h : Gain2 d (e + 1)) : Gain2 (d * 2) (e + 1 + 1) := by
    intro x hx
    obtain ⟨y, ⟨a, b, hab, hy⟩, ey⟩ := h x hx
    obtain ⟨z, ⟨u, v, huv, hz⟩, ez⟩ := h y ⟨a, b, hab, hy⟩
    let comb (s r : ℕ → ℕ → ℤ) : ℕ → ℕ → ℤ := fun n k => s n k + 2 ^ e * r n k
    refine ⟨fun n => y n + 2 ^ e * z n, ⟨comb a u, comb b v, ?_, ?_⟩, ?_⟩
    · intro n k
      obtain ⟨ha, hb⟩ := hab n k
      obtain ⟨hu, hv⟩ := huv n k
      constructor
      · simp only [comb]; linear_combination ha + 2 ^ e * hu
      · simp only [comb]; linear_combination hb + 2 ^ e * hv
    · intro n; simp only [comb, hy, hz]
    · intro n
      rw [show n + d * 2 = n + d + d by omega, pow_succ]
      linear_combination ey n + ey (n + d) + (2 : ℤ) ^ (e + 1) * ez n
  exact gain_double (gain_double (gain_double gain6))

private def states2 : ℕ → ℕ → ℤ × ℤ :=
  Nat.rec (fun k => (if k = 0 then 1 else 0, 0)) (fun _ u k =>
    let s := u k
    (s.2 + (2 * (k : ℤ) - 1) * s.1 - k * (u (k - 1)).2,
     2 * (u (k + 1)).1 + (2 * (k : ℤ)) * s.2 - (2 * (k : ℤ) + 1) * s.1))

private lemma good2_B :
    let B : ℕ → ℤ := fun m =>
      ∑ k ∈ Finset.range (m + 1), (-1 : ℤ) ^ k * (Nat.stirlingSecond m k : ℤ)
    Good2 B ∧ ∀ n, (states2 n 0).1 = B n := by
  intro B
  let fall : ℕ → ℤ → ℤ :=
    Nat.rec (fun _ => 1) (fun j f x => f x * (x - (j : ℤ)))
  have fall0 (x : ℤ) : fall 0 x = 1 := rfl
  have fallS (j : ℕ) (x : ℤ) : fall (j + 1) x = fall j x * (x - (j : ℤ)) := rfl
  have translated (j : ℕ) (x : ℤ) :
      fall (j + 1) (x + 1) = fall (j + 1) x + (j + 1 : ℤ) * fall j x := by
    induction j with
    | zero => simp [fall0, fallS]
    | succ j ih =>
      rw [fallS (j + 1) (x + 1), ih, fallS (j + 1) x, fallS j x]
      push_cast
      ring
  let moment (n j : ℕ) : ℤ :=
    ∑ k ∈ Finset.range (n + 1), fall j k * (-1) ^ k * (Nat.stirlingSecond n k : ℤ)
  have first_step (n : ℕ) : moment (n + 1) 0 = moment n 1 - moment n 0 := by
    unfold moment
    rw [wilf_weighted_succ_bin, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    simp [fall0, fallS]
    ring
  have moment_step (n j : ℕ) :
      moment (n + 1) (j + 1) = moment n (j + 2) + (j : ℤ) * moment n (j + 1) -
        (j + 1 : ℤ) * moment n j := by
    unfold moment
    rw [wilf_weighted_succ_bin, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [translated, show fall (j + 2) k = fall (j + 1) k * ((k : ℤ) - ((j + 1 : ℕ) : ℤ)) from rfl]
    push_cast
    ring
  have at_zero (j : ℕ) : moment 0 (j + 1) = 0 := by
    have h : fall (j + 1) 0 = 0 := by
      induction j with
      | zero => simp [fall0, fallS]
      | succ j ih => rw [fallS (j + 1) 0, ih, zero_mul]
    simp [moment, h]
  have normalized (n k : ℕ) :
      moment n (2 * k) = 2 ^ k * (states2 n k).1 ∧
      moment n (2 * k + 1) = 2 ^ k * (states2 n k).2 := by
    induction n generalizing k with
    | zero =>
      cases k with
      | zero =>
        simp [states2, at_zero, show moment 0 0 = 1 by simp [moment, fall0]]
      | succ k =>
        have hz : states2 0 (k + 1) = (0, 0) := rfl
        rw [hz]
        dsimp only
        simp only [mul_zero]
        have e1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
        exact ⟨by rw [e1]; exact at_zero (2 * k + 1), at_zero (2 * (k + 1))⟩
    | succ n ih =>
      have hst_succ (j : ℕ) : states2 (n + 1) j =
          ((states2 n j).2 + (2 * (j : ℤ) - 1) * (states2 n j).1 - j * (states2 n (j - 1)).2,
           2 * (states2 n (j + 1)).1 + (2 * (j : ℤ)) * (states2 n j).2 - (2 * (j : ℤ) + 1) * (states2 n j).1) := rfl
      have h1 : moment (n + 1) (2 * k) = 2 ^ k * (states2 (n + 1) k).1 := by
        cases k with
        | zero =>
          rw [hst_succ 0]
          dsimp only
          have h0 := ih 0
          simp only [Nat.mul_zero, zero_add, pow_zero, one_mul] at h0 ⊢
          rw [first_step, h0.1, h0.2]
          push_cast
          ring
        | succ k =>
          have hs := moment_step n (2 * k + 1)
          have e1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
          have e2 : (2 * k + 1) + 2 = 2 * (k + 1) + 1 := by omega
          rw [← e1, e2] at hs
          rw [hs, (ih (k + 1)).1, (ih (k + 1)).2, (ih k).2, hst_succ (k + 1)]
          dsimp only
          simp only [Nat.succ_sub_one, pow_succ]
          push_cast
          ring
      have h2 : moment (n + 1) (2 * k + 1) = 2 ^ k * (states2 (n + 1) k).2 := by
        have hs := moment_step n (2 * k)
        have e1 : 2 * k + 2 = 2 * (k + 1) := by omega
        rw [e1] at hs
        rw [hs, (ih (k + 1)).1, (ih k).2, (ih k).1, hst_succ k]
        dsimp only
        simp only [pow_succ]
        push_cast
        ring
      exact ⟨h1, h2⟩
  have hB (n : ℕ) : (states2 n 0).1 = B n := by
    have h := (normalized n 0).1
    simp only [Nat.mul_zero, pow_zero, one_mul] at h
    rw [← h]
    simp [moment, B, fall0]
  have hsys : System2 (fun n k => (states2 n k).1) (fun n k => (states2 n k).2) := by
    intro n k
    exact ⟨rfl, rfl⟩
  exact ⟨⟨_, _, hsys, hB⟩, hB⟩

private def step128 (u : List (ZMod 128 × ZMod 128)) : List (ZMod 128 × ZMod 128) :=
  (List.range u.length).map fun k =>
    let s := u.getD k (0, 0)
    let prev := if k = 0 then (0, 0) else u.getD (k - 1) (0, 0)
    let next := u.getD (k + 1) (0, 0)
    (s.2 + (2 * (k : ZMod 128) - 1) * s.1 - (k : ZMod 128) * prev.2,
     2 * next.1 + (2 * (k : ZMod 128)) * s.2 - (2 * (k : ZMod 128) + 1) * s.1)

private def init128 (N : ℕ) : List (ZMod 128 × ZMod 128) :=
  (List.range N).map fun k => (if k = 0 then 1 else 0, 0)

private lemma step128_length (u : List (ZMod 128 × ZMod 128)) : (step128 u).length = u.length := by
  simp [step128]

private lemma states2_mod128 (N n : ℕ) (k : ℕ) (h : n + k < N) :
    ((step128^[n] (init128 N)).getD k (0, 0)) =
      (((states2 n k).1 : ZMod 128), ((states2 n k).2 : ZMod 128)) := by
  induction n generalizing k with
  | zero =>
    simp only [Function.iterate_zero, id_eq, init128, states2]
    have hk : k < N := by omega
    rw [List.getD_eq_getElem _ _ (by simp [hk]), List.getElem_map, List.getElem_range]
    by_cases hk0 : k = 0 <;> simp [hk0]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have hlen : (step128^[n] (init128 N)).length = N := by
      clear ih h k
      induction n with
      | zero => simp [init128]
      | succ n ihn => rw [Function.iterate_succ_apply', step128_length, ihn]
    have hk : k < (step128 (step128^[n] (init128 N))).length := by
      rw [step128_length, hlen]; omega
    rw [List.getD_eq_getElem _ _ hk]
    simp only [step128, List.getElem_map, List.getElem_range]
    have h0 := ih k (by omega)
    have h1 := ih (k + 1) (by omega)
    rw [h0, h1]
    cases k with
    | zero =>
      simp [states2]
    | succ k =>
      have hp := ih k (by omega)
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one, hp, states2]
      push_cast
      rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private lemma B_mod128_vals :
    let u := step128^[14] (init128 76)
    let u26 := step128^[12] u
    let u50 := step128^[24] u26
    let u62 := step128^[12] u50
    let u74 := step128^[12] u62
    (u.getD 0 (0, 0)).1 = 96 ∧
    (u26.getD 0 (0, 0)).1 = 96 ∧
    (u50.getD 0 (0, 0)).1 = 64 ∧
    (u62.getD 0 (0, 0)).1 = 32 ∧
    (u74.getD 0 (0, 0)).1 = 32 := by
  decide +kernel

private lemma newton_interp (B : ℕ → ℤ) (s r t : ℕ) :
    B (r + s * t) = ∑ j ∈ Finset.range (t + 1),
      (t.choose j : ℤ) * ((fun f : ℕ → ℤ => fun i => f (i + s) - f i)^[j] B) r := by
  induction t generalizing B with
  | zero => simp
  | succ t ih =>
    let D : (ℕ → ℤ) → (ℕ → ℤ) := fun f i => f (i + s) - f i
    have h1 : B (r + s * (t + 1)) = B (r + s * t) + (D B) (r + s * t) := by
      simp [D, Nat.mul_succ, ← Nat.add_assoc]
    rw [h1, ih B, ih (D B)]
    rw [Finset.sum_range_succ' (f := fun j => ((t + 1).choose j : ℤ) * (D^[j] B) r)]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Function.iterate_zero, id_eq]
    have hsplit : (∑ j ∈ Finset.range (t + 1),
        ((t + 1).choose (j + 1) : ℤ) * (D^[j + 1] B) r) =
      (∑ j ∈ Finset.range (t + 1), (t.choose (j + 1) : ℤ) * (D^[j + 1] B) r) +
      (∑ j ∈ Finset.range (t + 1), (t.choose j : ℤ) * (D^[j + 1] B) r) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [Nat.choose_succ_succ, Nat.cast_add]
      ring
    rw [hsplit]
    have h2 : (∑ j ∈ Finset.range (t + 1), (t.choose j : ℤ) * (D^[j] (D B)) r) =
        ∑ j ∈ Finset.range (t + 1), (t.choose j : ℤ) * (D^[j + 1] B) r := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Function.iterate_succ_apply]
    have h3 : (∑ j ∈ Finset.range (t + 1), (t.choose j : ℤ) * (D^[j] B) r) =
        (∑ j ∈ Finset.range (t + 1), (t.choose (j + 1) : ℤ) * (D^[j + 1] B) r) + B r := by
      rw [Finset.sum_range_succ' (f := fun j => (t.choose j : ℤ) * (D^[j] B) r),
        Finset.sum_range_succ (f := fun j => (t.choose (j + 1) : ℤ) * (D^[j + 1] B) r)]
      simp [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self t)]
    rw [h2, h3]
    ring

theorem OMA.solution : OMA.R_oeis_a349931_R3_H2_R1.H1 := by
  dsimp only [OMA.R_oeis_a349931_R3_H2_R1.H1]
  let B : ℕ → ℤ := fun m =>
    ∑ k ∈ Finset.range (m + 1), (-1 : ℤ) ^ k * (Nat.stirlingSecond m k : ℤ)
  let D : (ℕ → ℤ) → (ℕ → ℤ) := fun f i => f (i + 48) - f i
  obtain ⟨hgoodB, hstB⟩ := good2_B
  change ∀ n, (states2 n 0).1 = B n at hstB
  have hdiv_all : ∀ j, ∃ y, Good2 y ∧ ∀ n, (D^[j] B) n = (2 : ℤ) ^ (4 * j) * y n := by
    intro j
    induction j with
    | zero => exact ⟨B, hgoodB, fun n => by simp⟩
    | succ j ih =>
      obtain ⟨y, hy, hey⟩ := ih
      obtain ⟨z, hz, hez⟩ := gain48 y hy
      refine ⟨z, hz, fun n => ?_⟩
      rw [Function.iterate_succ_apply']
      dsimp only [D]
      rw [hey (n + 48), hey n, ← mul_sub, hez n, ← mul_assoc, ← pow_add]
      ring_nf
  have hpart2 : ∀ j n : ℕ, (2 : ℤ) ^ (4 * j) ∣ (D^[j] B) n := by
    intro j n
    obtain ⟨y, _, hy⟩ := hdiv_all j
    exact ⟨y n, hy n⟩
  refine ⟨?_, hpart2⟩
  -- Part 1: m % 12 = 2 → B m = 0 → m = 2 ∨ m % 48 = 38
  have hvals := B_mod128_vals
  have h14 : (B 14 : ZMod 128) = 96 := by
    have h := congrArg Prod.fst (states2_mod128 76 14 0 (by omega)); dsimp only at h
    rw [← hstB 14, ← h]; exact hvals.1
  have h26 : (B 26 : ZMod 128) = 96 := by
    have h := congrArg Prod.fst (states2_mod128 76 26 0 (by omega)); dsimp only at h
    rw [← hstB 26, ← h]; simpa only [← Function.iterate_add_apply] using hvals.2.1
  have h50 : (B 50 : ZMod 128) = 64 := by
    have h := congrArg Prod.fst (states2_mod128 76 50 0 (by omega)); dsimp only at h
    rw [← hstB 50, ← h]; simpa only [← Function.iterate_add_apply] using hvals.2.2.1
  have h62 : (B 62 : ZMod 128) = 32 := by
    have h := congrArg Prod.fst (states2_mod128 76 62 0 (by omega)); dsimp only at h
    rw [← hstB 62, ← h]; simpa only [← Function.iterate_add_apply] using hvals.2.2.2.1
  have h74 : (B 74 : ZMod 128) = 32 := by
    have h := congrArg Prod.fst (states2_mod128 76 74 0 (by omega)); dsimp only at h
    rw [← hstB 74, ← h]; simpa only [← Function.iterate_add_apply] using hvals.2.2.2.2
  have hmod64 (r : ℕ) (h1 : (B r : ZMod 128) = 96) (h2 : (B (r + 48) : ZMod 128) = 32) (t : ℕ) :
      B (r + 48 * t) ≠ 0 := by
    intro h0
    have hint := newton_interp B 48 r t
    have h64 : ((64 : ℕ) : ℤ) ∣ B (r + 48 * t) - B r := by
      rw [hint]
      cases t with
      | zero => simp
      | succ t =>
        rw [Finset.sum_range_succ' (f := fun j => ((t + 1).choose j : ℤ) * (D^[j] B) r)]
        simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Function.iterate_zero, id_eq,
          add_sub_cancel_right]
        refine Finset.dvd_sum fun j _ => ?_
        cases j with
        | zero =>
          simp only [Function.iterate_one, D]
          have hd : ((64 : ℕ) : ℤ) ∣ B (r + 48) - B r := by
            have h128 : ((B (r + 48) - B r : ℤ) : ZMod 128) = 64 := by
              push_cast; rw [h2, h1]; decide
            have h128' : ((128 : ℕ) : ℤ) ∣ B (r + 48) - B r - 64 := by
              rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, h128]; decide
            obtain ⟨q, hq⟩ := h128'
            exact ⟨2 * q + 1, by omega⟩
          exact dvd_mul_of_dvd_right hd _
        | succ j =>
          have hd := hpart2 (j + 2) r
          have hpow : ((64 : ℕ) : ℤ) ∣ (2 : ℤ) ^ (4 * (j + 2)) := by
            have : (64 : ℤ) = 2 ^ 6 := by norm_num
            rw [Nat.cast_ofNat, this]
            exact pow_dvd_pow 2 (by omega)
          exact dvd_mul_of_dvd_right (hpow.trans hd) _
    rw [h0, zero_sub, dvd_neg] at h64
    have h128' : ((128 : ℕ) : ℤ) ∣ B r - 96 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, h1]; decide
    obtain ⟨q1, hq1⟩ := h64
    obtain ⟨q2, hq2⟩ := h128'
    omega
  intro m hm hBz
  have hcases : m % 48 = 2 ∨ m % 48 = 14 ∨ m % 48 = 26 ∨ m % 48 = 38 := by omega
  rcases hcases with h2 | h14' | h26' | h38
  · left
    by_contra hne
    let t := m / 48
    have ht : 0 < t := by dsimp [t]; omega
    have hm_eq : m = 2 + 48 * t := by dsimp [t]; omega
    rw [hm_eq] at hBz
    have hB2 : B 2 = 0 := by
      simp [B, Finset.sum_range_succ, Nat.stirlingSecond]
    -- Write t = 2^e * u with Odd u
    let e := padicValNat 2 t
    have he_dvd : 2 ^ e ∣ t := pow_padicValNat_dvd
    obtain ⟨u, hu⟩ := he_dvd
    have hu_odd : Odd u := by
      by_contra heven
      rw [Nat.not_odd_iff_even] at heven
      obtain ⟨v, hv⟩ := heven
      have h2e1 : 2 ^ (e + 1) ∣ t := ⟨v, by rw [hu, hv, pow_succ]; ring⟩
      have hle := padicValNat_dvd_iff_le (Nat.ne_of_gt ht) |>.mp h2e1
      omega
    have hB50 : ∃ q : ℤ, B 50 = 64 * (2 * q + 1) := by
      have h128' : ((128 : ℕ) : ℤ) ∣ B 50 - 64 := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, h50]; decide
      obtain ⟨q, hq⟩ := h128'
      exact ⟨q, by omega⟩
    have htail : (2 : ℤ) ^ (e + 7) ∣ B (2 + 48 * t) - (t : ℤ) * B 50 := by
      rw [newton_interp B 48 2 t]
      cases ht_eq : t with
      | zero => omega
      | succ t' =>
        rw [Finset.sum_range_succ' (f := fun j => ((t' + 1).choose j : ℤ) * (D^[j] B) 2)]
        simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Function.iterate_zero, id_eq, hB2,
          add_zero]
        rw [Finset.sum_range_succ' (f := fun j => ((t' + 1).choose (j + 1) : ℤ) * (D^[j + 1] B) 2)]
        simp only [Nat.zero_add, Nat.choose_one_right, Function.iterate_one, D, hB2, sub_zero,
          show 2 + 48 = 50 from rfl, add_sub_cancel_right]
        refine Finset.dvd_sum fun j _ => ?_
        -- Need 2^(e+7) ∣ ((t'+1).choose (j+2) : ℤ) * (D^[j+2] B) 2
        have habs : (j + 2) * (t' + 1).choose (j + 2) = (t' + 1) * t'.choose (j + 1) := by
          have := Nat.add_one_mul_choose_eq t' (j + 1)
          linarith
        have hj_pos : j + 2 ≠ 0 := by omega
        let a := padicValNat 2 (j + 2)
        have ha_dvd : 2 ^ a ∣ j + 2 := pow_padicValNat_dvd
        obtain ⟨b, hb⟩ := ha_dvd
        have hb_odd : Odd b := by
          by_contra heven
          rw [Nat.not_odd_iff_even] at heven
          obtain ⟨v, hv⟩ := heven
          have h2a1 : 2 ^ (a + 1) ∣ j + 2 := ⟨v, by rw [hb, hv, pow_succ]; ring⟩
          have hle := padicValNat_dvd_iff_le hj_pos |>.mp h2a1
          omega
        have ha_le : a + 7 ≤ 4 * (j + 2) := by
          have h2a : 2 ^ a ≤ j + 2 := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
          have hlt : j + 2 < 2 ^ (j + 2) := Nat.lt_two_pow_self
          have : a < j + 2 := by
            by_contra hge
            have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : j + 2 ≤ a)
            omega
          omega
        have hmul_dvd : (2 : ℤ) ^ (e + 4 * (j + 2)) ∣
            ((j + 2 : ℕ) : ℤ) * (((t' + 1).choose (j + 2) : ℤ) * (D^[j + 2] B) 2) := by
          have heq : ((j + 2 : ℕ) : ℤ) * (((t' + 1).choose (j + 2) : ℤ) * (D^[j + 2] B) 2) =
              ((t' + 1 : ℕ) : ℤ) * ((t'.choose (j + 1) : ℤ) * (D^[j + 2] B) 2) := by
            have hcast : ((j + 2 : ℕ) : ℤ) * ((t' + 1).choose (j + 2) : ℤ) =
                ((t' + 1 : ℕ) : ℤ) * (t'.choose (j + 1) : ℤ) := by exact_mod_cast habs
            calc
              _ = (((j + 2 : ℕ) : ℤ) * ((t' + 1).choose (j + 2) : ℤ)) * (D^[j + 2] B) 2 := by ring
              _ = (((t' + 1 : ℕ) : ℤ) * (t'.choose (j + 1) : ℤ)) * (D^[j + 2] B) 2 := by rw [hcast]
              _ = _ := by ring
          rw [heq, pow_add]
          have hd1 : (2 : ℤ) ^ e ∣ ((t' + 1 : ℕ) : ℤ) := by exact_mod_cast (⟨u, ht_eq ▸ hu⟩ : 2 ^ e ∣ t' + 1)
          have hd2 : (2 : ℤ) ^ (4 * (j + 2)) ∣ (t'.choose (j + 1) : ℤ) * (D^[j + 2] B) 2 :=
            dvd_mul_of_dvd_right (hpart2 (j + 2) 2) _
          exact mul_dvd_mul hd1 hd2
        have hmul_dvd2 : (2 : ℤ) ^ (e + 7 + a) ∣
            ((2 : ℤ) ^ a * (b : ℤ)) * (((t' + 1).choose (j + 2) : ℤ) * (D^[j + 2] B) 2) := by
          have hjb : ((j + 2 : ℕ) : ℤ) = (2 : ℤ) ^ a * (b : ℤ) := by exact_mod_cast hb
          rw [← hjb]
          exact (pow_dvd_pow 2 (by omega)).trans hmul_dvd
        have hcancel : (2 : ℤ) ^ (e + 7) ∣ (b : ℤ) * (((t' + 1).choose (j + 2) : ℤ) * (D^[j + 2] B) 2) := by
          rw [pow_add] at hmul_dvd2
          have hne2 : (2 : ℤ) ^ a ≠ 0 := by positivity
          obtain ⟨w, hw⟩ := hmul_dvd2
          refine ⟨w, ?_⟩
          apply mul_left_cancel₀ hne2
          linear_combination hw
        have hcop : IsCoprime ((2 : ℤ) ^ (e + 7)) (b : ℤ) := by
          have hcop2 : IsCoprime (2 : ℤ) (b : ℤ) := by
            obtain ⟨r, hr⟩ := hb_odd
            exact ⟨-r, 1, by push_cast [hr]; ring⟩
          exact hcop2.pow_left
        exact hcop.dvd_of_dvd_mul_left hcancel
    change B (2 + 48 * t) = 0 at hBz
    rw [hBz, zero_sub, dvd_neg] at htail
    obtain ⟨q, hq⟩ := hB50
    obtain ⟨w, hw⟩ := htail
    have htu : (t : ℤ) = (2 : ℤ) ^ e * (u : ℤ) := by exact_mod_cast hu
    rw [htu, hq] at hw
    have hpow7 : (2 : ℤ) ^ (e + 7) = (2 : ℤ) ^ e * 64 * 2 := by rw [pow_add]; ring
    rw [hpow7] at hw
    have hne : (2 : ℤ) ^ e * 64 ≠ 0 := by positivity
    have hodd_eq : (u : ℤ) * (2 * q + 1) = 2 * w := by
      apply mul_left_cancel₀ hne
      linear_combination hw
    obtain ⟨r, hr⟩ := hu_odd
    have hu_cast : (u : ℤ) = 2 * (r : ℤ) + 1 := by exact_mod_cast hr
    have hodd_eq' : 2 * (2 * (r : ℤ) * q + (r : ℤ) + q) + 1 = 2 * w := by
      rw [hu_cast] at hodd_eq
      linear_combination hodd_eq
    omega
  · exfalso
    have hm_eq : m = 14 + 48 * (m / 48) := by omega
    rw [hm_eq] at hBz
    exact hmod64 14 h14 h62 (m / 48) hBz
  · exfalso
    have hm_eq : m = 26 + 48 * (m / 48) := by omega
    rw [hm_eq] at hBz
    exact hmod64 26 h26 h74 (m / 48) hBz
  · exact Or.inr h38
