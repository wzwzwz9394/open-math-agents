import OMAReductions.R_Gilbreath_gilbreath_conjecture_R2
import Mathlib

namespace OMA_Gilbreath_R2_H1

private def step (f : ℕ → ℕ) : ℕ → ℕ :=
  fun j => Int.natAbs ((f (j + 1) : ℤ) - f j)

private def val (a : ℕ → ℕ) (i j : ℕ) : ℕ :=
  step^[i] a j

private lemma val_zero (a : ℕ → ℕ) (j : ℕ) : val a 0 j = a j := rfl

private lemma val_succ (a : ℕ → ℕ) (i j : ℕ) :
    val a (i + 1) j = Int.natAbs ((val a i (j + 1) : ℤ) - val a i j) := by
  simp only [val, Function.iterate_succ_apply', step]

private abbrev iabs (x : ℤ) : ℤ := max x (-x)

private lemma val_le_triangle {a : ℕ → ℕ} {i₀ j₀ k B : ℕ}
    (h : ∀ t < k, val a i₀ (j₀ + t) ≤ B) :
    ∀ s t, s + t < k → val a (i₀ + s) (j₀ + t) ≤ B := by
  intro s
  induction s with
  | zero =>
    intro t ht
    simpa using h t (by omega)
  | succ s ih =>
    intro t ht
    rw [show i₀ + (s + 1) = (i₀ + s) + 1 by omega, val_succ]
    have h1 : val a (i₀ + s) (j₀ + t) ≤ B := ih t (by omega)
    have h2 : val a (i₀ + s) (j₀ + t + 1) ≤ B := by
      simpa only [show j₀ + t + 1 = j₀ + (t + 1) by omega] using ih (t + 1) (by omega)
    omega

private lemma val_two_triangle {a : ℕ → ℕ} {i₀ j₀ k d : ℕ}
    (h : ∀ t < k, val a i₀ (j₀ + t) = 0 ∨ val a i₀ (j₀ + t) = d) :
    ∀ s t, s + t < k → val a (i₀ + s) (j₀ + t) = 0 ∨ val a (i₀ + s) (j₀ + t) = d := by
  intro s
  induction s with
  | zero =>
    intro t ht
    simpa using h t (by omega)
  | succ s ih =>
    intro t ht
    rw [show i₀ + (s + 1) = (i₀ + s) + 1 by omega, val_succ]
    have h1 := ih t (by omega)
    have h2 : val a (i₀ + s) (j₀ + t + 1) = 0 ∨ val a (i₀ + s) (j₀ + t + 1) = d := by
      simpa only [show j₀ + t + 1 = j₀ + (t + 1) by omega] using ih (t + 1) (by omega)
    omega

private lemma val_zero_triangle {a : ℕ → ℕ} {i₀ j₀ k : ℕ}
    (h : ∀ t < k, val a i₀ (j₀ + t) = 0) :
    ∀ s t, s + t < k → val a (i₀ + s) (j₀ + t) = 0 := by
  intro s t hst
  have := val_le_triangle (B := 0) (fun u hu => Nat.le_of_eq (h u hu)) s t hst
  omega

private lemma parent_unbounded {a : ℕ → ℕ} {i j k d : ℕ} (hd : 1 ≤ d)
    (h2 : ∀ t < k, val a (i + 1) (j + t) = 0 ∨ val a (i + 1) (j + t) = d)
    (hatt : ∃ t < k, val a (i + 1) (j + t) = d) :
    ((∀ t < k + 1, val a i (j + t) = 0 ∨ val a i (j + t) = d) ∧
      ∃ t < k + 1, val a i (j + t) = d) ∨
    (∃ t < k + 1, d < val a i (j + t)) := by
  by_cases hgt : ∃ t < k + 1, d < val a i (j + t)
  · exact Or.inr hgt
  · push Not at hgt
    obtain ⟨t₀, ht₀_lt, ht₀_eq⟩ := hatt
    rw [val_succ] at ht₀_eq
    have hle0 : val a i (j + t₀) ≤ d := hgt t₀ (by omega)
    have hle1 : val a i (j + t₀ + 1) ≤ d := by
      simpa only [show j + t₀ + 1 = j + (t₀ + 1) by omega] using hgt (t₀ + 1) (by omega)
    have ht₀_val : val a i (j + t₀) = 0 ∨ val a i (j + t₀) = d := by omega
    have hatt_par : ∃ t < k + 1, val a i (j + t) = d := by
      by_cases h0 : val a i (j + t₀) = d
      · exact ⟨t₀, by omega, h0⟩
      · exact ⟨t₀ + 1, by omega, by
          have : val a i (j + t₀ + 1) = d := by omega
          simpa only [show j + t₀ + 1 = j + (t₀ + 1) by omega] using this⟩
    have hright : ∀ r, t₀ + r < k + 1 →
        val a i (j + (t₀ + r)) = 0 ∨ val a i (j + (t₀ + r)) = d := by
      intro r
      induction r with
      | zero => intro _; simpa using ht₀_val
      | succ r ih =>
        intro hr
        have hprev := ih (by omega)
        have hstep := h2 (t₀ + r) (by omega)
        rw [val_succ] at hstep
        have hle_next : val a i (j + (t₀ + r) + 1) ≤ d := by
          simpa only [show j + (t₀ + r) + 1 = j + (t₀ + (r + 1)) by omega] using hgt (t₀ + (r + 1)) hr
        have : val a i (j + (t₀ + r) + 1) = 0 ∨ val a i (j + (t₀ + r) + 1) = d := by omega
        simpa only [show j + (t₀ + r) + 1 = j + (t₀ + (r + 1)) by omega] using this
    have hleft : ∀ r, r ≤ t₀ →
        val a i (j + (t₀ - r)) = 0 ∨ val a i (j + (t₀ - r)) = d := by
      intro r
      induction r with
      | zero => intro _; simpa using ht₀_val
      | succ r ih =>
        intro hr
        have hnext := ih (by omega)
        have hstep := h2 (t₀ - (r + 1)) (by omega)
        rw [val_succ] at hstep
        have hle_cur : val a i (j + (t₀ - (r + 1))) ≤ d := hgt (t₀ - (r + 1)) (by omega)
        have hidx : j + (t₀ - (r + 1)) + 1 = j + (t₀ - r) := by omega
        rw [hidx] at hstep
        omega
    refine Or.inl ⟨fun t ht => ?_, hatt_par⟩
    by_cases hle : t₀ ≤ t
    · simpa only [show t₀ + (t - t₀) = t by omega] using hright (t - t₀) (by omega)
    · simpa only [show t₀ - (t₀ - t) = t by omega] using hleft (t₀ - t) (by omega)

private lemma parent_bounded {a : ℕ → ℕ} {i j k d : ℕ} (hd : 1 ≤ d)
    (hlt : ∀ t < k + 1, val a i (j + t) < 2 * d)
    (h2 : ∀ t < k, val a (i + 1) (j + t) = 0 ∨ val a (i + 1) (j + t) = d)
    (hatt : ∃ t < k, val a (i + 1) (j + t) = d) :
    ((∀ t < k + 1, val a i (j + t) = 0 ∨ val a i (j + t) = d) ∧
      ∃ t < k + 1, val a i (j + t) = d) ∨
    (∃ r : ℕ, 0 < r ∧ r < d ∧
      (∀ t < k + 1, val a i (j + t) = r ∨ val a i (j + t) = r + d) ∧
      (∃ t < k + 1, val a i (j + t) = r + d)) := by
  let r : ℕ := val a i j % d
  have hr_lt : r < d := Nat.mod_lt _ (by omega)
  have hmod : ∀ t < k + 1, val a i (j + t) % d = r := by
    intro t
    induction t with
    | zero => intro _; simp [r]
    | succ t ih =>
      intro ht
      have hprev := ih (by omega)
      have hstep := h2 t (by omega)
      rw [val_succ] at hstep
      have hidx : j + t + 1 = j + (t + 1) := by omega
      rw [hidx] at hstep
      have hrel : val a i (j + (t + 1)) = val a i (j + t) ∨
          val a i (j + (t + 1)) = val a i (j + t) + d ∨
          val a i (j + t) = val a i (j + (t + 1)) + d := by omega
      rcases hrel with h | h | h
      · rw [h, hprev]
      · rw [h, Nat.add_mod_right, hprev]
      · rw [← hprev, h, Nat.add_mod_right]
  have hall : ∀ t < k + 1, val a i (j + t) = r ∨ val a i (j + t) = r + d := by
    intro t ht
    have hm := hmod t ht
    have hb := hlt t ht
    have hdiv := Nat.div_add_mod (val a i (j + t)) d
    have hq : val a i (j + t) / d = 0 ∨ val a i (j + t) / d = 1 := by
      have h2q : val a i (j + t) / d < 2 := Nat.div_lt_of_lt_mul (by linarith [hb])
      generalize val a i (j + t) / d = q at h2q ⊢
      omega
    rcases hq with hq0 | hq1
    · rw [hq0, mul_zero, zero_add] at hdiv; omega
    · rw [hq1, mul_one] at hdiv; omega
  obtain ⟨t₀, ht₀_lt, ht₀_eq⟩ := hatt
  rw [val_succ] at ht₀_eq
  have ha0 := hall t₀ (by omega)
  have ha1 : val a i (j + t₀ + 1) = r ∨ val a i (j + t₀ + 1) = r + d := by
    simpa only [show j + t₀ + 1 = j + (t₀ + 1) by omega] using hall (t₀ + 1) (by omega)
  have hatt_rd : ∃ t < k + 1, val a i (j + t) = r + d := by
    by_cases h0 : val a i (j + t₀) = r + d
    · exact ⟨t₀, by omega, h0⟩
    · exact ⟨t₀ + 1, by omega, by
        have : val a i (j + t₀ + 1) = r + d := by omega
        simpa only [show j + t₀ + 1 = j + (t₀ + 1) by omega] using this⟩
  by_cases hr0 : r = 0
  · refine Or.inl ⟨fun t ht => ?_, ?_⟩
    · have := hall t ht; omega
    · obtain ⟨t, ht, heq⟩ := hatt_rd
      exact ⟨t, ht, by omega⟩
  · exact Or.inr ⟨r, by omega, hr_lt, hall, hatt_rd⟩

private lemma parent_subblock_attains {L N : ℕ} {a : ℕ → ℕ}
    (hno0 : ∀ i j, i + L ≤ N → 1 ≤ j → j + L ≤ N - i + 1 → ∃ t < L, val a i (j + t) ≠ 0)
    {i j k r d s : ℕ}
    (h1 : 1 ≤ j) (hN : i + j + k ≤ N)
    (hs : s + (L + 1) ≤ k + 1)
    (hall : ∀ t < k + 1, val a i (j + t) = r ∨ val a i (j + t) = r + d) :
    ∃ u < L + 1, val a i (j + s + u) = r + d := by
  by_contra hnone
  push Not at hnone
  have hconst : ∀ u < L + 1, val a i (j + s + u) = r := by
    intro u hu
    have hmem := hall (s + u) (by omega)
    have hne := hnone u hu
    rw [show j + (s + u) = j + s + u by omega] at hmem
    omega
  obtain ⟨u, hu, hnz⟩ := hno0 (i + 1) (j + s) (by omega) (by omega) (by omega)
  rw [val_succ] at hnz
  have hA := hconst u (by omega)
  have hB : val a i (j + s + u + 1) = r := by
    simpa only [show j + s + u + 1 = j + s + (u + 1) by omega] using hconst (u + 1) (by omega)
  omega

/-- Coarse monotonicity (inductive form, Lemma 5.1 with horizontal coordinates scaled by 2). -/
private lemma coarse_mono_ind {M L N : ℕ} {a : ℕ → ℕ}
    (hL : 1 ≤ L)
    (ha_bd : ∀ n, 1 ≤ n → n ≤ N → a n ≤ 2 ^ M)
    (hno0 : ∀ i j, i + L ≤ N → 1 ≤ j → j + L ≤ N - i + 1 → ∃ t < L, val a i (j + t) ≠ 0) :
    ∀ i j k d i' j',
      1 ≤ d → 1 ≤ k → k ≤ L →
      1 ≤ j → i + j + k - 1 ≤ N →
      (∀ t < k, val a i (j + t) = 0 ∨ val a i (j + t) = d) →
      (∃ t < k, val a i (j + t) = d) →
      i' ≤ i → 1 ≤ j' → i' + j' ≤ N →
      ∃ j'', 1 ≤ j'' ∧ i' + j'' ≤ N ∧ d ≤ val a i' j'' ∧
        iabs (2 * (j'' : ℤ) - 2 * (j' : ℤ)) ≤
          max (iabs (2 * (j' : ℤ) + (i' : ℤ) - (2 * (j : ℤ) + (i : ℤ) + (k : ℤ) - 1))
            - ((i : ℤ) - (i' : ℤ)) - ((k : ℤ) - 1)) 0
          + (((2 ^ M : ℕ) : ℤ) - (d : ℤ) + 1) * (2 * (L : ℤ) + 1) := by
  have hval_bd : ∀ i j, 1 ≤ j → i + j ≤ N → val a i j ≤ 2 ^ M := by
    intro i j hj hN
    have h0 : ∀ t < N, val a 0 (1 + t) ≤ 2 ^ M := by
      intro t ht
      rw [val_zero]
      exact ha_bd (1 + t) (by omega) (by omega)
    simpa only [Nat.zero_add, show 1 + (j - 1) = j by omega] using
      val_le_triangle h0 i (j - 1) (by omega)
  intro i
  induction i with
  | zero =>
    intro j k d i' j' hd hk1 hkL hj hN h2 hatt hi' hj' hN'
    have hi0 : i' = 0 := by omega
    subst hi0
    obtain ⟨t, ht_lt, ht_eq⟩ := hatt
    have hd_le : d ≤ 2 ^ M := ht_eq ▸ hval_bd 0 (j + t) (by omega) (by omega)
    refine ⟨j + t, by omega, by omega, by omega, ?_⟩
    have hprod : 2 * (L : ℤ) + 1 ≤ (((2 ^ M : ℕ) : ℤ) - (d : ℤ) + 1) * (2 * (L : ℤ) + 1) := by
      have : (1 : ℤ) ≤ ((2 ^ M : ℕ) : ℤ) - (d : ℤ) + 1 := by omega
      nlinarith
    dsimp only [iabs] at *
    omega
  | succ i ih =>
    intro j k d i' j' hd hk1 hkL hj hN h2 hatt hi' hj' hN'
    obtain ⟨t₀, ht₀_lt, ht₀_eq⟩ := hatt
    have hd_le : d ≤ 2 ^ M := ht₀_eq ▸ hval_bd (i + 1) (j + t₀) (by omega) (by omega)
    by_cases heq : i' = i + 1
    · subst heq
      refine ⟨j + t₀, by omega, by omega, by omega, ?_⟩
      have hprod : 2 * (L : ℤ) + 1 ≤ (((2 ^ M : ℕ) : ℤ) - (d : ℤ) + 1) * (2 * (L : ℤ) + 1) := by
        have : (1 : ℤ) ≤ ((2 ^ M : ℕ) : ℤ) - (d : ℤ) + 1 := by omega
        nlinarith
      dsimp only [iabs] at *
      omega
    · have hi'_le : i' ≤ i := by omega
      rcases parent_unbounded hd h2 ⟨t₀, ht₀_lt, ht₀_eq⟩ with ⟨hpar2, hpar_att⟩ | ⟨t, ht_lt, hd'⟩
      · by_cases hk_lt : k < L
        · obtain ⟨j'', hj'', hN'', hd'', hdist⟩ :=
            ih j (k + 1) d i' j' hd (by omega) (by omega) hj (by omega) hpar2 hpar_att hi'_le hj' hN'
          refine ⟨j'', hj'', hN'', hd'', ?_⟩
          dsimp only [iabs] at hdist ⊢
          push_cast at hdist ⊢
          omega
        · have hk_eq : k = L := by omega
          by_cases hL1 : L = 1
          · have hk1' : k = 1 := by omega
            have ht0 : t₀ = 0 := by omega
            subst ht0
            obtain ⟨u1, hu1, hnz1⟩ := hno0 i j (by omega) hj (by omega)
            obtain ⟨u2, hu2, hnz2⟩ := hno0 i (j + 1) (by omega) (by omega) (by omega)
            have hu1' : u1 = 0 := by omega
            have hu2' : u2 = 0 := by omega
            subst hu1'; subst hu2'
            have hv1 := hpar2 0 (by omega)
            have hv2 := hpar2 1 (by omega)
            rw [val_succ] at ht₀_eq
            simp only [Nat.add_zero] at hv1 hv2 hnz1 hnz2 ht₀_eq
            omega
          · have hL2 : 2 ≤ L := by omega
            have hatt_L : ∃ t < L, val a i (j + t) = d := by
              obtain ⟨u, hu, hnz⟩ := hno0 i j (by omega) hj (by omega)
              have := hpar2 u (by omega)
              exact ⟨u, hu, by omega⟩
            have hatt_R : ∃ t < L, val a i ((j + 1) + t) = d := by
              obtain ⟨u, hu, hnz⟩ := hno0 i (j + 1) (by omega) (by omega) (by omega)
              have hmem := hpar2 (u + 1) (by omega)
              rw [show j + (u + 1) = (j + 1) + u by omega] at hmem
              exact ⟨u, hu, by omega⟩
            have h2_L : ∀ t < L, val a i (j + t) = 0 ∨ val a i (j + t) = d :=
              fun t ht => hpar2 t (by omega)
            have h2_R : ∀ t < L, val a i ((j + 1) + t) = 0 ∨ val a i ((j + 1) + t) = d := by
              intro t ht
              simpa only [show j + (t + 1) = (j + 1) + t by omega] using hpar2 (t + 1) (by omega)
            by_cases hside : 2 * (j' : ℤ) + (i' : ℤ) ≤ 2 * (j : ℤ) + ((i + 1 : ℕ) : ℤ) + (k : ℤ) - 1
            · obtain ⟨j'', hj'', hN'', hd'', hdist⟩ :=
                ih j L d i' j' hd hL le_rfl hj (by omega) h2_L hatt_L hi'_le hj' hN'
              refine ⟨j'', hj'', hN'', hd'', ?_⟩
              dsimp only [iabs] at hdist ⊢
              push_cast at hdist hside ⊢
              omega
            · obtain ⟨j'', hj'', hN'', hd'', hdist⟩ :=
                ih (j + 1) L d i' j' hd hL le_rfl (by omega) (by omega) h2_R hatt_R hi'_le hj' hN'
              refine ⟨j'', hj'', hN'', hd'', ?_⟩
              dsimp only [iabs] at hdist ⊢
              push_cast at hdist hside ⊢
              omega
      · set d' : ℕ := val a i (j + t)
        have hd'_gt : d + 1 ≤ d' := by omega
        obtain ⟨j'', hj'', hN'', hd'', hdist⟩ :=
          ih (j + t) 1 d' i' j' (by omega) le_rfl hL (by omega) (by omega)
            (fun u hu => Or.inr (by rw [show u = 0 by omega, Nat.add_zero]))
            ⟨0, by omega, by simp [d']⟩ hi'_le hj' hN'
        refine ⟨j'', hj'', hN'', by omega, ?_⟩
        have hdrop : (((2 ^ M : ℕ) : ℤ) - (d' : ℤ) + 1) * (2 * (L : ℤ) + 1) + (2 * (L : ℤ) + 1) ≤
            (((2 ^ M : ℕ) : ℤ) - (d : ℤ) + 1) * (2 * (L : ℤ) + 1) := by
          have : (d : ℤ) + 1 ≤ (d' : ℤ) := by omega
          nlinarith
        dsimp only [iabs] at hdist ⊢
        push_cast at hdist hdrop ⊢
        omega

/-- Coarse monotonicity inside a backwards light cone (Lemma 5.2). -/
private lemma coarse_mono {M L N : ℕ} {a : ℕ → ℕ}
    (hM : 1 ≤ M) (hL : 1 ≤ L)
    (ha_bd : ∀ n, 1 ≤ n → n ≤ N → a n ≤ 2 ^ M)
    (hno0 : ∀ i j, i + L ≤ N → 1 ≤ j → j + L ≤ N - i + 1 → ∃ t < L, val a i (j + t) ≠ 0)
    {i j i' j' : ℕ}
    (hj : 1 ≤ j) (hN : i + j ≤ N) (hpos : 1 ≤ val a i j)
    (hi' : i' ≤ i) (hj' : j ≤ j') (hr' : i' + j' ≤ i + j) :
    ∃ j'', 1 ≤ j'' ∧ i' + j'' ≤ N ∧ val a i j ≤ val a i' j'' ∧
      j' ≤ j'' + L * 2 ^ M + 2 ^ (M - 1) ∧
      j'' ≤ j' + L * 2 ^ M + 2 ^ (M - 1) := by
  obtain ⟨j'', hj'', hN'', hd'', hdist⟩ :=
    coarse_mono_ind hL ha_bd hno0 i j 1 (val a i j) i' j' hpos le_rfl hL hj (by omega)
      (fun t ht => Or.inr (by rw [show t = 0 by omega, Nat.add_zero]))
      ⟨0, by omega, by simp⟩ hi' (by omega) (by omega)
  have hbound : (((2 ^ M : ℕ) : ℤ) - (val a i j : ℤ) + 1) * (2 * (L : ℤ) + 1) ≤
      ((2 ^ M : ℕ) : ℤ) * (2 * (L : ℤ) + 1) := by
    have : (1 : ℤ) ≤ (val a i j : ℤ) := by omega
    nlinarith
  have hrhs : ((2 ^ M : ℕ) : ℤ) * (2 * (L : ℤ) + 1) =
      2 * (((L * 2 ^ M : ℕ) : ℤ) + ((2 ^ (M - 1) : ℕ) : ℤ)) := by
    push_cast
    have hpow : (2 : ℤ) * (2 : ℤ) ^ (M - 1) = (2 : ℤ) ^ M := by
      rw [← pow_succ', show M - 1 + 1 = M by omega]
    linear_combination -hpow
  dsimp only [iabs] at hdist
  exact ⟨j'', hj'', hN'', hd'', by omega, by omega⟩

/-- Maximal `{0, d}`-valued block inside the triangle `T_*`. -/
private def IsGood (a : ℕ → ℕ) (i_top j_L j_R d_star D i j k d : ℕ) : Prop :=
  d_star ≤ d ∧ d ≤ D ∧
  1 ≤ k ∧ i_top ≤ i ∧ j_L ≤ j ∧ i + j + k - 1 ≤ j_R ∧
  (∀ t < k, val a i (j + t) = 0 ∨ val a i (j + t) = d) ∧
  (∃ t < k, val a i (j + t) = d) ∧
  (j_L < j → val a i (j - 1) ≠ 0 ∧ val a i (j - 1) ≠ d) ∧
  (i + j + k ≤ j_R → val a i (j + k) ≠ 0 ∧ val a i (j + k) ≠ d)

private lemma extend_left {a : ℕ → ℕ} {i_top j_L j_R i d : ℕ} :
    ∀ dist j k,
      dist = j - j_L →
      1 ≤ k → i_top ≤ i → j_L ≤ j → i + j + k - 1 ≤ j_R →
      (∀ t < k, val a i (j + t) = 0 ∨ val a i (j + t) = d) →
      (∃ t < k, val a i (j + t) = d) →
      ∃ j' k', j' ≤ j ∧ j + k = j' + k' ∧
        1 ≤ k' ∧ j_L ≤ j' ∧ i + j' + k' - 1 ≤ j_R ∧
        (∀ t < k', val a i (j' + t) = 0 ∨ val a i (j' + t) = d) ∧
        (∃ t < k', val a i (j' + t) = d) ∧
        (j_L < j' → val a i (j' - 1) ≠ 0 ∧ val a i (j' - 1) ≠ d) := by
  intro dist
  induction dist with
  | zero =>
    intro j k hdist hk1 hi hj hR h2 hatt
    exact ⟨j, k, le_rfl, rfl, hk1, hj, hR, h2, hatt, fun hlt => by omega⟩
  | succ dist ih =>
    intro j k hdist hk1 hi hj hR h2 hatt
    by_cases hext : val a i (j - 1) = 0 ∨ val a i (j - 1) = d
    · have h2' : ∀ t < k + 1, val a i ((j - 1) + t) = 0 ∨ val a i ((j - 1) + t) = d := by
        intro t ht
        cases t with
        | zero => simpa using hext
        | succ t =>
          simpa only [show (j - 1) + (t + 1) = j + t by omega] using h2 t (by omega)
      have hatt' : ∃ t < k + 1, val a i ((j - 1) + t) = d := by
        obtain ⟨t, ht, htd⟩ := hatt
        exact ⟨t + 1, by omega, by simpa only [show (j - 1) + (t + 1) = j + t by omega] using htd⟩
      obtain ⟨j', k', hj'le, heq, hk'1, hj'L, hR', h2'', hatt'', hmax⟩ :=
        ih (j - 1) (k + 1) (by omega) (by omega) hi (by omega) (by omega) h2' hatt'
      exact ⟨j', k', by omega, by omega, hk'1, hj'L, hR', h2'', hatt'', hmax⟩
    · push Not at hext
      exact ⟨j, k, le_rfl, rfl, hk1, hj, hR, h2, hatt, fun _ => hext⟩

private lemma extend_right {a : ℕ → ℕ} {i_top j_L j_R i j d : ℕ} :
    ∀ dist k,
      dist = j_R - (i + j + k - 1) →
      1 ≤ k → i_top ≤ i → j_L ≤ j → i + j + k - 1 ≤ j_R →
      (∀ t < k, val a i (j + t) = 0 ∨ val a i (j + t) = d) →
      (∃ t < k, val a i (j + t) = d) →
      ∃ k', k ≤ k' ∧ i + j + k' - 1 ≤ j_R ∧
        (∀ t < k', val a i (j + t) = 0 ∨ val a i (j + t) = d) ∧
        (∃ t < k', val a i (j + t) = d) ∧
        (i + j + k' ≤ j_R → val a i (j + k') ≠ 0 ∧ val a i (j + k') ≠ d) := by
  intro dist
  induction dist with
  | zero =>
    intro k hdist hk1 hi hj hR h2 hatt
    exact ⟨k, le_rfl, hR, h2, hatt, fun hlt => by omega⟩
  | succ dist ih =>
    intro k hdist hk1 hi hj hR h2 hatt
    by_cases hext : val a i (j + k) = 0 ∨ val a i (j + k) = d
    · have h2' : ∀ t < k + 1, val a i (j + t) = 0 ∨ val a i (j + t) = d := by
        intro t ht
        by_cases hlt : t < k
        · exact h2 t hlt
        · have ht_eq : t = k := by omega
          subst ht_eq; exact hext
      have hatt' : ∃ t < k + 1, val a i (j + t) = d := by
        obtain ⟨t, ht, htd⟩ := hatt
        exact ⟨t, by omega, htd⟩
      obtain ⟨k', hk'le, hR', h2'', hatt'', hmax⟩ :=
        ih (k + 1) (by omega) (by omega) hi hj (by omega) h2' hatt'
      exact ⟨k', by omega, hR', h2'', hatt'', hmax⟩
    · push Not at hext
      exact ⟨k, le_rfl, hR, h2, hatt, fun _ => hext⟩

private lemma extend_to_good {a : ℕ → ℕ} {i_top j_L j_R d_star D i j k d : ℕ}
    (hd1 : d_star ≤ d) (hd2 : d ≤ D)
    (hk1 : 1 ≤ k) (hi : i_top ≤ i) (hj : j_L ≤ j) (hR : i + j + k - 1 ≤ j_R)
    (h2 : ∀ t < k, val a i (j + t) = 0 ∨ val a i (j + t) = d)
    (hatt : ∃ t < k, val a i (j + t) = d) :
    ∃ j' k', j' ≤ j ∧ j + k ≤ j' + k' ∧ IsGood a i_top j_L j_R d_star D i j' k' d := by
  obtain ⟨j', k₁, hj'le, heq1, hk₁1, hj'L, hR1, h2_1, hatt_1, hmaxL⟩ :=
    extend_left (j - j_L) j k rfl hk1 hi hj hR h2 hatt
  obtain ⟨k', hk'le, hR2, h2_2, hatt_2, hmaxR⟩ :=
    extend_right (j_R - (i + j' + k₁ - 1)) k₁ rfl hk₁1 hi hj'L hR1 h2_1 hatt_1
  exact ⟨j', k', hj'le, by omega, hd1, hd2, by omega, hi, hj'L, hR2, h2_2, hatt_2, hmaxL, hmaxR⟩

/-- Lemma 5.5(iii): every descendant of a good block of length `≥ L` is good. -/
private lemma good_child {L N : ℕ} {a : ℕ → ℕ}
    (hno0 : ∀ i j, i + L ≤ N → 1 ≤ j → j + L ≤ N - i + 1 → ∃ t < L, val a i (j + t) ≠ 0)
    {i_top j_L j_R d_star D i j k d : ℕ}
    (hjL1 : 1 ≤ j_L) (hjRN : j_R ≤ N) (hD_lt : D < 2 * d_star)
    (hT_bd : ∀ i' j', i_top ≤ i' → j_L ≤ j' → i' + j' ≤ j_R → val a i' j' ≤ D)
    (hgood : IsGood a i_top j_L j_R d_star D i j k d) (hk : L + 1 ≤ k) :
    IsGood a i_top j_L j_R d_star D (i + 1) j (k - 1) d := by
  rcases hgood with ⟨hd1, hd2, hk1, hi, hj, hR, h2, hatt, hmaxL, hmaxR⟩
  have h2_ch : ∀ t < k - 1, val a (i + 1) (j + t) = 0 ∨ val a (i + 1) (j + t) = d := by
    intro t ht
    simpa only [show i + 1 = i + 1 from rfl] using val_two_triangle h2 1 t (by omega)
  have hatt_ch : ∃ t < k - 1, val a (i + 1) (j + t) = d := by
    obtain ⟨t, ht, hnz⟩ := hno0 (i + 1) j (by omega) (by omega) (by omega)
    have hmem := h2_ch t (by omega)
    exact ⟨t, by omega, by omega⟩
  have hmaxL' : j_L < j → val a (i + 1) (j - 1) ≠ 0 ∧ val a (i + 1) (j - 1) ≠ d := by
    intro hlt
    have hbd := hT_bd i (j - 1) hi (by omega) (by omega)
    have hprev := hmaxL hlt
    have hj0 := h2 0 (by omega)
    simp only [Nat.add_zero] at hj0
    rw [val_succ, show j - 1 + 1 = j by omega]
    omega
  have hmaxR' : (i + 1) + j + (k - 1) ≤ j_R →
      val a (i + 1) (j + (k - 1)) ≠ 0 ∧ val a (i + 1) (j + (k - 1)) ≠ d := by
    intro hlt
    have hbd := hT_bd i (j + k) hi (by omega) (by omega)
    have hprev := hmaxR (by omega)
    have hjk := h2 (k - 1) (by omega)
    rw [val_succ, show j + (k - 1) + 1 = j + k by omega]
    omega
  exact ⟨hd1, hd2, by omega, by omega, hj, by omega, h2_ch, hatt_ch, hmaxL', hmaxR'⟩

private lemma good_descendant {L N : ℕ} {a : ℕ → ℕ}
    (hno0 : ∀ i j, i + L ≤ N → 1 ≤ j → j + L ≤ N - i + 1 → ∃ t < L, val a i (j + t) ≠ 0)
    {i_top j_L j_R d_star D i j k d : ℕ}
    (hjL1 : 1 ≤ j_L) (hjRN : j_R ≤ N) (hD_lt : D < 2 * d_star)
    (hT_bd : ∀ i' j', i_top ≤ i' → j_L ≤ j' → i' + j' ≤ j_R → val a i' j' ≤ D)
    (hgood : IsGood a i_top j_L j_R d_star D i j k d) :
    ∀ s, L + s ≤ k → IsGood a i_top j_L j_R d_star D (i + s) j (k - s) d := by
  intro s
  induction s with
  | zero => intro _; simpa using hgood
  | succ s ih =>
    intro hs
    have hprev := ih (by omega)
    have hch := good_child hno0 hjL1 hjRN hD_lt hT_bd hprev (by omega)
    simpa only [show i + s + 1 = i + (s + 1) by omega, show k - s - 1 = k - (s + 1) by omega] using hch

private lemma exists_last_good_anc (P : ℕ → Prop) [DecidablePred P] {n : ℕ}
    (h0 : P 0) (hn : ¬ P n) : ∃ t < n, P t ∧ ¬ P (t + 1) := by
  induction n with
  | zero => exact False.elim (hn h0)
  | succ n ih =>
    by_cases hp : P n
    · exact ⟨n, by omega, hp, hn⟩
    · obtain ⟨t, ht, h1, h2⟩ := ih hp
      exact ⟨t, by omega, h1, h2⟩

/-- Lemma 5.7 (left side): strict coarse upwards monotonicity to the left of `∇^I`. -/
private lemma strict_up_left {L N : ℕ} {a : ℕ → ℕ}
    (hL : 1 ≤ L)
    (hno0 : ∀ i j, i + L ≤ N → 1 ≤ j → j + L ≤ N - i + 1 → ∃ t < L, val a i (j + t) ≠ 0)
    {i_top j_L j_R d_star D i_I j_I k_I d_I i_p j_p : ℕ}
    (hjL1 : 1 ≤ j_L) (hjRN : j_R ≤ N) (hd_pos : 1 ≤ d_star) (hD_lt : D < 2 * d_star)
    (hT_bd : ∀ i' j', i_top ≤ i' → j_L ≤ j' → i' + j' ≤ j_R → val a i' j' ≤ D)
    (hI : IsGood a i_top j_L j_R d_star D i_I j_I k_I d_I)
    (hj_pL : j_L ≤ j_p) (hp_R : i_p + j_p ≤ j_R)
    (hd_p : d_star ≤ val a i_p j_p)
    (hgap : j_p < j_I)
    (hi_lo : i_I + (j_I - j_p) + L ≤ i_p)
    (hi_hi : i_p + L ≤ i_I + k_I) :
    ∃ i' j', i_p - (j_I - j_p) - L ≤ i' ∧ i' < i_p ∧
      j_p ≤ j' ∧ j' ≤ j_p + L ∧
      i_top ≤ i' ∧ j_L ≤ j' ∧ i' + j' ≤ j_R ∧
      val a i_p j_p < val a i' j' := by
  classical
  have ⟨hI_d1, hI_d2, hI_k1, hI_top, hI_L, hI_R, _, _, _, _⟩ := hI
  set d : ℕ := val a i_p j_p
  set g : ℕ := j_I - j_p
  have hg_pos : 1 ≤ g := by omega
  let P : ℕ → Prop := fun t => ∀ u < t + 1, val a (i_p - t) (j_p + u) = 0 ∨ val a (i_p - t) (j_p + u) = d
  have hP0 : P 0 := by
    intro u hu
    have hu0 : u = 0 := by omega
    subst hu0
    exact Or.inr (by simp [d])
  have hP_fail : ¬ P (g + L) := by
    intro hP
    set i' : ℕ := i_p - (g + L)
    have hI' := good_descendant hno0 hjL1 hjRN hD_lt hT_bd hI (i' - i_I) (by omega)
    have hi'_eq : i_I + (i' - i_I) = i' := by omega
    rw [hi'_eq] at hI'
    rcases hI' with ⟨_, _, _, _, _, hI'_R, hI'_2, _, hI'_maxL, _⟩
    obtain ⟨u, hu_lt, hnz⟩ := hno0 i' j_I (by omega) (by omega) (by omega)
    have hm1 : val a i' (j_I + u) = 0 ∨ val a i' (j_I + u) = d_I := hI'_2 u (by omega)
    have hm2 : val a i' (j_I + u) = 0 ∨ val a i' (j_I + u) = d := by
      simpa only [show j_p + (g + u) = j_I + u by omega] using hP (g + u) (by omega)
    have hd_eq : d = d_I := by omega
    have hleft_val : val a i' (j_I - 1) = 0 ∨ val a i' (j_I - 1) = d := by
      simpa only [show j_p + (g - 1) = j_I - 1 by omega] using hP (g - 1) (by omega)
    have hbad := hI'_maxL (by omega)
    omega
  obtain ⟨t, ht_lt, hPt, hPt1⟩ := exists_last_good_anc P hP0 hP_fail
  set i_cur : ℕ := i_p - t
  set i_par : ℕ := i_p - (t + 1)
  have hi_succ : i_par + 1 = i_cur := by omega
  have hcur_att : ∃ u < t + 1, val a i_cur (j_p + u) = d := by
    by_contra hnone
    push Not at hnone
    have hall0 : ∀ u < t + 1, val a i_cur (j_p + u) = 0 := fun u hu =>
      (hPt u hu).resolve_right (hnone u hu)
    have h0 := val_zero_triangle hall0 t 0 (by omega)
    rw [show i_cur + t = i_p by omega, Nat.add_zero] at h0
    omega
  have hpar_lt : ∀ u < t + 2, val a i_par (j_p + u) < 2 * d := by
    intro u hu
    have hbd := hT_bd i_par (j_p + u) (by omega) (by omega) (by omega)
    omega
  have h2_cur : ∀ u < t + 1, val a (i_par + 1) (j_p + u) = 0 ∨ val a (i_par + 1) (j_p + u) = d := by
    rw [hi_succ]; exact hPt
  have hatt_cur : ∃ u < t + 1, val a (i_par + 1) (j_p + u) = d := by
    rw [hi_succ]; exact hcur_att
  rcases parent_bounded (by omega : 1 ≤ d) hpar_lt h2_cur hatt_cur with
    ⟨hpar2, _⟩ | ⟨r, hr_pos, hr_lt, hpar_r, hpar_att⟩
  · exact False.elim (hPt1 hpar2)
  · by_cases hshort : t + 2 ≤ L + 1
    · obtain ⟨u, hu_lt, hu_eq⟩ := hpar_att
      exact ⟨i_par, j_p + u, by omega, by omega, by omega, by omega,
        by omega, by omega, by omega, by omega⟩
    · obtain ⟨u, hu_lt, hu_eq⟩ :=
        parent_subblock_attains hno0 (i := i_par) (j := j_p) (k := t + 1) (r := r) (d := d) (s := 0)
          (by omega) (by omega) (by omega) hpar_r
      simp only [Nat.add_zero] at hu_eq
      exact ⟨i_par, j_p + u, by omega, by omega, by omega, by omega,
        by omega, by omega, by omega, by omega⟩

/-- Lemma 5.7 (right side): strict coarse upwards monotonicity to the right of `∇^I`. -/
private lemma strict_up_right {L N : ℕ} {a : ℕ → ℕ}
    (hL : 1 ≤ L)
    (hno0 : ∀ i j, i + L ≤ N → 1 ≤ j → j + L ≤ N - i + 1 → ∃ t < L, val a i (j + t) ≠ 0)
    {i_top j_L j_R d_star D i_I j_I k_I d_I i_p j_p : ℕ}
    (hjL1 : 1 ≤ j_L) (hjRN : j_R ≤ N) (hd_pos : 1 ≤ d_star) (hD_lt : D < 2 * d_star)
    (hT_bd : ∀ i' j', i_top ≤ i' → j_L ≤ j' → i' + j' ≤ j_R → val a i' j' ≤ D)
    (hI : IsGood a i_top j_L j_R d_star D i_I j_I k_I d_I)
    (hj_pL : j_L ≤ j_p) (hp_R : i_p + j_p ≤ j_R)
    (hd_p : d_star ≤ val a i_p j_p)
    (hgap : i_I + j_I + k_I - 1 < i_p + j_p)
    (hi_lo : i_I + ((i_p + j_p) - (i_I + j_I + k_I - 1)) + L ≤ i_p)
    (hi_hi : i_p + L ≤ i_I + k_I) :
    ∃ i' j', i_p - ((i_p + j_p) - (i_I + j_I + k_I - 1)) - L ≤ i' ∧ i' < i_p ∧
      i_p + j_p - L ≤ i' + j' ∧ i' + j' ≤ i_p + j_p ∧
      i_top ≤ i' ∧ j_L ≤ j' ∧ i' + j' ≤ j_R ∧
      val a i_p j_p < val a i' j' := by
  classical
  have ⟨hI_d1, hI_d2, hI_k1, hI_top, hI_L, hI_R, _, _, _, _⟩ := hI
  set d : ℕ := val a i_p j_p
  set g : ℕ := (i_p + j_p) - (i_I + j_I + k_I - 1)
  have hg_pos : 1 ≤ g := by omega
  let P : ℕ → Prop := fun t => ∀ u < t + 1, val a (i_p - t) (j_p + u) = 0 ∨ val a (i_p - t) (j_p + u) = d
  have hP0 : P 0 := by
    intro u hu
    have hu0 : u = 0 := by omega
    subst hu0
    exact Or.inr (by simp [d])
  have hP_fail : ¬ P (g + L) := by
    intro hP
    set i' : ℕ := i_p - (g + L)
    set k' : ℕ := k_I - (i' - i_I)
    have hI' := good_descendant hno0 hjL1 hjRN hD_lt hT_bd hI (i' - i_I) (by omega)
    have hi'_eq : i_I + (i' - i_I) = i' := by omega
    rw [hi'_eq] at hI'
    rcases hI' with ⟨_, _, _, _, _, _, hI'_2, _, _, hI'_maxR⟩
    have hright_edge : j_I + k' = j_p + L + 1 := by omega
    obtain ⟨u, hu_lt, hnz⟩ := hno0 i' (j_p + 1) (by omega) (by omega) (by omega)
    have hm1 : val a i' (j_p + 1 + u) = 0 ∨ val a i' (j_p + 1 + u) = d_I := by
      simpa only [show j_I + (k' - L + u) = j_p + 1 + u by omega] using hI'_2 (k' - L + u) (by omega)
    have hm2 : val a i' (j_p + 1 + u) = 0 ∨ val a i' (j_p + 1 + u) = d := by
      simpa only [show j_p + (1 + u) = j_p + 1 + u by omega] using hP (1 + u) (by omega)
    have hd_eq : d = d_I := by omega
    have hright_val : val a i' (j_I + k') = 0 ∨ val a i' (j_I + k') = d := by
      simpa only [show j_p + (L + 1) = j_I + k' by omega] using hP (L + 1) (by omega)
    have hbad := hI'_maxR (by omega)
    change val a i' (j_I + k') ≠ 0 ∧ val a i' (j_I + k') ≠ d_I at hbad
    omega
  obtain ⟨t, ht_lt, hPt, hPt1⟩ := exists_last_good_anc P hP0 hP_fail
  set i_cur : ℕ := i_p - t
  set i_par : ℕ := i_p - (t + 1)
  have hi_succ : i_par + 1 = i_cur := by omega
  have hcur_att : ∃ u < t + 1, val a i_cur (j_p + u) = d := by
    by_contra hnone
    push Not at hnone
    have hall0 : ∀ u < t + 1, val a i_cur (j_p + u) = 0 := fun u hu =>
      (hPt u hu).resolve_right (hnone u hu)
    have h0 := val_zero_triangle hall0 t 0 (by omega)
    rw [show i_cur + t = i_p by omega, Nat.add_zero] at h0
    omega
  have hpar_lt : ∀ u < t + 2, val a i_par (j_p + u) < 2 * d := by
    intro u hu
    have hbd := hT_bd i_par (j_p + u) (by omega) (by omega) (by omega)
    omega
  have h2_cur : ∀ u < t + 1, val a (i_par + 1) (j_p + u) = 0 ∨ val a (i_par + 1) (j_p + u) = d := by
    rw [hi_succ]; exact hPt
  have hatt_cur : ∃ u < t + 1, val a (i_par + 1) (j_p + u) = d := by
    rw [hi_succ]; exact hcur_att
  rcases parent_bounded (by omega : 1 ≤ d) hpar_lt h2_cur hatt_cur with
    ⟨hpar2, _⟩ | ⟨r, hr_pos, hr_lt, hpar_r, hpar_att⟩
  · exact False.elim (hPt1 hpar2)
  · by_cases hshort : t + 2 ≤ L + 1
    · obtain ⟨u, hu_lt, hu_eq⟩ := hpar_att
      exact ⟨i_par, j_p + u, by omega, by omega, by omega, by omega,
        by omega, by omega, by omega, by omega⟩
    · obtain ⟨u, hu_lt, hu_eq⟩ :=
        parent_subblock_attains hno0 (i := i_par) (j := j_p) (k := t + 1) (r := r) (d := d)
          (s := t + 1 - L) (by omega) (by omega) (by omega) hpar_r
      exact ⟨i_par, j_p + (t + 1 - L) + u, by omega, by omega, by omega, by omega,
        by omega, by omega, by omega, by omega⟩

/-- Lemma 5.8: every good block of length `> 100 * (L * 4^M)` spans nearly the entire row of `T_*`. -/
private lemma good_small_or_huge {M L N m : ℕ} {a : ℕ → ℕ}
    (hM : 1 ≤ M) (hL : 1 ≤ L) (hm1 : 1 ≤ m) (hmM : m ≤ M)
    (ha_bd : ∀ n, 1 ≤ n → n ≤ N → a n ≤ 2 ^ M)
    (hno0 : ∀ i j, i + L ≤ N → 1 ≤ j → j + L ≤ N - i + 1 → ∃ t < L, val a i (j + t) ≠ 0)
    {i_top i_bot j_L d_star i_I j_I k_I d_I : ℕ}
    (hjL1 : 1 ≤ j_L) (hbotN : i_bot + j_L ≤ N)
    (hd_lo : 2 ^ (M - m) < d_star)
    (hbot_val : val a i_bot j_L = d_star)
    (hT_bd : ∀ i' j', i_top ≤ i' → j_L ≤ j' → i' + j' ≤ i_bot + j_L → val a i' j' ≤ 2 ^ (M - m + 1))
    (hI : IsGood a i_top j_L (i_bot + j_L) d_star (2 ^ (M - m + 1)) i_I j_I k_I d_I)
    (hbig : 100 * (L * 4 ^ M) < k_I) :
    j_I ≤ j_L + 5 * (L * 2 ^ M) ∧ i_bot + j_L ≤ i_I + j_I + k_I - 1 + 5 * (L * 2 ^ M) := by
  obtain ⟨W, hW_def⟩ : ∃ W : ℕ, W = L * 2 ^ M := ⟨L * 2 ^ M, rfl⟩
  obtain ⟨W4, hW4_def⟩ : ∃ W4 : ℕ, W4 = L * 4 ^ M := ⟨L * 4 ^ M, rfl⟩
  rw [← hW4_def] at hbig
  rw [← hW_def]
  have h2m_pos : 1 ≤ 2 ^ (M - m) := Nat.one_le_pow _ _ (by omega)
  have h2M_pos : 2 ≤ 2 ^ M := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ M := Nat.pow_le_pow_right (by omega) hM
  have h2M_half : 2 * 2 ^ (M - 1) = 2 ^ M := by
    rw [← pow_succ', show M - 1 + 1 = M by omega]
  have h2Mm_le : 2 ^ (M - m) ≤ 2 ^ (M - 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have h4M_eq : 2 ^ M * 2 ^ M = 4 ^ M := by
    rw [← mul_pow]; norm_num
  have h2M_le_4M : 2 ^ M ≤ 4 ^ M := Nat.pow_le_pow_left (by omega) M
  have h1_le_4M : 1 ≤ 4 ^ M := Nat.one_le_pow _ _ (by omega)
  have h2h_pos : 1 ≤ 2 ^ (M - 1) := Nat.one_le_pow _ _ (by omega)
  have hL_le_W : L ≤ W := hW_def ▸ Nat.le_mul_of_pos_right L (by omega)
  have h2h_lt_W : 2 ^ (M - 1) < W := by
    have : 2 ^ M ≤ W := hW_def ▸ Nat.le_mul_of_pos_left (2 ^ M) hL
    omega
  have hD_lt : 2 ^ (M - m + 1) < 2 * d_star := by
    rw [pow_succ]; omega
  have hstep_drop_bd : 2 ^ (M - m) * (6 * W) + 6 * W + L ≤ 100 * W4 := by
    have h1 : 2 ^ (M - m) * (6 * W) ≤ 3 * W4 := by
      have : 2 ^ (M - m) * (6 * W) ≤ 2 ^ (M - 1) * (6 * W) :=
        Nat.mul_le_mul_right _ h2Mm_le
      have hmul : 2 ^ (M - 1) * (6 * W) = 3 * (L * (2 * 2 ^ (M - 1) * 2 ^ M)) := by
        rw [hW_def]; ring
      rw [hmul, h2M_half, h4M_eq, ← hW4_def] at this
      exact this
    have h2 : W ≤ W4 := by rw [hW_def, hW4_def]; exact Nat.mul_le_mul_left L h2M_le_4M
    have h3 : L ≤ W4 := hW4_def ▸ Nat.le_mul_of_pos_right L h1_le_4M
    omega
  have hL_gap_bd : 2 ^ (M - m) * L < 2 * W - 2 ^ (M - 1) := by
    have h1 : 2 ^ (M - m) * L ≤ 2 ^ (M - 1) * L := Nat.mul_le_mul_right L h2Mm_le
    have h2 : 2 ^ (M - 1) ≤ 2 ^ (M - 1) * L := Nat.le_mul_of_pos_right _ hL
    have h3 : 2 * W = 4 * (2 ^ (M - 1) * L) := by
      rw [hW_def, ← h2M_half]; ring
    omega
  have ⟨hI_d1, hI_d2, hI_k1, hI_top, hI_L, hI_R, _, _, _, _⟩ := hI
  constructor
  · by_contra hbadL
    push Not at hbadL
    obtain ⟨i₀, hi₀_def⟩ : ∃ x : ℕ, x = i_I + k_I - L := ⟨_, rfl⟩
    obtain ⟨j_mid, hjmid_def⟩ : ∃ x : ℕ, x = j_I - 3 * W := ⟨_, rfl⟩
    have hcm := coarse_mono hM hL ha_bd hno0 hjL1 hbotN (by omega : 1 ≤ val a i_bot j_L)
      (i' := i₀) (j' := j_mid) (by omega) (by omega) (by omega)
    obtain ⟨j₀, hj₀1, hj₀N, hd₀, hdist₀_lo, hdist₀_hi⟩ := hcm
    rw [← hW_def] at hdist₀_lo hdist₀_hi
    rw [hbot_val] at hd₀
    have hj₀_lo : j_I - 4 * W - 2 ^ (M - 1) ≤ j₀ := by omega
    have hj₀_hi : j₀ ≤ j_I - 2 * W + 2 ^ (M - 1) := by omega
    have hchain : ∀ s, s ≤ 2 ^ (M - m) →
        ∃ i_s j_s,
          i₀ - s * (6 * W) ≤ i_s ∧ i_s ≤ i₀ ∧
          j₀ ≤ j_s ∧ j_s ≤ j₀ + s * L ∧
          j_L ≤ j_s ∧ i_s + j_s ≤ i_bot + j_L ∧
          d_star + s ≤ val a i_s j_s := by
      intro s
      induction s with
      | zero =>
        intro _
        exact ⟨i₀, j₀, by omega, le_rfl, le_rfl, by omega, by omega, by omega, by omega⟩
      | succ s ih =>
        intro hs
        obtain ⟨i_s, j_s, hi_lo_s, hi_hi_s, hj_lo_s, hj_hi_s, hj_L_s, hR_s, hd_s⟩ := ih (by omega)
        clear ih
        have hgap_pos : j_s < j_I := by
          have : s * L ≤ 2 ^ (M - m) * L := Nat.mul_le_mul_right L (by omega)
          omega
        have hgap_ub : j_I - j_s ≤ 4 * W + 2 ^ (M - 1) := by omega
        have hi_drop_s : s * (6 * W) + (j_I - j_s) + L + L ≤ k_I := by
          have hmul : s * (6 * W) ≤ 2 ^ (M - m) * (6 * W) :=
            Nat.mul_le_mul_right _ (by omega)
          omega
        have hi_lo_arg : i_I + (j_I - j_s) + L ≤ i_s := by omega
        have hi_hi_arg : i_s + L ≤ i_I + k_I := by omega
        obtain ⟨i', j', hi'_lo, hi'_lt, hj'_lo, hj'_hi, hi'_top, hj'_L, hR', hd'⟩ :=
          strict_up_left hL hno0 hjL1 hbotN (by omega) hD_lt hT_bd hI hj_L_s hR_s (by omega)
            hgap_pos hi_lo_arg hi_hi_arg
        have hstep_gap : (j_I - j_s) + L ≤ 6 * W := by omega
        have hsucc_mul : (s + 1) * (6 * W) = s * (6 * W) + 6 * W := by ring
        have hsucc_L : (s + 1) * L = s * L + L := by ring
        exact ⟨i', j', by omega, by omega, by omega, by omega, hj'_L, hR', by omega⟩
    obtain ⟨i_f, j_f, hi_lo_f, _, _, _, hj_L_f, hR_f, hd_f⟩ := hchain (2 ^ (M - m)) le_rfl
    have hi_top_f : i_top ≤ i_f := by omega
    have hbd_f := hT_bd i_f j_f hi_top_f hj_L_f hR_f
    rw [pow_succ] at hbd_f
    omega
  · by_contra hbadR
    push Not at hbadR
    obtain ⟨i₀, hi₀_def⟩ : ∃ x : ℕ, x = i_I + k_I - L := ⟨_, rfl⟩
    obtain ⟨j_mid, hjmid_def⟩ : ∃ x : ℕ, x = j_I + L - 1 + 3 * W := ⟨_, rfl⟩
    have hcm := coarse_mono hM hL ha_bd hno0 hjL1 hbotN (by omega : 1 ≤ val a i_bot j_L)
      (i' := i₀) (j' := j_mid) (by omega) (by omega) (by omega)
    obtain ⟨j₀, hj₀1, hj₀N, hd₀, hdist₀_lo, hdist₀_hi⟩ := hcm
    rw [← hW_def] at hdist₀_lo hdist₀_hi
    rw [hbot_val] at hd₀
    have hjr₀_lo : i_I + j_I + k_I - 1 + 2 * W - 2 ^ (M - 1) ≤ i₀ + j₀ := by omega
    have hjr₀_hi : i₀ + j₀ ≤ i_I + j_I + k_I - 1 + 4 * W + 2 ^ (M - 1) := by omega
    have hchain : ∀ s, s ≤ 2 ^ (M - m) →
        ∃ i_s j_s,
          i₀ - s * (6 * W) ≤ i_s ∧ i_s ≤ i₀ ∧
          i₀ + j₀ - s * L ≤ i_s + j_s ∧ i_s + j_s ≤ i₀ + j₀ ∧
          j_L ≤ j_s ∧ i_s + j_s ≤ i_bot + j_L ∧
          d_star + s ≤ val a i_s j_s := by
      intro s
      induction s with
      | zero =>
        intro _
        exact ⟨i₀, j₀, by omega, le_rfl, by omega, le_rfl, by omega, by omega, by omega⟩
      | succ s ih =>
        intro hs
        obtain ⟨i_s, j_s, hi_lo_s, hi_hi_s, hjr_lo_s, hjr_hi_s, hj_L_s, hR_s, hd_s⟩ := ih (by omega)
        clear ih
        have hgap_pos : i_I + j_I + k_I - 1 < i_s + j_s := by
          have : s * L ≤ 2 ^ (M - m) * L := Nat.mul_le_mul_right L (by omega)
          omega
        have hgap_ub : (i_s + j_s) - (i_I + j_I + k_I - 1) ≤ 4 * W + 2 ^ (M - 1) := by omega
        have hi_drop_s : s * (6 * W) + ((i_s + j_s) - (i_I + j_I + k_I - 1)) + L + L ≤ k_I := by
          have hmul : s * (6 * W) ≤ 2 ^ (M - m) * (6 * W) :=
            Nat.mul_le_mul_right _ (by omega)
          omega
        have hi_lo_arg : i_I + ((i_s + j_s) - (i_I + j_I + k_I - 1)) + L ≤ i_s := by omega
        have hi_hi_arg : i_s + L ≤ i_I + k_I := by omega
        obtain ⟨i', j', hi'_lo, hi'_lt, hjr'_lo, hjr'_hi, hi'_top, hj'_L, hR', hd'⟩ :=
          strict_up_right hL hno0 hjL1 hbotN (by omega) hD_lt hT_bd hI hj_L_s hR_s (by omega)
            hgap_pos hi_lo_arg hi_hi_arg
        have hstep_gap : ((i_s + j_s) - (i_I + j_I + k_I - 1)) + L ≤ 6 * W := by omega
        have hsucc_mul : (s + 1) * (6 * W) = s * (6 * W) + 6 * W := by ring
        have hsucc_L : (s + 1) * L = s * L + L := by ring
        exact ⟨i', j', by omega, by omega, by omega, by omega, hj'_L, hR', by omega⟩
    obtain ⟨i_f, j_f, hi_lo_f, _, _, _, hj_L_f, hR_f, hd_f⟩ := hchain (2 ^ (M - m)) le_rfl
    have hi_top_f : i_top ≤ i_f := by omega
    have hbd_f := hT_bd i_f j_f hi_top_f hj_L_f hR_f
    rw [pow_succ] at hbd_f
    omega

/-- Tower pigeonhole (replaces Lemma 3.13 + Section 5.4): any deep high-value point in `T_*`
has a long `{0, d'}`-valued block above it. -/
private lemma tower_big_block {a : ℕ → ℕ} {i_top j_L j_R d_star D S : ℕ}
    (hd_pos : 1 ≤ d_star) (hD_lt : D < 2 * d_star)
    (hT_bd : ∀ i' j', i_top ≤ i' → j_L ≤ j' → i' + j' ≤ j_R → val a i' j' ≤ D) :
    ∀ gap i_p j_p,
      gap = D - val a i_p j_p →
      i_top ≤ i_p → j_L ≤ j_p → i_p + j_p ≤ j_R →
      d_star ≤ val a i_p j_p →
      (gap + 1) * S < i_p - i_top →
      ∃ i' j' k' d',
        i_top ≤ i' ∧ i' ≤ i_p ∧ j_L ≤ j' ∧ i' + j' + k' - 1 ≤ j_R ∧
        S < k' ∧ d_star ≤ d' ∧ d' ≤ D ∧
        (∀ t < k', val a i' (j' + t) = 0 ∨ val a i' (j' + t) = d') ∧
        (∃ t < k', val a i' (j' + t) = d') := by
  classical
  intro gap
  induction gap using Nat.strong_induction_on with
  | h gap ih =>
    intro i_p j_p hgap hi_top hj_L hR hd_p hheight
    set d : ℕ := val a i_p j_p
    have hd_le : d ≤ D := hT_bd i_p j_p hi_top hj_L hR
    let P : ℕ → Prop := fun t => ∀ u < t + 1, val a (i_p - t) (j_p + u) = 0 ∨ val a (i_p - t) (j_p + u) = d
    have hP0 : P 0 := by
      intro u hu
      have hu0 : u = 0 := by omega
      subst hu0
      exact Or.inr (by simp [d])
    by_cases hPS : P S
    · have hheight_S : S < i_p - i_top := by
        have : 1 * S ≤ (gap + 1) * S := Nat.mul_le_mul_right S (by omega)
        omega
      have hatt_S : ∃ u < S + 1, val a (i_p - S) (j_p + u) = d := by
        by_contra hnone
        push Not at hnone
        have hall0 : ∀ u < S + 1, val a (i_p - S) (j_p + u) = 0 := by
          intro u hu
          have := hPS u hu
          have := hnone u hu
          omega
        have h0 := val_zero_triangle hall0 S 0 (by omega)
        rw [show i_p - S + S = i_p by omega, Nat.add_zero] at h0
        omega
      exact ⟨i_p - S, j_p, S + 1, d, by omega, by omega, hj_L, by omega, by omega,
        hd_p, hd_le, hPS, hatt_S⟩
    · have hheight_S : S < i_p - i_top := by
        have : 1 * S ≤ (gap + 1) * S := Nat.mul_le_mul_right S (by omega)
        omega
      obtain ⟨t, ht_lt, hPt, hPt1⟩ := exists_last_good_anc P hP0 hPS
      set i_cur : ℕ := i_p - t
      set i_par : ℕ := i_p - (t + 1)
      have hi_succ : i_par + 1 = i_cur := by omega
      have hcur_att : ∃ u < t + 1, val a i_cur (j_p + u) = d := by
        by_contra hnone
        push Not at hnone
        have hall0 : ∀ u < t + 1, val a i_cur (j_p + u) = 0 := fun u hu =>
          (hPt u hu).resolve_right (hnone u hu)
        have h0 := val_zero_triangle hall0 t 0 (by omega)
        rw [show i_cur + t = i_p by omega, Nat.add_zero] at h0
        omega
      have hpar_lt : ∀ u < t + 2, val a i_par (j_p + u) < 2 * d := by
        intro u hu
        have hbd := hT_bd i_par (j_p + u) (by dsimp only [i_par]; omega) (by omega) (by dsimp only [i_par]; omega)
        dsimp only [d] at *; omega
      have h2_cur : ∀ u < t + 1, val a (i_par + 1) (j_p + u) = 0 ∨ val a (i_par + 1) (j_p + u) = d := by
        rw [hi_succ]; exact hPt
      have hatt_cur : ∃ u < t + 1, val a (i_par + 1) (j_p + u) = d := by
        rw [hi_succ]; exact hcur_att
      rcases parent_bounded (by omega : 1 ≤ d) hpar_lt h2_cur hatt_cur with
        ⟨hpar2, _⟩ | ⟨r, hr_pos, hr_lt, _, ⟨u, hu_lt, hu_eq⟩⟩
      · exact False.elim (hPt1 hpar2)
      · have hd'_gt : d < val a i_par (j_p + u) := by omega
        have hd'_le : val a i_par (j_p + u) ≤ D := hT_bd i_par (j_p + u) (by omega) (by omega) (by omega)
        have hgap'_lt : D - val a i_par (j_p + u) < gap := by omega
        have hheight' : (D - val a i_par (j_p + u) + 1) * S < i_par - i_top := by
          have h1 : (D - val a i_par (j_p + u) + 1) * S ≤ gap * S :=
            Nat.mul_le_mul_right S (by omega)
          have h2 : (gap + 1) * S = gap * S + S := by ring
          omega
        obtain ⟨i', j', k', d', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
          ih (D - val a i_par (j_p + u)) hgap'_lt i_par (j_p + u) rfl
            (by omega) (by omega) (by omega) (by omega) hheight'
        exact ⟨i', j', k', d', h1, by omega, h3, h4, h5, h6, h7, h8, h9⟩

private lemma R_mono {M : ℕ} {R : ℕ → ℕ}
    (hstep : ∀ m, 1 ≤ m → m ≤ M → 4 * R (m - 1) ≤ R m) :
    ∀ m, m ≤ M → R 0 ≤ R m := by
  intro m
  induction m with
  | zero => intro _; exact le_rfl
  | succ m ih =>
    intro hm
    have h1 := ih (by omega)
    have h2 := hstep (m + 1) (by omega) hm
    simp only [Nat.add_sub_cancel] at h2
    omega

private lemma exists_scale_drop {M : ℕ} (P : ℕ → Prop)
    (h0 : P 0) (hM : ¬ P M) : ∃ m, 1 ≤ m ∧ m ≤ M ∧ P (m - 1) ∧ ¬ P m := by
  induction M with
  | zero => exact False.elim (hM h0)
  | succ M ih =>
    by_cases hprev : P M
    · exact ⟨M + 1, by omega, le_rfl, by simpa using hprev, hM⟩
    · obtain ⟨m, hm1, hmM, h1, h2⟩ := ih hprev
      exact ⟨m, hm1, by omega, h1, h2⟩

lemma main_proof : OMA.R_Gilbreath_gilbreath_conjecture_R2.H1 := by
  intro M L N N' R a hM hL hN' hN'N hR0_gt hR_step hR0_lb hRM_ub ha_bd hno0 hno2
  change ∀ i j, i + L ≤ N → 1 ≤ j → j + L ≤ N - i + 1 → ∃ t < L, val a i (j + t) ≠ 0 at hno0
  change ∀ m d i k j, 1 ≤ m → m ≤ M → 2 ^ (M - m) < d → d ≤ 2 ^ (M - m + 1) →
    i ≤ 2 * R (m - 1) → R m - 3 * R (m - 1) ≤ k → N' ≤ j → j + k ≤ N - i + 1 →
    ∃ t < k, val a i (j + t) ≠ 0 ∧ val a i (j + t) ≠ d at hno2
  change val a (N - 1) 1 ≤ 1
  by_contra hgt1
  push Not at hgt1
  have hval_top : 2 ≤ val a (N - 1) 1 := hgt1
  set W : ℕ := L * 2 ^ M
  set W4 : ℕ := L * 4 ^ M
  set W8 : ℕ := L * 8 ^ M
  have hR0_W8 : 2 ^ 18 * W8 ≤ R 0 := by simpa only [W8, mul_assoc] using hR0_lb
  have hR_le : ∀ m, m ≤ M → R 0 ≤ R m := R_mono hR_step
  have hRM_ge : R 0 ≤ R M := hR_le M le_rfl
  have h2M_pos : 2 ≤ 2 ^ M := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ M := Nat.pow_le_pow_right (by omega) hM
  have h2M_half : 2 * 2 ^ (M - 1) = 2 ^ M := by
    rw [← pow_succ', show M - 1 + 1 = M by omega]
  have h2M_le_8M : 2 ^ M ≤ 8 ^ M := Nat.pow_le_pow_left (by omega) M
  have hW_le_W8 : W ≤ W8 := Nat.mul_le_mul_left L h2M_le_8M
  have h2h_lt_W : 2 ^ (M - 1) < W := by
    have : 2 ^ M ≤ W := Nat.le_mul_of_pos_left (2 ^ M) hL
    omega
  have hW8_pos : 1 ≤ W8 := Nat.mul_pos hL (Nat.one_le_pow _ _ (by decide))
  -- Proposition 5.3: find scale m ∈ [1, M] with a large triangle T_*
  let GoodRow : ℕ → Prop := fun m => ∀ j, N' ≤ j → j ≤ N - R m → val a (R m) j ≤ 2 ^ (M - m)
  have hRow0 : GoodRow 0 := by
    intro j hj1 hj2
    have h0 : ∀ t < N, val a 0 (1 + t) ≤ 2 ^ M := by
      intro t ht; rw [val_zero]; exact ha_bd (1 + t) (by omega) (by omega)
    have htri := val_le_triangle h0 (R 0) (j - 1) (by omega)
    simpa only [Nat.zero_add, Nat.sub_zero, show 1 + (j - 1) = j by omega] using htri
  have hRowM : ¬ GoodRow M := by
    intro hGM
    set j_mid : ℕ := N' + (N - N' - R M) / 2
    obtain ⟨j'', hj''1, hj''N, hd'', hdist_lo, hdist_hi⟩ :=
      coarse_mono hM hL ha_bd hno0 (i := N - 1) (j := 1) (i' := R M) (j' := j_mid)
        le_rfl (by omega) (by omega) (by omega) (by omega) (by omega)
    change j_mid ≤ j'' + W + 2 ^ (M - 1) at hdist_lo
    change j'' ≤ j_mid + W + 2 ^ (M - 1) at hdist_hi
    have hj''_lo : N' ≤ j'' := by omega
    have hj''_hi : j'' ≤ N - R M := by omega
    have hle1 := hGM j'' hj''_lo hj''_hi
    simp only [Nat.sub_self, pow_zero] at hle1
    omega
  obtain ⟨m, hm1, hmM, hGoodPrev, hNotGood⟩ := exists_scale_drop GoodRow hRow0 hRowM
  have hNotGood' : ∃ j_star, N' ≤ j_star ∧ j_star ≤ N - R m ∧ 2 ^ (M - m) < val a (R m) j_star := by
    unfold GoodRow at hNotGood
    push Not at hNotGood
    exact hNotGood
  obtain ⟨j_L, hjL_lo, hjL_hi, hd_star_gt⟩ := hNotGood'
  set i_top : ℕ := R (m - 1)
  set i_bot : ℕ := R m
  set d_star : ℕ := val a i_bot j_L
  have hRm_step : 4 * i_top ≤ i_bot := hR_step m hm1 hmM
  have hi_top_ge : R 0 ≤ i_top := hR_le (m - 1) (by omega)
  have hT_bd : ∀ i' j', i_top ≤ i' → j_L ≤ j' → i' + j' ≤ i_bot + j_L →
      val a i' j' ≤ 2 ^ (M - m + 1) := by
    intro i' j' hi' hj' hR'
    have htop_row : ∀ t < i_bot - i_top + 1, val a i_top (j_L + t) ≤ 2 ^ (M - m + 1) := by
      intro t ht
      have hsub : M - (m - 1) = M - m + 1 := by omega
      simpa only [hsub] using hGoodPrev (j_L + t) (by omega) (by omega)
    have htri := val_le_triangle htop_row (i' - i_top) (j' - j_L) (by omega)
    simpa only [show i_top + (i' - i_top) = i' by omega, show j_L + (j' - j_L) = j' by omega] using htri
  have hD_lt : 2 ^ (M - m + 1) < 2 * d_star := by
    rw [pow_succ]; omega
  have hd_star_pos : 1 ≤ d_star :=
    le_of_lt (lt_of_le_of_lt (Nat.one_le_pow _ _ (by decide)) hd_star_gt)
  -- Section 5.4: locate a point p ∈ T_* at depth 2 * R(m-1) with value ≥ d_star
  set i_mid : ℕ := 2 * i_top
  set j_mid : ℕ := j_L + i_top
  obtain ⟨j_p, hjp1, hjpN, hd_p, hdist_lo_p, hdist_hi_p⟩ :=
    coarse_mono hM hL ha_bd hno0 (i := i_bot) (j := j_L) (i' := i_mid) (j' := j_mid)
      (by omega) (by omega) hd_star_pos (by omega) (by omega) (by omega)
  change j_mid ≤ j_p + W + 2 ^ (M - 1) at hdist_lo_p
  change j_p ≤ j_mid + W + 2 ^ (M - 1) at hdist_hi_p
  have hjp_L : j_L ≤ j_p := by omega
  have hjp_R : i_mid + j_p ≤ i_bot + j_L := by omega
  -- Apply tower_big_block with S = 100 * W4
  set S : ℕ := 100 * W4
  have hheight : (2 ^ (M - m + 1) - val a i_mid j_p + 1) * S < i_mid - i_top := by
    have hgap_le : 2 ^ (M - m + 1) - val a i_mid j_p + 1 ≤ 2 ^ M := by
      have h1 : 2 ^ (M - m + 1) = 2 * 2 ^ (M - m) := by rw [pow_succ]; ring
      have h2 : 2 ^ (M - m) ≤ 2 ^ M := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hprod1 : (2 ^ (M - m + 1) - val a i_mid j_p + 1) * S ≤ 2 ^ M * S :=
      Nat.mul_le_mul_right S hgap_le
    have hprod2 : 2 ^ M * S = 100 * W8 := by
      have h8 : 2 ^ M * 4 ^ M = 8 ^ M := by rw [← mul_pow]; norm_num
      calc 2 ^ M * (100 * (L * 4 ^ M)) = 100 * (L * (2 ^ M * 4 ^ M)) := by ring
        _ = 100 * W8 := by rw [h8]
    omega
  obtain ⟨i', j', k', d', hi'_top, hi'_mid, hj'_L, hR', hk'_big, hd'_lo, hd'_hi, h2', hatt'⟩ :=
    tower_big_block hd_star_pos hD_lt hT_bd
      (2 ^ (M - m + 1) - val a i_mid j_p) i_mid j_p rfl
      (by omega) hjp_L hjp_R hd_p hheight
  -- Extend to a good block and apply Lemma 5.8 (Blocks are small or huge)
  obtain ⟨j_g, k_g, hjg_le, hjgk_ge, hgood⟩ :=
    extend_to_good hd'_lo hd'_hi (by omega) hi'_top hj'_L hR' h2' hatt'
  have hk_g_big : 100 * W4 < k_g := by omega
  obtain ⟨hhugeL, hhugeR⟩ :=
    good_small_or_huge hM hL hm1 hmM ha_bd hno0 (by omega) (by omega) hd_star_gt rfl hT_bd hgood hk_g_big
  change j_g ≤ j_L + 5 * W at hhugeL
  change i_bot + j_L ≤ i' + j_g + k_g - 1 + 5 * W at hhugeR
  rcases hgood with ⟨_, _, _, _, hgood_L, hgood_R, hgood_2, _⟩
  have hkg_long : R m - 3 * R (m - 1) ≤ k_g := by
    change i_bot - 3 * i_top ≤ k_g
    omega
  have hjg_N' : N' ≤ j_g := by omega
  have hjg_R : j_g + k_g ≤ N - i' + 1 := by omega
  obtain ⟨t, ht_lt, hne0, hned⟩ :=
    hno2 m d' i' k_g j_g hm1 hmM (by omega) hd'_hi (by omega) hkg_long hjg_N' hjg_R
  have hbad := hgood_2 t ht_lt
  omega

end OMA_Gilbreath_R2_H1

theorem OMA.solution : OMA.R_Gilbreath_gilbreath_conjecture_R2.H1 :=
  OMA_Gilbreath_R2_H1.main_proof
