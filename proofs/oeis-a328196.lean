import OMAStatements.S_oeis_a328196

namespace OMA.P_oeis_a328196
open OMA.S_oeis_a328196

private lemma c_bd (t : ℕ) : 0 ≤ oddZeros t ∧ oddZeros t ≤ 1 := by
  unfold oddZeros; split_ifs <;> norm_num

private lemma c_odd (w : ℕ) : oddZeros (2 * w + 1) = 0 := by
  unfold oddZeros; rw [padicValNat.eq_zero_of_not_dvd (by omega)]; simp

private lemma c_even {w : ℕ} (hw : 1 ≤ w) : oddZeros (2 * w) = 1 - oddZeros w := by
  have h : padicValNat 2 (2 * w) = padicValNat 2 w + 1 := by
    rw [padicValNat.mul (by norm_num) (by omega), padicValNat.self (by norm_num)]; ring
  unfold oddZeros; rw [h]
  by_cases ho : Odd (padicValNat 2 w)
  · simp [ho, show ¬ Odd (padicValNat 2 w + 1) by rw [Nat.odd_add_one]; simpa using ho]
  · simp [ho, show Odd (padicValNat 2 w + 1) by rw [Nat.odd_add_one]; exact ho]

private def S (n : ℕ) : ℤ :=
  match n % 4 with
  | 0 => 5 * (n / 4 : ℕ)
  | 1 => 10 * (n / 4 : ℕ) + 1 + oddZeros (n / 4)
  | 2 => 5 * (n / 4 : ℕ) + 3
  | _ => 10 * (n / 4 : ℕ) + 7

private def T (n : ℕ) : ℤ := S (n + 1) - S n

private lemma S0 (u : ℕ) : S (4 * u) = 5 * u := by
  simp [S, show 4 * u % 4 = 0 by omega, show 4 * u / 4 = u by omega]

private lemma S1 (u : ℕ) : S (4 * u + 1) = 10 * u + 1 + oddZeros u := by
  simp [S, show (4 * u + 1) % 4 = 1 by omega, show (4 * u + 1) / 4 = u by omega]

private lemma S2 (u : ℕ) : S (4 * u + 2) = 5 * u + 3 := by
  simp [S, show (4 * u + 2) % 4 = 2 by omega, show (4 * u + 2) / 4 = u by omega]

private lemma S3 (u : ℕ) : S (4 * u + 3) = 10 * u + 7 := by
  simp [S, show (4 * u + 3) % 4 = 3 by omega, show (4 * u + 3) / 4 = u by omega]

private lemma T0 (u : ℕ) : T (4 * u) = 5 * u + 1 + oddZeros u := by
  unfold T; rw [S1, S0]; ring

private lemma T1 (u : ℕ) : T (4 * u + 1) = -(5 * u - 2 + oddZeros u) := by
  unfold T; rw [show 4 * u + 1 + 1 = 4 * u + 2 by ring, S2, S1]; ring

private lemma T2 (u : ℕ) : T (4 * u + 2) = 5 * u + 4 := by
  unfold T; rw [show 4 * u + 2 + 1 = 4 * u + 3 by ring, S3, S2]; ring

private lemma T3 (u : ℕ) : T (4 * u + 3) = -(5 * u + 2) := by
  unfold T; rw [show 4 * u + 3 + 1 = 4 * (u + 1) by ring, S0, S3]; push_cast; ring

private lemma rep (n : ℕ) : ∃ u, n = 4 * u ∨ n = 4 * u + 1 ∨ n = 4 * u + 2 ∨ n = 4 * u + 3 :=
  ⟨n / 4, by omega⟩

private lemma c_zero : oddZeros 0 = 0 := by simp [oddZeros]

private lemma S_adm : Admissible S := by
  have c0 := c_zero
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨u, h | h | h | h⟩ := rep n <;> subst h <;> simp only [S0, S1, S2, S3] <;>
      have := c_bd u <;> omega
  · intro m n _ _ h
    obtain ⟨u, h1 | h1 | h1 | h1⟩ := rep m <;> obtain ⟨v, h2 | h2 | h2 | h2⟩ := rep n <;>
      subst h1 <;> subst h2 <;> simp only [S0, S1, S2, S3] at h <;>
      have := c_bd u <;> have := c_bd v <;> omega
  · intro m n hm hn h
    change T m = T n at h
    obtain ⟨u, h1 | h1 | h1 | h1⟩ := rep m <;> obtain ⟨v, h2 | h2 | h2 | h2⟩ := rep n <;>
      subst h1 <;> subst h2 <;> simp only [T0, T1, T2, T3] at h <;>
      have := c_bd u <;> have := c_bd v <;>
      rcases Nat.eq_zero_or_pos u with hu | hu <;> rcases Nat.eq_zero_or_pos v with hv | hv <;>
      (try subst hu) <;> (try subst hv) <;> simp only [c0] at * <;> omega
  · intro m n hm hn h
    change S m = T n at h
    have k1 : ∀ u v : ℕ, v = 0 ∨ 10 * (u : ℤ) + 1 + oddZeros u ≠ 5 * v + 1 + oddZeros v := fun u v => by
      rcases Nat.even_or_odd' v with ⟨w, rfl | rfl⟩
      · rcases Nat.eq_zero_or_pos w with rfl | hw
        · exact Or.inl rfl
        · right; push_cast; rw [c_even hw]; have := c_bd u; have := c_bd w; by_cases huw : u = w <;> [(subst huw; omega); omega]
      · right; push_cast; rw [c_odd]; have := c_bd u; omega
    have k2 : ∀ u v : ℕ, 10 * (u : ℤ) + 7 ≠ 5 * v + 1 + oddZeros v := fun u v => by
      rcases Nat.even_or_odd' v with ⟨w, rfl | rfl⟩
      · push_cast; have := c_bd (2 * w); omega
      · push_cast; rw [c_odd]; omega
    obtain ⟨u, h1 | h1 | h1 | h1⟩ := rep m <;> obtain ⟨v, h2 | h2 | h2 | h2⟩ := rep n <;>
      subst h1 <;> subst h2 <;> simp only [S0, S1, S2, S3, T0, T1, T2, T3] at h <;>
      have := c_bd u <;> have := c_bd v <;>
      have := k1 u v <;> have := k2 u v <;>
      rcases Nat.eq_zero_or_pos u with hu | hu <;> rcases Nat.eq_zero_or_pos v with hv | hv <;>
      (try subst hu) <;> (try subst hv) <;> simp only [c0] at * <;> omega

private lemma h12 {q : ℕ} (hq : 1 ≤ q) {y : ℤ} (hy : y = 5 * q + 1 ∨ y = 5 * q + 2) :
    T (4 * q) = y ∨ (∃ w, 1 ≤ w ∧ q = 2 * w ∧ S (4 * w + 1) = y) ∨
      (∃ w, q = 2 * w + 1 ∧ S (4 * w + 3) = y) := by
  rw [T0]; have := c_bd q
  by_cases h : 5 * (q : ℤ) + 1 + oddZeros q = y
  · exact Or.inl h
  · right; rcases Nat.even_or_odd' q with ⟨w, rfl | rfl⟩
    · left; refine ⟨w, by omega, rfl, ?_⟩; rw [S1]
      have := c_even (show 1 ≤ w by omega); have := c_bd w; push_cast at *; omega
    · right; refine ⟨w, rfl, ?_⟩; rw [S3]; have := c_odd w; push_cast at *; omega

private def Conf (m : ℕ) (y : ℤ) : Prop :=
  (∃ k, 1 ≤ k ∧ k ≤ m ∧ S k = y) ∨ (∃ k, 1 ≤ k ∧ k + 1 ≤ m ∧ T k = y)

private lemma cover' {m : ℕ} (hm : 1 ≤ m) {y : ℤ} (hy : 1 ≤ y) (hb : 4 * y ≤ 5 * m - 2) :
    Conf m y := by
  obtain ⟨y, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : (0 : ℤ) ≤ y)
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 5 ∧ y = 5 * q + r := ⟨y / 5, y % 5, by omega, by omega⟩
  have c0 := c_zero
  have hr12 : r = 1 ∨ r = 2 → Conf m (5 * q + r : ℕ) := fun h12r => by
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · rcases h12r with rfl | rfl
      · exact Or.inl ⟨1, le_rfl, hm, by have := S1 0; simp only [c0] at this; simpa using this⟩
      · exact Or.inr ⟨1, le_rfl, by omega, by have := T1 0; simp only [c0] at this; simpa using this⟩
    · rcases h12 hq (y := ((5 * q + r : ℕ) : ℤ)) (by rcases h12r with rfl | rfl <;> [left; right] <;> push_cast <;> ring) with
        h | ⟨w, hw1, hw, h⟩ | ⟨w, hw, h⟩
      · exact Or.inr ⟨4 * q, by omega, by omega, by push_cast at *; exact h⟩
      · exact Or.inl ⟨4 * w + 1, by omega, by omega, by push_cast at *; exact h⟩
      · exact Or.inl ⟨4 * w + 3, by omega, by omega, by push_cast at *; exact h⟩
  interval_cases r
  · exact Or.inl ⟨4 * q, by omega, by omega, by rw [S0]; push_cast; ring⟩
  · exact hr12 (Or.inl rfl)
  · exact hr12 (Or.inr rfl)
  · exact Or.inl ⟨4 * q + 2, by omega, by omega, by rw [S2]; push_cast; ring⟩
  · exact Or.inr ⟨4 * q + 2, by omega, by omega, by rw [T2]; push_cast; ring⟩

private lemma S_min (g : ℕ → ℤ) (hg : Admissible g) : ¬ LexLt g S := by
  rintro ⟨n, hn, hag, hlt⟩
  obtain ⟨hpos, hinj, hdinj, hdis⟩ := hg
  have hgn := hpos n hn
  have hS1 : S 1 = 1 := by have := S1 0; simp only [c_zero] at this; simpa using this
  rcases Nat.lt_or_ge n 2 with h | h
  · have hn1 : n = 1 := by omega
    rw [hn1, hS1] at hlt; rw [hn1] at hgn; omega
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  have hconf : Conf m (g (m + 1)) ∨ Conf m (g (m + 1) - S m) := by
    set x := g (m + 1)
    by_cases h1 : 4 * x ≤ 5 * m - 2
    · exact Or.inl (cover' hm hgn h1)
    by_cases h3 : x = S m
    · exact Or.inl (Or.inl ⟨m, hm, le_rfl, h3.symm⟩)
    by_cases h2 : S m < x ∧ 4 * (x - S m) ≤ 5 * m - 2
    · exact Or.inr (cover' hm (by omega) h2.2)
    obtain ⟨u, hu | hu | hu | hu⟩ := rep m <;> subst hu
    · rw [S1] at hlt; rw [S0] at h2 h3; right
      have := c_bd u
      by_cases hy : x - 5 * u = 5 * u
      · rw [S0, hy, ← S0]; exact Or.inl ⟨4 * u, hm, le_rfl, rfl⟩
      · rw [S0]
        have hu1 : 1 ≤ u := by omega
        have hx_eq : x - 5 * u = 5 * u + 1 := by
          push_cast at h1 h2 hlt
          by_contra hne
          have hle : 4 * x ≤ 20 * u - 2 ∨ (5 * u < x ∧ 4 * (x - 5 * u) ≤ 20 * u - 2) := by
            have := c_bd u; omega
          rcases hle with hl | hr <;> [exact h1 (by linarith); exact h2 (by exact ⟨by linarith, by linarith⟩)]
        rcases h12 hu1 (y := x - 5 * u) (Or.inl hx_eq) with
          h | ⟨w, hw1, hw, h⟩ | ⟨w, hw, h⟩
        · rw [T0] at h; push_cast at h1 h2 hlt h; omega
        · exact Or.inl ⟨4 * w + 1, by omega, by omega, h⟩
        · exact Or.inl ⟨4 * w + 3, by omega, by omega, h⟩
    · rw [show 4 * u + 1 + 1 = 4 * u + 2 by ring, S2] at hlt
      have hxv : x = 5 * u + 1 ∨ x = 5 * u + 2 := by push_cast at *; omega
      rcases Nat.eq_zero_or_pos u with rfl | hu0
      · rcases hxv with hxv | hxv
        · exact Or.inl (Or.inl ⟨1, le_rfl, le_rfl, by rw [hS1, hxv]; norm_num⟩)
        · exact Or.inr (Or.inl ⟨1, le_rfl, le_rfl, by rw [hS1, hxv]; norm_num⟩)
      · left; rcases h12 hu0 hxv with h | ⟨w, hw1, hw, h⟩ | ⟨w, hw, h⟩
        · exact Or.inr ⟨4 * u, by omega, by omega, h⟩
        · exact Or.inl ⟨4 * w + 1, by omega, by omega, h⟩
        · exact Or.inl ⟨4 * w + 3, by omega, by omega, h⟩
    · rw [show 4 * u + 2 + 1 = 4 * u + 3 by ring, S3] at hlt; rw [S2] at h2 h3; right
      have : x - (5 * u + 3) = 5 * u + 3 := by
        push_cast at h1 h2 h3 hlt; omega
      rw [S2, this, ← S2]
      exact Or.inl ⟨4 * u + 2, by omega, le_rfl, rfl⟩
    · rw [show 4 * u + 3 + 1 = 4 * (u + 1) by ring, S0] at hlt; left
      exact Or.inr ⟨4 * u + 2, by omega, by omega, by rw [T2]; push_cast at h1 hlt ⊢; omega⟩
  have hgm : g m = S m := hag m hm (by omega)
  rcases hconf with (⟨k, hk, hkm, h⟩ | ⟨k, hk, hkm, h⟩) | (⟨k, hk, hkm, h⟩ | ⟨k, hk, hkm, h⟩)
  · rw [← hag k hk (by omega)] at h; have := hinj k (m + 1) hk (by omega) h; omega
  · unfold T at h; rw [← hag k hk (by omega), ← hag (k + 1) (by omega) (by omega)] at h
    exact hdis (m + 1) k (by omega) hk h.symm
  · rw [← hag k hk (by omega), ← hgm] at h; exact hdis k m hk hm h
  · unfold T at h; rw [← hag k hk (by omega), ← hag (k + 1) (by omega) (by omega), ← hgm] at h
    have := hdinj m k hm hk h.symm; omega

private lemma uniq (f : ℕ → ℤ) (hf : IsA328190 f) : ∀ n, 1 ≤ n → f n = S n := by
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    have hag : ∀ k, 1 ≤ k → k < n → f k = S k := fun k hk hkn => ih k hkn hk
    rcases lt_trichotomy (f n) (S n) with h | h | h
    · exact absurd ⟨n, hn, hag, h⟩ (S_min f hf.1)
    · exact h
    · exact absurd ⟨n, hn, fun k hk hkn => (hag k hk hkn).symm, h⟩ (hf.2 S S_adm)

end OMA.P_oeis_a328196

open OMA.P_oeis_a328196 OMA.S_oeis_a328196 in
theorem OMA.solution : type_of% @OMA.S_oeis_a328196.main := by
  refine ⟨⟨S, S_adm, S_min⟩, fun f hf => ?_⟩
  have hT : ∀ k, 1 ≤ k → f (k + 1) - f k = T k := fun k hk => by
    rw [uniq f hf (k + 1) (by omega), uniq f hf k hk]; rfl
  exact ⟨fun t ht => by simpa [T0] using hT (4 * t) (by omega),
    fun t ht => by simpa [T1, show 4 * t + 1 + 1 = 4 * t + 2 by ring] using hT (4 * t + 1) (by omega),
    fun t => by simpa [T2, show 4 * t + 2 + 1 = 4 * t + 3 by ring] using hT (4 * t + 2) (by omega),
    fun t => by simpa [T3, show 4 * t + 3 + 1 = 4 * t + 4 by ring] using hT (4 * t + 3) (by omega)⟩
