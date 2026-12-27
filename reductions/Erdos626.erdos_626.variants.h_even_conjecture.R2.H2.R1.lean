import OMAReductions.R_Erdos626_erdos_626_variants_h_even_conjecture_R2

namespace OMA.R_Erdos626_erdos_626_variants_h_even_conjecture_R2_H2_R1

open Filter

private lemma bounded (m n : ℕ) :
    BddAbove {c : ℕ | ∃ G : SimpleGraph (Fin n), (m : ℕ∞) < G.egirth ∧
      G.chromaticNumber = c} := by
  refine ⟨n, ?_⟩
  rintro c ⟨G, -, hc⟩
  have h := G.chromaticNumber_le_card
  rw [hc, Fintype.card_fin] at h
  exact_mod_cast h

/-- Construction only at perfect powers, with one extra power of the parameter
available in the vertex budget. -/
def H1 : Prop :=
  ∀ m : ℕ, Even m → 2 ≤ m → ∀ j : ℕ, 0 < j → ∀ᶠ t : ℕ in atTop,
    ∃ G : SimpleGraph (Fin (t ^ (j * (m + 2) + 1))), ∃ c : ℕ,
      (m : ℕ∞) < G.egirth ∧ G.chromaticNumber = c ∧ t ^ (2 * j) ≤ c

/-- Padding by isolated vertices. -/
def H2 : Prop :=
  ∀ m : ℕ, Monotone (Erdos626.h m)

/-- Uniform Moore-type estimate for individual graphs. -/
def H3 : Prop :=
  ∀ m : ℕ, Even m → 2 ≤ m → ∃ C : ℕ, ∀ n c : ℕ, ∀ G : SimpleGraph (Fin n),
    (m : ℕ∞) < G.egirth → G.chromaticNumber = c → c ^ m ≤ C * n ^ 2

theorem main : H1 → H2 → H3 → OMA.R_Erdos626_erdos_626_variants_h_even_conjecture_R2.H2 := by
  intro construct pad upper m he hm j hj
  obtain ⟨T, hT⟩ := eventually_atTop.1 (construct m he hm j hj)
  obtain ⟨C, hC⟩ := upper m he hm
  let d := j * (m + 2) + 1
  have hd : 2 * j ≤ d := by unfold d; nlinarith
  have dp : 0 < d := by omega
  filter_upwards [eventually_ge_atTop ((T + 1) ^ d), eventually_ge_atTop ((2 ^ d) ^ (2 * j)),
    eventually_ge_atTop (C ^ j)] with n hn hn' hnC
  have np : 0 < n := lt_of_lt_of_le (by positivity) hn
  constructor
  · let P := fun k : ℕ => k ^ d ≤ n
    let t := Nat.findGreatest P n
    have base : T + 1 ≤ n := (Nat.le_self_pow dp.ne' _).trans hn
    have ht : T + 1 ≤ t := Nat.le_findGreatest (P := P) base hn
    have ht' : t ^ d ≤ n := Nat.findGreatest_spec (P := P) base hn
    have next : n ≤ (t + 1) ^ d := by
      by_contra! h
      have hle : t + 1 ≤ n := (Nat.le_self_pow dp.ne' _).trans h.le
      exact (Nat.not_succ_le_self t) (Nat.le_findGreatest (P := P) hle h.le)
    obtain ⟨G, c, hg, hc, htc⟩ := hT t (by omega)
    have low : t ^ (2 * j) ≤ Erdos626.h m n :=
      htc.trans ((le_csSup (bounded m (t ^ d)) ⟨G, hg, hc⟩).trans (pad m ht'))
    have small : t ^ (2 * j) ≤ n :=
      (Nat.pow_le_pow_right (by omega : 0 < t) hd).trans ht'
    calc
      n ^ (2 * j) ≤ ((2 * t) ^ d) ^ (2 * j) :=
        Nat.pow_le_pow_left (next.trans (Nat.pow_le_pow_left (by omega) d)) _
      _ = (t ^ (2 * j)) ^ (j * (m + 2)) * ((2 ^ d) ^ (2 * j) * t ^ (2 * j)) := by
        unfold d
        rw [mul_pow, mul_pow, ← pow_mul t, mul_comm (j * (m + 2) + 1), pow_mul t, pow_succ]
        ring
      _ ≤ Erdos626.h m n ^ (j * (m + 2)) * (n * n) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left low _) (Nat.mul_le_mul hn' small)
      _ ≤ _ := by
        rw [← sq]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right np (by omega))
  · have bound : Erdos626.h m n ^ m ≤ C * n ^ 2 := by
      unfold Erdos626.h
      generalize hs : {c : ℕ | ∃ G : SimpleGraph (Fin n), (m : ℕ∞) < G.egirth ∧
        G.chromaticNumber = c} = s
      rcases s.eq_empty_or_nonempty with h | h
      · simp [h, show m ≠ 0 by omega]
      · subst s
        obtain ⟨G, hg, hc⟩ := Nat.sSup_mem h (bounded m n)
        exact hC n _ G hg hc
    rw [mul_comm j m, pow_mul]
    calc
      _ ≤ (C * n ^ 2) ^ j := Nat.pow_le_pow_left bound _
      _ = n ^ (2 * j) * C ^ j := by rw [mul_pow, ← pow_mul, mul_comm]
      _ ≤ _ := by
        rw [pow_add]
        exact Nat.mul_le_mul_left _ (hnC.trans (Nat.le_self_pow (by omega) _))

end OMA.R_Erdos626_erdos_626_variants_h_even_conjecture_R2_H2_R1
