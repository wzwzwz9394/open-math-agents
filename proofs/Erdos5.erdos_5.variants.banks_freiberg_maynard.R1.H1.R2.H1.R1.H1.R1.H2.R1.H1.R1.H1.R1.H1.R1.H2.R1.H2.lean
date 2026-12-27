import OMAReductions.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_R1_H1_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1

-- Step Erdos5.erdos_5.variants.banks_freiberg_maynard.R1.H1.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2: hypothesis H2 of reduction Erdos5.erdos_5.variants.banks_freiberg_maynard.R1.H1.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1
-- Credit: @mklcnr
-- H2 := ∀ q₀ : ℕ, 0 < q₀ → ∀ M : ℕ, 0 < M →     (∑ q ∈ (Finset.range M).filter (fun q : ℕ => 0 < q ∧ q₀ ∣ q),         (1 : ℝ) / (q.totient : ℝ)) ≤       (1 + log (M : ℝ)) ^ 2 / (q₀.totient : ℝ)

open Real

namespace OMA.Erdos5BFMH2

/-- `m = ∑_{d ∣ m} φ d ≤ τ(m) φ(m)`, since `φ d ∣ φ m` for `d ∣ m`. -/
lemma le_card_mul_totient (m : ℕ) : m ≤ m.divisors.card * m.totient := by
  calc m = ∑ d ∈ m.divisors, d.totient := (Nat.sum_totient m).symm
    _ ≤ ∑ _d ∈ m.divisors, m.totient := Finset.sum_le_sum fun d hd => by
        have hd' := Nat.mem_divisors.mp hd
        exact Nat.le_of_dvd (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hd'.2))
          (Nat.totient_dvd_of_dvd hd'.1)
    _ = m.divisors.card * m.totient := by rw [Finset.sum_const, smul_eq_mul]

lemma inv_totient_le (k : ℕ) (hk : 0 < k) :
    (1 : ℝ) / k.totient ≤ (k.divisors.card : ℝ) / k := by
  have ht : (0 : ℝ) < k.totient := by exact_mod_cast Nat.totient_pos.mpr hk
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [div_le_div_iff₀ ht hk']
  have h : (k : ℝ) ≤ k.divisors.card * k.totient := by exact_mod_cast le_card_mul_totient k
  linarith

lemma card_div_eq (k : ℕ) :
    (k.divisors.card : ℝ) / k =
      ∑ x ∈ k.divisorsAntidiagonal, (1 / (x.1 : ℝ)) * (1 / (x.2 : ℝ)) := by
  have h1 : ∀ x ∈ k.divisorsAntidiagonal, (1 / (x.1 : ℝ)) * (1 / (x.2 : ℝ)) = 1 / k := by
    intro x hx
    rw [Nat.mem_divisorsAntidiagonal] at hx
    rw [← hx.1, Nat.cast_mul, one_div_mul_one_div]
  have hc : k.divisorsAntidiagonal.card = k.divisors.card := by
    rw [← Nat.map_div_right_divisors, Finset.card_map]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, hc]
  ring

lemma sum_le_sq (M : ℕ) :
    ∑ k ∈ Finset.range M, ∑ x ∈ k.divisorsAntidiagonal, (1 / (x.1 : ℝ)) * (1 / (x.2 : ℝ)) ≤
      (∑ d ∈ Finset.range M, (1 / (d : ℝ))) ^ 2 := by
  rw [Finset.sum_sigma', sq, Finset.sum_mul_sum, ← Finset.sum_product']
  have hinj : Set.InjOn (fun y : (_ : ℕ) × (ℕ × ℕ) => y.2)
      ↑((Finset.range M).sigma fun k => k.divisorsAntidiagonal) := by
    rintro ⟨a, x⟩ ha ⟨b, y⟩ hb (hxy : x = y)
    subst hxy
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe,
      Nat.mem_divisorsAntidiagonal] at ha hb
    rw [← ha.2.1, ← hb.2.1]
  rw [← Finset.sum_image (f := fun x : ℕ × ℕ => (1 / (x.1 : ℝ)) * (1 / (x.2 : ℝ))) hinj]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro x hx
    obtain ⟨⟨k, y⟩, hy, rfl⟩ := Finset.mem_image.mp hx
    simp only [Finset.mem_sigma, Finset.mem_range, Nat.mem_divisorsAntidiagonal] at hy
    obtain ⟨hk, hyk, hk0⟩ := hy
    have h1 : y.1 ≤ k := Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) ⟨y.2, hyk.symm⟩
    have h2 : y.2 ≤ k := Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) ⟨y.1, by rw [← hyk, mul_comm]⟩
    simp only [Finset.mem_product, Finset.mem_range]
    exact ⟨by omega, by omega⟩
  · intro x _ _
    positivity

lemma harmonic_bound (M : ℕ) (hM : 0 < M) :
    ∑ d ∈ Finset.range M, (1 / (d : ℝ)) ≤ 1 + log (M : ℝ) := by
  obtain ⟨n, rfl⟩ : ∃ n, M = n + 1 := ⟨M - 1, by omega⟩
  rw [Finset.sum_range_succ']
  have hh : ∑ i ∈ Finset.range n, (1 / ((i + 1 : ℕ) : ℝ)) = (harmonic n : ℝ) := by
    simp [harmonic]
  simp only [Nat.cast_zero, div_zero, add_zero]
  rw [hh]
  have h1 := harmonic_le_one_add_log n
  have h2 : log (n : ℝ) ≤ log ((n + 1 : ℕ) : ℝ) := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp
    · exact Real.log_le_log (by exact_mod_cast h) (by push_cast; linarith)
  linarith

theorem h2 : ∀ q₀ : ℕ, 0 < q₀ → ∀ M : ℕ, 0 < M →
    (∑ q ∈ (Finset.range M).filter (fun q : ℕ => 0 < q ∧ q₀ ∣ q),
        (1 : ℝ) / (q.totient : ℝ)) ≤
      (1 + log (M : ℝ)) ^ 2 / (q₀.totient : ℝ) := by
  intro q₀ hq₀ M hM
  have hφ : (0 : ℝ) < q₀.totient := by exact_mod_cast Nat.totient_pos.mpr hq₀
  set f : ℕ → ℝ := fun k => ((k.divisors.card : ℝ) / k) / q₀.totient with hf
  have hf0 : ∀ k, 0 ≤ f k := fun k => by positivity
  -- each term is at most `f (q / q₀)`
  have step1 : ∀ q ∈ (Finset.range M).filter (fun q : ℕ => 0 < q ∧ q₀ ∣ q),
      (1 : ℝ) / (q.totient : ℝ) ≤ f (q / q₀) := by
    intro q hq
    obtain ⟨-, hq0, k, rfl⟩ := Finset.mem_filter.mp hq
    have hk : 0 < k := Nat.pos_of_mul_pos_left hq0
    rw [Nat.mul_div_cancel_left k hq₀]
    have hφk : (0 : ℝ) < k.totient := by exact_mod_cast Nat.totient_pos.mpr hk
    have hsup : (q₀.totient : ℝ) * k.totient ≤ (q₀ * k).totient := by
      exact_mod_cast Nat.totient_super_multiplicative q₀ k
    calc (1 : ℝ) / ((q₀ * k).totient : ℝ)
        ≤ 1 / ((q₀.totient : ℝ) * k.totient) :=
          one_div_le_one_div_of_le (mul_pos hφ hφk) hsup
      _ = (1 / (k.totient : ℝ)) / q₀.totient := by field_simp
      _ ≤ ((k.divisors.card : ℝ) / k) / q₀.totient :=
          div_le_div_of_nonneg_right (inv_totient_le k hk) hφ.le
  refine le_trans (Finset.sum_le_sum step1) ?_
  -- the map `q ↦ q / q₀` is injective on multiples of `q₀`
  have hinj : Set.InjOn (fun q => q / q₀)
      ↑((Finset.range M).filter (fun q : ℕ => 0 < q ∧ q₀ ∣ q)) := by
    intro a ha b hb hab
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at ha hb
    rw [← Nat.mul_div_cancel' ha.2.2, ← Nat.mul_div_cancel' hb.2.2]
    exact congrArg (q₀ * ·) hab
  rw [← Finset.sum_image (f := f) hinj]
  have step2 : ∑ k ∈ ((Finset.range M).filter (fun q : ℕ => 0 < q ∧ q₀ ∣ q)).image
      (fun q => q / q₀), f k ≤ ∑ k ∈ Finset.range M, f k := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro k hk
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hk
      have := Finset.mem_range.mp (Finset.mem_filter.mp hq).1
      exact Finset.mem_range.mpr (lt_of_le_of_lt (Nat.div_le_self q q₀) this)
    · intro k _ _; exact hf0 k
  refine le_trans step2 ?_
  have hsum : ∑ k ∈ Finset.range M, f k =
      (∑ k ∈ Finset.range M, (k.divisors.card : ℝ) / k) / q₀.totient := by
    rw [hf, Finset.sum_div]
  rw [hsum]
  apply div_le_div_of_nonneg_right _ hφ.le
  have hH0 : 0 ≤ ∑ d ∈ Finset.range M, (1 / (d : ℝ)) :=
    Finset.sum_nonneg fun d _ => by positivity
  calc ∑ k ∈ Finset.range M, (k.divisors.card : ℝ) / k
      = ∑ k ∈ Finset.range M, ∑ x ∈ k.divisorsAntidiagonal,
          (1 / (x.1 : ℝ)) * (1 / (x.2 : ℝ)) := Finset.sum_congr rfl fun k _ => card_div_eq k
    _ ≤ (∑ d ∈ Finset.range M, (1 / (d : ℝ))) ^ 2 := sum_le_sq M
    _ ≤ (1 + log (M : ℝ)) ^ 2 := pow_le_pow_left₀ hH0 (harmonic_bound M hM) 2

end OMA.Erdos5BFMH2

theorem OMA.solution : OMA.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_R1_H1_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 :=
  OMA.Erdos5BFMH2.h2
