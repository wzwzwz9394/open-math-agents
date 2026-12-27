import OMAReductions.R_oeis_a350012_R1_H2_R1_H2_R1_H2_R1
open Finset

theorem oma_leaf_oeis_a350012_R1_H2_R1_H2_R1_H2_R1_H1 : ∀ m r : ℕ, 0 < m → m ∣ r^2+2 →
    ∃ a b : ℕ, a^2 + 2*b^2 = m ∨ a^2 + 2*b^2 = 2*m := by
  intro m r hm hdvd
  set k := Nat.sqrt m with hk
  by_cases hsq : k * k = m
  · exact ⟨k, 0, Or.inl (by rw [← hsq]; ring)⟩
  have hk1 : k * k < m := lt_of_le_of_ne (Nat.sqrt_le m) hsq
  have hk2 : m < (k+1)*(k+1) := Nat.lt_succ_sqrt m
  -- Thue pigeonhole on the grid [0,k]^2
  have hst : (Finset.Ico (0:ℤ) m).card < (range (k+1) ×ˢ range (k+1)).card := by
    rw [card_product, card_range, Int.card_Ico, sub_zero, Int.toNat_natCast]; exact hk2
  have hmaps : ∀ p ∈ range (k+1) ×ˢ range (k+1),
      (fun p : ℕ × ℕ => ((p.1:ℤ) - (r:ℤ) * p.2) % m) p ∈ Finset.Ico (0:ℤ) m := by
    intro p _
    simp only [Finset.mem_Ico]
    exact ⟨Int.emod_nonneg _ (by exact_mod_cast hm.ne'), Int.emod_lt_of_pos _ (by exact_mod_cast hm)⟩
  obtain ⟨p, hp, q, hq, hpq, hfpq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hst hmaps
  simp only [mem_product, mem_range] at hp hq
  have hdiv : (m:ℤ) ∣ ((p.1:ℤ) - q.1) - r * ((p.2:ℤ) - q.2) := by
    have h := Int.ModEq.dvd (show ((q.1:ℤ) - r * q.2) ≡ ((p.1:ℤ) - r * p.2) [ZMOD m] from hfpq.symm)
    have e : ((p.1:ℤ) - q.1) - r * ((p.2:ℤ) - q.2) = ((p.1:ℤ) - r * p.2) - ((q.1:ℤ) - r * q.2) := by ring
    rw [e]; exact h
  set x : ℤ := (p.1:ℤ) - q.1 with hx
  set y : ℤ := (p.2:ℤ) - q.2 with hy
  have hN : (m:ℤ) ∣ x^2 + 2*y^2 := by
    have h2 : (m:ℤ) ∣ (r:ℤ)^2 + 2 := by exact_mod_cast hdvd
    have e : x^2 + 2*y^2 = (x - r*y)*(x + r*y) + y^2 * ((r:ℤ)^2+2) := by ring
    rw [e]; exact dvd_add (dvd_mul_of_dvd_left hdiv _) (dvd_mul_of_dvd_right h2 _)
  have hp1 : (p.1:ℤ) ≤ k := by exact_mod_cast (by omega : p.1 ≤ k)
  have hp2 : (p.2:ℤ) ≤ k := by exact_mod_cast (by omega : p.2 ≤ k)
  have hq1 : (q.1:ℤ) ≤ k := by exact_mod_cast (by omega : q.1 ≤ k)
  have hq2 : (q.2:ℤ) ≤ k := by exact_mod_cast (by omega : q.2 ≤ k)
  have h0 : (0:ℤ) ≤ p.1 ∧ (0:ℤ) ≤ p.2 ∧ (0:ℤ) ≤ q.1 ∧ (0:ℤ) ≤ q.2 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> positivity
  have hxb : x^2 ≤ (k:ℤ)^2 := by
    have : 0 ≤ ((k:ℤ) - x) * ((k:ℤ) + x) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hyb : y^2 ≤ (k:ℤ)^2 := by
    have : 0 ≤ ((k:ℤ) - y) * ((k:ℤ) + y) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hpos : 0 < x^2 + 2*y^2 := by
    by_contra hle
    have sx := sq_nonneg x
    have sy := sq_nonneg y
    have hx0 : x = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linarith)
    have hy0 : y = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linarith)
    apply hpq
    have e1 : p.1 = q.1 := by have : (p.1:ℤ) = q.1 := by linarith
                              exact_mod_cast this
    have e2 : p.2 = q.2 := by have : (p.2:ℤ) = q.2 := by linarith
                              exact_mod_cast this
    exact Prod.ext e1 e2
  have hlt : x^2 + 2*y^2 < 3 * (m:ℤ) := by
    have : ((k*k : ℕ) : ℤ) < m := by exact_mod_cast hk1
    push_cast at this; nlinarith
  obtain ⟨c, hc⟩ := hN
  have hc0 : 0 < c := by
    by_contra h; push Not at h
    have : (m:ℤ) * c ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h
    linarith
  have hc3 : c < 3 := by
    by_contra h; push Not at h
    have : (m:ℤ) * 3 ≤ m * c := mul_le_mul_of_nonneg_left h (by positivity)
    linarith
  refine ⟨x.natAbs, y.natAbs, ?_⟩
  have ex : ((x.natAbs ^ 2 + 2 * y.natAbs ^ 2 : ℕ) : ℤ) = x^2 + 2*y^2 := by
    push_cast; rw [sq_abs, sq_abs]
  interval_cases c
  · left; have : ((x.natAbs ^ 2 + 2 * y.natAbs ^ 2 : ℕ) : ℤ) = (m:ℤ) := by rw [ex, hc]; ring
    exact_mod_cast this
  · right; have : ((x.natAbs ^ 2 + 2 * y.natAbs ^ 2 : ℕ) : ℤ) = ((2*m : ℕ):ℤ) := by rw [ex, hc]; push_cast; ring
    exact_mod_cast this
theorem OMA.solution : OMA.R_oeis_a350012_R1_H2_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a350012_R1_H2_R1_H2_R1_H2_R1.H1
  exact oma_leaf_oeis_a350012_R1_H2_R1_H2_R1_H2_R1_H1
