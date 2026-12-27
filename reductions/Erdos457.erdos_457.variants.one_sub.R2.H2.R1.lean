import OMAReductions.R_Erdos457_erdos_457_variants_one_sub_R2

namespace OMA.R_Erdos457_erdos_457_variants_one_sub_R2_H2_R1

open Filter Finset

/-- A scaled lower bound from the prime number theorem. -/
def H1 : Prop :=
  ∀ a b : ℝ, 0 ≤ b → b < a → a < 1 →
    ∀ᶠ x : ℝ in atTop, b * x < Chebyshev.theta (a * x)

/-- The distinct prime factors up to log² n account for at most a fixed
fraction of the log mass of the interval, counting each term separately. -/
def H2 : Prop :=
  ∃ b : ℝ, 0 ≤ b ∧ b < 1 ∧ ∀ᶠ n : ℕ in atTop,
    (∑ i ∈ Icc 1 ⌊Real.log n⌋₊,
      ∑ p ∈ Nat.primesLE ⌊Real.log n ^ 2⌋₊,
        if p ∣ n + i then Real.log p else 0) ≤ b * Real.log n ^ 2

theorem main : H1 → H2 → OMA.R_Erdos457_erdos_457_variants_one_sub_R2.H2 := by
  intro hθ hmass
  obtain ⟨b, hb, hb1, hsum⟩ := hmass
  let a := (1 + b) / 2
  have hba : b < a := by unfold a; linarith
  have ha : a < 1 := by unfold a; linarith
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr ha)
  have ham : ((m : ℝ) + 1) * a < m := by
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < m + 1)).mp hm
    nlinarith
  have ht : Tendsto (fun n : ℕ => Real.log n ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine ⟨m, ?_⟩
  filter_upwards [hsum, ht.eventually (hθ a b hb hba ha), ht.eventually (eventually_gt_atTop 0)]
    with n hn hlow hpos
  let x := Real.log n ^ 2
  change 0 < x at hpos
  change b * x < Chebyshev.theta (a * x) at hlow
  suffices hq : (Erdos457.q n (Real.log n) : ℝ) ≤ a * x by
    calc
      _ ≤ ((m : ℝ) + 1) * (a * x) := mul_le_mul_of_nonneg_left hq (by positivity)
      _ = ((m : ℝ) + 1) * a * x := (mul_assoc _ _ _).symm
      _ < _ := mul_lt_mul_of_pos_right ham hpos
  by_contra! hq
  rw [Chebyshev.theta_eq_sum_primesLE] at hlow
  rw [sum_comm] at hn
  apply (not_le_of_gt hlow)
  refine le_trans ?_ hn
  have hsub : Nat.primesLE ⌊a * x⌋₊ ⊆ Nat.primesLE ⌊x⌋₊ := by
    intro p hp
    obtain ⟨hl, hp'⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨hl.trans (Nat.floor_mono
      (mul_le_of_le_one_left hpos.le ha.le)), hp'⟩
  have hnn (p : ℕ) (hp : p ∈ Nat.primesLE ⌊x⌋₊) (i : ℕ) :
      0 ≤ if p ∣ n + i then Real.log p else 0 := by
    split
    · exact Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_le)
    · exact le_rfl
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub
    (fun p hp _ => sum_nonneg fun i _ => hnn p hp i))
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hl, hp'⟩ := Nat.mem_primesLE.mp hp
  have hlt : p < Erdos457.q n (Real.log n) := by
    have hle : (p : ℝ) ≤ a * x :=
      (Nat.le_floor_iff (mul_nonneg (hb.trans hba.le) hpos.le)).mp hl
    exact_mod_cast hle.trans_lt hq
  have hd : p ∣ ∏ i ∈ Icc 1 ⌊Real.log n⌋₊, (n + i) := by
    by_contra h
    exact (Nat.find_min _ hlt) ⟨hp', h⟩
  obtain ⟨i, hi, hdiv⟩ := (hp'.prime.dvd_finsetProd_iff (fun j => n + j)).mp hd
  exact le_trans (le_of_eq (if_pos hdiv).symm)
    (single_le_sum (f := fun j => if p ∣ n + j then Real.log p else 0)
      (fun j _ => hnn p (hsub hp) j) hi)

end OMA.R_Erdos457_erdos_457_variants_one_sub_R2_H2_R1
