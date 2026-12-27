import OMAReductions.R_Erdos264_erdos_264_parts_ii_R1_H2_R1

/-! Geometric bounds for the shifted factorial series and its perturbation. -/

private theorem tailBound (k : ℕ) (hk : 1 ≤ k) (c : ℝ) (hc : 0 ≤ c)
    (f : ℕ → ℝ) (hf : ∀ i, |f i| ≤ c / ((k+i).factorial : ℝ)) :
    Summable f ∧ |∑' i, f i| ≤ 2*c / (k.factorial : ℝ) := by
  let g := fun i : ℕ => c / (k.factorial : ℝ) * (1/2 : ℝ)^i
  have hg : Summable g :=
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left _
  have le (i : ℕ) : ‖f i‖ ≤ g i := by
    rw [Real.norm_eq_abs]
    apply (hf i).trans
    have h : k.factorial * 2^i ≤ (k+i).factorial := by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [← Nat.add_assoc, Nat.factorial_succ, pow_succ, ← mul_assoc, Nat.mul_comm (k+i+1)]
        exact Nat.mul_le_mul ih (by omega)
    unfold g
    rw [div_pow, one_pow, div_mul_div_comm, mul_one]
    exact div_le_div_of_nonneg_left hc (by positivity) (by exact_mod_cast h)
  have hs := Summable.of_nonneg_of_le (fun i => norm_nonneg (f i)) le hg
  refine ⟨hs.of_norm, ?_⟩
  rw [← Real.norm_eq_abs]
  apply (norm_tsum_le_tsum_norm hs).trans
  apply (hs.tsum_le_tsum le hg).trans
  unfold g
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num
  exact le_of_eq (by ring)

private theorem firstBound (a z B : ℝ) (ha : 0 < a) (hz : |z| ≤ B)
    (h : 16*B^2 ≤ a) (hb : 2*B ≤ a) :
    |a^2 * (1/a - 1/(a+z)) - z| ≤ 1/8 := by
  have hp : 0 < a+z := by linarith [(abs_le.mp hz).1]
  rw [show a^2 * (1/a - 1/(a+z)) - z = -(z^2)/(a+z) by field_simp; ring,
    abs_div, abs_neg, abs_of_nonneg (sq_nonneg z), abs_of_pos hp, div_le_iff₀ hp]
  nlinarith [(abs_le.mp hz).1, sq_le_sq.mpr (hz.trans (le_abs_self B))]

private theorem diffBound (a z B d : ℝ) (hd : 0 < d) (h : d ≤ a)
    (hz : |z| ≤ B) (hb : 2*B ≤ d) :
    |1/a - 1/(a+z)| ≤ (2*B/d)/a := by
  have ha : 0 < a := by linarith
  have hp : 0 < a+z := by linarith [(abs_le.mp hz).1]
  rw [show 1/a - 1/(a+z) = z/(a+z)/a by field_simp; ring,
    abs_div, abs_div, abs_of_pos ha, abs_of_pos hp]
  apply div_le_div_of_nonneg_right _ ha.le
  rw [div_le_div_iff₀ hp hd]
  have hB := (abs_nonneg z).trans hz
  nlinarith [mul_le_mul_of_nonneg_right hz hd.le,
    mul_le_mul_of_nonneg_left (show d ≤ 2*(a+z) by linarith [(abs_le.mp hz).1]) hB]

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_Erdos264_erdos_264_parts_ii_R1_H2_R1.H1 := by
  intro B N b hB _ hb x hx
  refine ⟨32*B^2, ?_⟩
  intro n hn
  let k := n+N
  let a : ℝ := k.factorial
  let d : ℝ := (k+1).factorial
  let u (i : ℕ) : ℝ := 1 / ((k+i).factorial : ℝ)
  let p (i : ℕ) : ℝ := 1 / (((i+N).factorial : ℝ) + b i)
  let v (i : ℕ) := p (i+n)
  have hz (i : ℕ) : |(b i : ℝ)| ≤ B := by exact_mod_cast (hb i).2
  have hk : 32 * B^2 ≤ k := hn.trans (Nat.le_add_right _ _)
  have hbk : 32 * B ≤ k := by nlinarith
  have hk1 : 1 ≤ k := by omega
  have ha : 0 < a := by unfold a; positivity
  have hd : 0 < d := by unfold d; positivity
  have hka : (k : ℝ) ≤ a := by unfold a; exact_mod_cast Nat.self_le_factorial k
  have had : a ≤ d := by unfold a d; exact_mod_cast Nat.factorial_le (Nat.le_succ k)
  have hk' : 32 * (B:ℝ)^2 ≤ k := by exact_mod_cast hk
  have hbk' : 32 * (B:ℝ) ≤ k := by exact_mod_cast hbk
  have hB' : (1:ℝ) ≤ B := by exact_mod_cast hB
  have hba : 2*(B:ℝ) ≤ a := by linarith
  have h0 : |a^2 * (u 0 - v 0) - b n| ≤ 1/8 := by
    simpa [u, v, p, a, k] using firstBound a (b n) B ha (hz n) (by linarith) hba
  have hu := (tailBound k hk1 1 (by norm_num) u (fun i => by
    unfold u
    exact le_of_eq (abs_of_nonneg (by positivity)))).1
  obtain ⟨hs, he⟩ := tailBound (k+1) (by omega) (2*B/d) (by positivity)
    (fun i => u (i+1) - v (i+1)) (by
      intro i
      unfold u v p
      rw [show k+(i+1) = k+1+i by omega, show i+1+n+N = k+1+i by omega]
      exact diffBound _ _ _ d hd (by
        unfold d
        exact_mod_cast Nat.factorial_le (Nat.le_add_right (k+1) i)) (hz _) (hba.trans had))
  have hv : Summable v := by
    apply (summable_nat_add_iff 1).mp
    simpa only [sub_sub_cancel] using ((summable_nat_add_iff 1).mpr hu).sub hs
  have hp : Summable p := (summable_nat_add_iff n).mp hv
  have ht := (tailBound (k+1+(k+1)) (by omega) 1 (by norm_num)
    (fun i => u (i+(k+2))) (by
      intro i
      unfold u
      rw [show k+(i+(k+2)) = k+1+(k+1)+i by omega]
      exact le_of_eq (abs_of_nonneg (by positivity)))).2
  have hd2 : 32*(B:ℝ)*a^2 ≤ d^2 := by
    have eq : d = ((k:ℝ)+1)*a := by simp [d, a, Nat.factorial_succ]
    rw [eq, mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  have h1 : a^2 * |∑' i, (u (i+1) - v (i+1))| ≤ 1/8 := by
    apply (mul_le_mul_of_nonneg_left he (sq_nonneg a)).trans
    change a^2 * (2*(2*B/d)/d) ≤ 1/8
    field_simp
    nlinarith
  have h2 : a^2 * |∑' i, u (i+(k+2))| ≤ 1/8 := by
    apply (mul_le_mul_of_nonneg_left ht (sq_nonneg a)).trans
    have hdd : d*d ≤ ((k+1+(k+1)).factorial : ℝ) := by
      unfold d
      exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _)
        (Nat.factorial_mul_factorial_dvd_factorial_add (k+1) (k+1))
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hB' (sq_nonneg a)]
  have hx' : x = ∑' i, p i := by
    rw [hx]
    simp [p]
  have hr : x - ∑ i ∈ Finset.range n, p i = ∑' i, v i := by
    rw [hx', ← hp.sum_add_tsum_nat_add n, add_sub_cancel_left]
  push_cast
  simp only [add_zero]
  change |a^2 * ((∑ i ∈ Finset.range (k+2), u i) -
    (x - ∑ i ∈ Finset.range n, p i)) - b n| < 1/2
  rw [hr]
  have eq : (∑ i ∈ Finset.range (k+2), u i) - ∑' i, v i =
      (u 0 - v 0) + (∑' i, (u (i+1) - v (i+1))) - ∑' i, u (i+(k+2)) := by
    rw [((summable_nat_add_iff 1).mpr hu).tsum_sub ((summable_nat_add_iff 1).mpr hv),
      hv.tsum_eq_zero_add]
    linarith [hu.sum_add_tsum_nat_add (k+2), hu.tsum_eq_zero_add]
  rw [eq]
  rw [← abs_of_nonneg (sq_nonneg a), ← abs_mul] at h1 h2
  rw [abs_lt]
  constructor <;> linarith [abs_le.mp h0, abs_le.mp h1, abs_le.mp h2]
