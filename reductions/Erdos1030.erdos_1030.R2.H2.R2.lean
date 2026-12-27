import OMAReductions.R_Erdos1030_erdos_1030_R2

/-!
# From growth on multiples and slow decrease to consecutive Ramsey ratios

Write A(n) = log R(n,n). We first prove the elementary Ramsey estimates in H1.
H2 asks for a lower bound only along multiples of each sufficiently large block
size k. The threshold for the multiplier may depend on k. Applying the bound
at a block size near the limsup and rounding down gives convergence of A(n)/n.

H3 is the one-sided slow decrease condition for the first differences of A.
A large difference persists to its right, and a small one to its left. On both
sides we use secant slopes over intervals of length proportional to n. This
recovers the limit of the differences without assuming a rate for A(n)/n.
-/

namespace OMA.R_Erdos1030_erdos_1030_R2_H2_R2

open Filter SimpleGraph
open scoped Topology

/-- Monotonicity and elementary exponential bounds, proved below. -/
def H1 : Prop :=
  Monotone (fun n : ℕ => classicalRamsey n n) ∧
    ∀ n : ℕ, 3 ≤ n → 0 < classicalRamsey n n ∧ classicalRamsey n n ≤ 4 ^ n

/-- Arbitrarily small loss in log growth per vertex of the forbidden clique
when a large clique parameter is multiplied by a sufficiently large integer. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
    (m : ℝ) * (Real.log (classicalRamsey k k : ℝ) - ε * k) ≤
      Real.log (classicalRamsey (m * k) (m * k) : ℝ)

/-- Within some fixed fractional window, a log increment cannot drop by ε.
There is no restriction here on how much it can increase. -/
def H3 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ d : ℕ, 0 < d ∧ ∀ᶠ n : ℕ in atTop,
    ∀ m : ℕ, n ≤ m → d * (m - n) ≤ n →
      Real.log (classicalRamsey (n + 1) (n + 1) : ℝ) -
        Real.log (classicalRamsey n n : ℝ) ≤
      Real.log (classicalRamsey (m + 1) (m + 1) : ℝ) -
        Real.log (classicalRamsey m m : ℝ) + ε

lemma elementary_bounds : H1 := by
  let S (k : ℕ) := {n : ℕ | ∀ G : SimpleGraph (Fin n),
    ¬ (G.CliqueFree k ∧ Gᶜ.CliqueFree k)}
  have heq (k : ℕ) : classicalRamsey k k = sInf (S k) := by
    simp only [S, classicalRamsey, graphRamsey, not_and_or,
      SimpleGraph.not_cliqueFree_iff_top_isContained]
  have hm (k : ℕ) : (k + k).choose k ∈ S k :=
    R_Erdos1030_erdos_1030_R2.forcesClique_choose_offdiag k k
  constructor
  · intro k l hkl
    change classicalRamsey k k ≤ classicalRamsey l l
    rw [heq, heq]
    have hl : sInf (S l) ∈ S l := Nat.sInf_mem ⟨_, hm l⟩
    apply Nat.sInf_le
    intro G hG
    exact hl G ⟨hG.1.mono hkl, hG.2.mono hkl⟩
  · intro n hn
    refine ⟨lt_of_le_of_lt (Nat.zero_le _)
      (R_Erdos1030_erdos_1030_R2.erdos_1947_lower_bound hn), ?_⟩
    rw [heq]
    calc
      sInf (S n) ≤ (n + n).choose n := Nat.sInf_le (hm n)
      _ ≤ 2 ^ (n + n) := Nat.choose_le_two_pow _ _
      _ = 4 ^ n := by rw [← two_mul, pow_mul]; norm_num

/-- Propagate a near-maximal growth exponent from a fixed block to all large
indices. The final incomplete block costs at most one block in the exponent. -/
lemma growth_limit (f : ℕ → ℝ) (C : ℝ)
    (hb : ∀ n : ℕ, 3 ≤ n → 0 ≤ f n ∧ f n ≤ (n : ℝ) * C)
    (hmono : ∀ i j : ℕ, 3 ≤ i → i ≤ j → f i ≤ f j)
    (hblock : ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
      (m : ℝ) * (f k - ε * k) ≤ f (m * k)) :
    ∃ L : ℝ, Tendsto (fun n : ℕ => f n / n) atTop (𝓝 L) := by
  let u (n : ℕ) := f n / n
  have hu : IsBoundedUnder (· ≤ ·) atTop u := by
    apply isBoundedUnder_of_eventually_le (a := C)
    filter_upwards [eventually_ge_atTop 3] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    exact (div_le_iff₀ hn').mpr (by rw [mul_comm]; exact (hb n hn).2)
  have hl : IsBoundedUnder (· ≥ ·) atTop u := by
    refine ⟨0, ?_⟩
    change ∀ᶠ n : ℕ in atTop, 0 ≤ u n
    filter_upwards [eventually_ge_atTop 3] with n hn
    exact div_nonneg (hb n hn).1 (Nat.cast_nonneg _)
  let L := limsup u atTop
  refine ⟨L, tendsto_order.mpr ⟨?_, fun _ h => eventually_lt_of_limsup_lt h hu⟩⟩
  intro b hbL
  by_cases hneg : b < 0
  · filter_upwards [eventually_ge_atTop 3] with n hn
    exact hneg.trans_le (div_nonneg (hb n hn).1 (Nat.cast_nonneg _))
  let ε := (L - b) / 3
  have he : 0 < ε := by dsimp [ε]; linarith
  have hfreq : ∃ᶠ k in atTop, b + ε < u k :=
    frequently_lt_of_lt_limsup hl.isCoboundedUnder_le (by change b + ε < L; dsimp [ε]; linarith)
  obtain ⟨k, hk, hk3, hmul⟩ :=
    (hfreq.and_eventually ((eventually_ge_atTop 3).and (hblock ε he))).exists
  have hk0 : 0 < k := by omega
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk0
  have hgap : 0 < f k - ε * k - b * k := by
    have := (lt_div_iff₀ hkr).mp hk
    linarith
  obtain ⟨M, hM⟩ := eventually_atTop.1 hmul
  obtain ⟨T, hT⟩ := exists_nat_gt (b * k / (f k - ε * k - b * k))
  filter_upwards [eventually_ge_atTop ((M + T + 1) * k)] with n hn
  let m := n / k
  have hm : M + T + 1 ≤ m := (Nat.le_div_iff_mul_le hk0).2 hn
  have hmk : m * k ≤ n := Nat.div_mul_le_self n k
  have hmk3 : 3 ≤ m * k := hk3.trans (Nat.le_mul_of_pos_left k (by omega))
  have hnr : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have ht : b * k < (m : ℝ) * (f k - ε * k - b * k) :=
    (div_lt_iff₀ hgap).mp (hT.trans_le (by exact_mod_cast (show T ≤ m by omega)))
  have hround : (n : ℝ) ≤ (m : ℝ) * k + k := by
    exact_mod_cast (Nat.lt_div_mul_add (a := n) hk0).le
  have hlow := (hM m (by omega)).trans (hmono _ _ hmk3 hmk)
  apply (lt_div_iff₀ hnr).mpr
  linarith only [ht, hlow, mul_le_mul_of_nonneg_left hround (le_of_not_gt hneg)]

/-- Uniform secant estimates on intervals [a,b] whose length t controls a+b. -/
lemma secant_bounds (f : ℕ → ℝ) (L : ℝ)
    (hlim : Tendsto (fun n : ℕ => f n / n) atTop (𝓝 L))
    (C : ℕ) (hC : 0 < C) (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ a b t : ℕ, N ≤ a → a + t = b → a + b ≤ C * t →
      (L - ε) * t < f b - f a ∧ f b - f a < (L + ε) * t := by
  let η : ℝ := ε / C
  have hCr : (0 : ℝ) < C := by exact_mod_cast hC
  have hη : 0 < η := div_pos he hCr
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim η hη
  have herr (n : ℕ) (hn : N + 1 ≤ n) :
      (L - η) * n < f n ∧ f n < (L + η) * n := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hh := hN n (by omega)
    rw [Real.dist_eq, abs_lt] at hh
    exact ⟨(lt_div_iff₀ hn').mp (by linarith), (div_lt_iff₀ hn').mp (by linarith)⟩
  refine ⟨N + 1, ?_⟩
  intro a b t ha hab hsize
  have hsize' : (a : ℝ) + b ≤ (C : ℝ) * t := by exact_mod_cast hsize
  have hcost : η * ((a : ℝ) + b) ≤ ε * t := by
    calc
      _ ≤ η * (C * (t : ℝ)) := mul_le_mul_of_nonneg_left hsize' hη.le
      _ = ε * t := by rw [← mul_assoc, div_mul_cancel₀ ε hCr.ne']
  have hlen : (a : ℝ) + t = b := by exact_mod_cast hab
  have ha' := herr a ha
  have hb' := herr b (by omega)
  constructor <;> linarith only [ha'.1, ha'.2, hb'.1, hb'.2, hcost, congrArg (L * ·) hlen]

/-- A one-sided Tauberian lemma. The same window condition gives an upper
bound via the next t increments and a lower bound via the preceding t. -/
lemma increment_limit (f : ℕ → ℝ) (L : ℝ)
    (hlim : Tendsto (fun n : ℕ => f n / n) atTop (𝓝 L))
    (hslow : ∀ ε : ℝ, 0 < ε → ∃ d : ℕ, 0 < d ∧ ∀ᶠ n : ℕ in atTop,
      ∀ m : ℕ, n ≤ m → d * (m - n) ≤ n →
        f (n + 1) - f n ≤ f (m + 1) - f m + ε) :
    Tendsto (fun n : ℕ => f (n + 1) - f n) atTop (𝓝 L) := by
  apply Metric.tendsto_atTop.mpr
  intro ε he
  obtain ⟨d, hd, hwin⟩ := hslow (ε / 2) (half_pos he)
  obtain ⟨K, hK⟩ := eventually_atTop.mp hwin
  obtain ⟨N, hN⟩ := secant_bounds f L hlim (4 * (d + 1) + 1) (by omega)
    (ε / 2) (half_pos he)
  refine ⟨2 * (N + K + d + 1), ?_⟩
  intro n hn
  let t := n / (d + 1)
  have ht : 0 < t := Nat.div_pos (by omega) (by omega)
  have htr : (0 : ℝ) < t := by exact_mod_cast ht
  have hdt : d * t + t ≤ n := by
    simpa only [Nat.add_mul, Nat.one_mul] using Nat.mul_div_le n (d + 1)
  have hleft : N + K ≤ n - t := by
    have : t ≤ d * t := Nat.le_mul_of_pos_left t hd
    omega
  have hsize : n + (n + t) ≤ (4 * (d + 1) + 1) * t := by
    have hlt : n < (d + 1) * (t + 1) := Nat.lt_mul_div_succ n (by omega)
    have hle : d + 1 ≤ (d + 1) * t := Nat.le_mul_of_pos_right _ ht
    rw [Nat.mul_add, Nat.mul_one] at hlt
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    omega
  have hback := (hN (n - t) n t (by omega) (by omega) (by omega)).1
  have hfwd := (hN n (n + t) t (by omega) rfl hsize).2
  have hprev : f n - f (n - t) ≤ (t : ℝ) * (f (n + 1) - f n + ε / 2) := by
    rw [← Finset.sum_Ico_sub f (Nat.sub_le n t)]
    calc
      _ ≤ ∑ _i ∈ Finset.Ico (n - t) n, (f (n + 1) - f n + ε / 2) := by
        apply Finset.sum_le_sum
        intro i hi
        obtain ⟨hi₁, hi₂⟩ := Finset.mem_Ico.mp hi
        exact hK i (by omega) n hi₂.le
          ((Nat.mul_le_mul_left d (show n - i ≤ t by omega)).trans (by omega))
      _ = _ := by
        rw [Finset.sum_const, Nat.card_Ico, show n - (n - t) = t by omega, nsmul_eq_mul]
  have hnext : (t : ℝ) * (f (n + 1) - f n - ε / 2) ≤ f (n + t) - f n := by
    rw [← Finset.sum_Ico_sub f (Nat.le_add_right n t)]
    calc
      _ = ∑ _i ∈ Finset.Ico n (n + t), (f (n + 1) - f n - ε / 2) := by
        rw [Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i hi
        obtain ⟨hi₁, hi₂⟩ := Finset.mem_Ico.mp hi
        exact sub_le_iff_le_add.mpr (hK n (by omega) i hi₁
          ((Nat.mul_le_mul_left d (show i - n ≤ t by omega)).trans (by omega)))
  rw [Real.dist_eq, abs_lt]
  constructor
  · apply lt_of_mul_lt_mul_left _ htr.le
    linarith only [hback, hprev]
  · apply lt_of_mul_lt_mul_left _ htr.le
    linarith only [hfwd, hnext]

theorem main : H1 → H2 → H3 → OMA.R_Erdos1030_erdos_1030_R2.H2 := by
  intro hbounds hblock hslow
  obtain ⟨hmono, hb⟩ := hbounds
  let f (n : ℕ) := Real.log (classicalRamsey n n : ℝ)
  have hpos (n : ℕ) (hn : 3 ≤ n) : (0 : ℝ) < classicalRamsey n n := by
    exact_mod_cast (hb n hn).1
  have hgrowth (n : ℕ) (hn : 3 ≤ n) :
      0 ≤ f n ∧ f n ≤ (n : ℝ) * Real.log 4 := by
    refine ⟨Real.log_natCast_nonneg _, ?_⟩
    rw [← Real.log_pow]
    exact Real.log_le_log (hpos n hn) (by exact_mod_cast (hb n hn).2)
  have hfmono (i j : ℕ) (hi : 3 ≤ i) (hij : i ≤ j) : f i ≤ f j :=
    Real.log_le_log (hpos i hi) (by exact_mod_cast hmono hij)
  obtain ⟨L, hL⟩ := growth_limit f (Real.log 4) hgrowth hfmono hblock
  have hinc := increment_limit f L hL hslow
  refine ⟨Real.exp L, (Real.continuous_exp.continuousAt.tendsto.comp hinc).congr' ?_⟩
  filter_upwards [eventually_ge_atTop 3] with n hn
  dsimp [Function.comp, f]
  rw [Real.exp_sub, Real.exp_log (hpos (n + 1) (by omega)), Real.exp_log (hpos n hn)]

end OMA.R_Erdos1030_erdos_1030_R2_H2_R2
