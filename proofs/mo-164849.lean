import OMAStatements.S_mo_164849

/-!
Proof for https://mathoverflow.net/questions/164849 (Mikhail Gaichenkov).
Credit: @SimonkingCat

Split a word at the first jump. On a single pair only the two distinguished
labels contribute to the discrete Laplacian. Reflection about the half-site
-1/2 takes care of ties. The nonnegative time increments on the half-line
lead to a bounded harmonic limit, hence to the exact limiting mean.
-/

open Filter Finset OMA.S_mo_164849
open scoped Topology

noncomputable section

namespace ParticleMixing

variable {n : ℕ}

lemma avg_zero (x : Config n) (f : Config n → ℝ) : average 0 x f = f x := by
  simp [average, finish]

lemma avg_succ (x : Config n) (t : ℕ) (f : Config n → ℝ) :
    average (t+1) x f =
      (∑ i : Fin n, (average t (jump x i true) f + average t (jump x i false) f)) /
        (2 * (n : ℝ)) := by
  unfold average
  rw [← (Fin.consEquiv (n := t) (fun _ => Move n)).sum_comp
    (fun w => f (finish (t+1) x w)), Fintype.sum_prod_type, Fintype.sum_prod_type]
  have ht (a : Move n) (w : Fin t → Move n) :
      Fin.tail ((Fin.consEquiv (n := t) (fun _ => Move n)) (a, w)) = w := by
    funext k
    simp [Fin.tail]
  simp only [Fintype.sum_bool, finish, ht, Fin.consEquiv_apply, Fin.cons_zero,
    ← add_div, ← Finset.sum_div, div_div, pow_succ]

lemma heat (hn : 0 < n) (x : Config n) (m t : ℕ) :
    2 * (n : ℝ) * (invCDF (t+1) x m - invCDF t x m) =
      ∑ i : Fin n, (invCDF t (jump x i true) m + invCDF t (jump x i false) m -
        2 * invCDF t x m) := by
  have h : 2 * (n : ℝ) ≠ 0 := by positivity
  unfold invCDF
  rw [avg_succ, mul_sub, mul_div_cancel₀ _ h, sum_sub_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

lemma two_labels (i j : Fin n) (hij : i ≠ j) (x : Config n) (q : ℤ → ℝ) :
    (∑ k : Fin n, (q (jump x k true j - jump x k true i) +
        q (jump x k false j - jump x k false i))) =
      2 * (q (x j - x i - 1) + q (x j - x i + 1) +
        ((n : ℝ) - 2) * q (x j - x i)) := by
  let z := x j - x i
  let δ := q (z-1) + q (z+1) - 2 * q z
  have h (k : Fin n) :
      q (jump x k true j - jump x k true i) + q (jump x k false j - jump x k false i) =
        (2 * q z + (if i = k then δ else 0)) + (if j = k then δ else 0) := by
    by_cases hi : i = k
    · subst k
      simp only [jump, if_true, if_false, hij.symm, Bool.false_eq_true, δ, z,
        show x j - (x i + 1) = x j - x i - 1 by omega,
        show x j - (x i + -1) = x j - x i + 1 by omega]
      ring
    by_cases hj : j = k
    · subst k
      simp only [jump, if_true, if_false, hij, Bool.false_eq_true, δ, z,
        show x j + 1 - x i = x j - x i + 1 by omega,
        show x j + -1 - x i = x j - x i - 1 by omega]
      ring
    simp [jump, hi, hj, z, two_mul]
  simp_rw [h]
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    sum_ite_eq, mem_univ, if_true, δ, z]
  ring

lemma crossing (hn : 0 < n) (i j : Fin n) (hij : i ≠ j) (t : ℕ) (x : Config n) :
    average t x (fun y => if y j < y i then 1 else 0) = gapHeat n t (x j - x i) := by
  induction t generalizing x with
  | zero => simp [avg_zero, gapHeat, sub_neg]
  | succ t ih =>
    rw [avg_succ]
    simp_rw [ih]
    rw [two_labels i j hij x (gapHeat n t), gapHeat]
    have hn' : (n : ℝ) ≠ 0 := by positivity
    field_simp

lemma mean_eq (hn : 0 < n) (x : Config n) (t : ℕ) :
    invMean t x = ∑ p ∈ pairs n, gapHeat n t (x p.2 - x p.1) := by
  unfold invMean average inversions
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [sum_comm, Finset.sum_div]
  refine sum_congr rfl fun p hp => ?_
  exact crossing hn p.1 p.2 (ne_of_lt (mem_filter.mp hp).2) t x

lemma finite_speed (n t : ℕ) (z : ℤ) (hz : (t : ℤ) ≤ z) :
    gapHeat n t z = 0 := by
  induction t generalizing z with
  | zero => simpa [gapHeat] using hz
  | succ t ih =>
    rw [gapHeat, ih _ (by omega), ih _ (by omega), ih _ (by omega)]
    simp

lemma first_cross (n : ℕ) (t : ℕ) :
    gapHeat n (t+1) (t : ℤ) = (1 / (n : ℝ)) ^ (t+1) := by
  induction t with
  | zero => norm_num [gapHeat]
  | succ t ih =>
    rw [gapHeat, finite_speed n (t+1) (↑(t+1) + 1) (by omega),
      finite_speed n (t+1) (↑(t+1)) (by omega), show (↑(t+1) : ℤ) - 1 = t by omega, ih,
      pow_succ _ (t+1)]
    ring

lemma gap_nonneg (hn : 2 ≤ n) (t : ℕ) (z : ℤ) : 0 ≤ gapHeat n t z := by
  have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
  induction t generalizing z with
  | zero => simp only [gapHeat]; split <;> norm_num
  | succ t ih =>
    rw [gapHeat]
    exact div_nonneg (add_nonneg (add_nonneg (ih _) (ih _))
      (mul_nonneg (sub_nonneg.mpr h) (ih _))) (by positivity)

lemma reflect (hn : 0 < n) (t : ℕ) (z : ℤ) :
    gapHeat n t (-1-z) = 1 - gapHeat n t z := by
  induction t generalizing z with
  | zero => simp only [gapHeat]; split_ifs <;> first | omega | norm_num
  | succ t ih =>
    simp only [gapHeat]
    rw [show -1-z-1 = -1-(z+1) by omega,
      show -1-z+1 = -1-(z-1) by omega, ih, ih, ih]
    have h : (n : ℝ) ≠ 0 := by positivity
    field_simp
    ring

lemma boundary (hn : 0 < n) (t : ℕ) :
    gapHeat n (t+1) 0 =
      (1 + gapHeat n t 1 + ((n : ℝ) - 3) * gapHeat n t 0) / n := by
  rw [gapHeat, show (0:ℤ)-1 = -1-0 by omega, reflect hn, zero_add]
  ring

lemma time_step (hn : 3 ≤ n) (t : ℕ) (z : ℤ) (hz : 0 ≤ z) :
    gapHeat n t z ≤ gapHeat n (t+1) z := by
  have h : (3 : ℝ) ≤ n := by exact_mod_cast hn
  induction t generalizing z with
  | zero =>
    rw [gapHeat, if_neg (not_lt.mpr hz)]
    exact gap_nonneg (by omega) _ _
  | succ t ih =>
    by_cases h0 : z = 0
    · subst z
      conv_lhs => rw [boundary (by omega) t]
      conv_rhs => rw [boundary (by omega) (t+1)]
      exact div_le_div_of_nonneg_right
        (add_le_add (add_le_add le_rfl (ih 1 (by omega)))
          (mul_le_mul_of_nonneg_left (ih 0 le_rfl) (by linarith))) (by positivity)
    conv_lhs => rw [gapHeat]
    conv_rhs => rw [gapHeat]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact add_le_add (add_le_add (ih _ (by omega)) (ih _ (by omega)))
      (mul_le_mul_of_nonneg_left (ih _ hz) (by linarith))

def profile (n : ℕ) (z : ℤ) : ℝ := ⨆ t : ℕ, gapHeat n t z

lemma gap_le_one (hn : 2 ≤ n) (t : ℕ) (z : ℤ) : gapHeat n t z ≤ 1 := by
  have h := gap_nonneg hn t (-1-z)
  rw [reflect (by omega)] at h
  linarith

lemma conv (hn : 3 ≤ n) (z : ℤ) (hz : 0 ≤ z) :
    Tendsto (fun t => gapHeat n t z) atTop (𝓝 (profile n z)) := by
  apply tendsto_atTop_ciSup (monotone_nat_of_le_succ fun t => time_step hn t z hz)
  exact ⟨1, by rintro _ ⟨t, rfl⟩; exact gap_le_one (by omega) t z⟩

lemma harmonic (hn : 3 ≤ n) (z : ℤ) (hz : 0 ≤ z) :
    profile n (z+1) - profile n z = 2 * profile n 0 - 1 := by
  have hn' : (n : ℝ) ≠ 0 := by
    have : 0 < n := by omega
    positivity
  have start : profile n 1 - profile n 0 = 2 * profile n 0 - 1 := by
    have a := conv hn 0 le_rfl
    have b := conv hn 1 (by omega)
    have c : Tendsto (fun t => gapHeat n (t+1) 0) atTop
        (𝓝 ((1 + profile n 1 + ((n : ℝ) - 3) * profile n 0) / n)) := by
      simp_rw [boundary (by omega : 0 < n)]
      exact ((tendsto_const_nhds.add b).add (tendsto_const_nhds.mul a)).div_const _
    have e := tendsto_nhds_unique (a.comp (tendsto_add_atTop_nat 1)) c
    field_simp at e
    linarith
  suffices h : ∀ k : ℕ, profile n ((k : ℤ)+1) - profile n k = 2 * profile n 0 - 1 by
    simpa [Int.toNat_of_nonneg hz] using h z.toNat
  intro k
  induction k with
  | zero => simpa using start
  | succ k ih =>
    have a := conv hn (k : ℤ) (by omega)
    have b := conv hn ((k : ℤ)+1) (by omega)
    have c := conv hn ((k : ℤ)+1+1) (by omega)
    have d : Tendsto (fun t => gapHeat n (t+1) ((k : ℤ)+1)) atTop
        (𝓝 ((profile n k + profile n ((k : ℤ)+1+1) +
          ((n : ℝ)-2) * profile n ((k : ℤ)+1)) / n)) := by
      simp only [gapHeat, add_sub_cancel_right]
      exact ((a.add c).add (tendsto_const_nhds.mul b)).div_const _
    have e := tendsto_nhds_unique (b.comp (tendsto_add_atTop_nat 1)) d
    field_simp at e
    push_cast
    linarith

lemma equilibrium (hn : 3 ≤ n) (z : ℤ) (hz : 0 ≤ z) : profile n z = 1/2 := by
  let slope := 2 * profile n 0 - 1
  have aff (k : ℕ) : profile n (k : ℤ) = profile n 0 + k * slope := by
    induction k with
    | zero => simp
    | succ k ih =>
      push_cast
      have h : profile n ((k : ℤ)+1) - profile n k = slope :=
        harmonic hn _ (by omega)
      linarith
  have bounds (k : ℕ) : 0 ≤ profile n (k : ℤ) ∧ profile n (k : ℤ) ≤ 1 := by
    have h := conv hn (k : ℤ) (by omega)
    exact ⟨ge_of_tendsto' h (fun t => gap_nonneg (by omega) t _),
      le_of_tendsto' h (fun t => gap_le_one (by omega) t _)⟩
  have zeroSlope : slope = 0 := by
    by_contra h
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / |slope|)
    have hk' := (div_lt_iff₀ (abs_pos.mpr h)).mp hk
    have h0 : 0 ≤ profile n 0 ∧ profile n 0 ≤ 1 := by simpa using bounds 0
    rw [← abs_of_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k), ← abs_mul,
      eq_sub_of_add_eq' (aff k).symm] at hk'
    have : |profile n (k : ℤ) - profile n 0| ≤ 1 := abs_le.mpr
      ⟨by linarith [(bounds k).1, h0.2], by linarith [(bounds k).2, h0.1]⟩
    exact (not_lt.mpr this) hk'
  have e := aff z.toNat
  rw [Int.toNat_of_nonneg hz, zeroSlope, mul_zero, add_zero] at e
  unfold slope at zeroSlope
  linarith

lemma relaxation (hn : 3 ≤ n) (x : Config n) (hx : StrictMono x) :
    Monotone (fun t => invMean t x) ∧
    Tendsto (fun t => invMean t x) atTop (𝓝 (((pairs n).card : ℝ) / 2)) := by
  have gap (p) (hp : p ∈ pairs n) : 0 ≤ x p.2 - x p.1 :=
    sub_nonneg.mpr (hx (mem_filter.mp hp).2).le
  simp_rw [mean_eq (by omega : 0 < n)]
  constructor
  · exact monotone_nat_of_le_succ (fun t => sum_le_sum fun p hp => time_step hn t _ (gap p hp))
  · have e : ((pairs n).card : ℝ) / 2 = ∑ _p ∈ pairs n, (1/2 : ℝ) := by
      rw [sum_const, nsmul_eq_mul]; ring
    rw [e]
    apply tendsto_finsetSum
    intro p hp
    rw [← equilibrium hn _ (gap p hp)]
    exact conv hn _ (gap p hp)

lemma word_mass (n t : ℕ) :
    (∑ _w : Fin t → Move n, (1 : ℝ)) = (2 * (n : ℝ)) ^ t := by
  simp [Move, mul_comm]

lemma empty_law (hn : 0 < n) (x : Config n) (t : ℕ) (h : invMean t x = 0)
    (m : ℕ) : invCDF t x m = 1 := by
  have hpos : 0 < (2 * (n : ℝ)) ^ t := by positivity
  unfold invMean average at h
  have hsum := (div_eq_zero_iff.mp h).resolve_right hpos.ne'
  have hzero := (sum_eq_zero_iff_of_nonneg (fun w _ =>
    Nat.cast_nonneg (α := ℝ) (inversions (finish t x w)))).mp hsum
  unfold invCDF average
  rw [div_eq_iff hpos.ne', one_mul, ← word_mass]
  apply sum_congr rfl
  intro w hw
  have hw0 : inversions (finish t x w) = 0 := by exact_mod_cast hzero w hw
  simp [hw0]

lemma nonempty_law (hn : 0 < n) (x : Config n) (t : ℕ) (h : 0 < invMean t x) :
    invCDF t x 0 < 1 := by
  have hpos : 0 < (2 * (n : ℝ)) ^ t := by positivity
  have bad : ∃ w : Fin t → Move n, 0 < inversions (finish t x w) := by
    by_contra! he
    have hz (w : Fin t → Move n) : inversions (finish t x w) = 0 :=
      Nat.eq_zero_of_le_zero (he w)
    simp [invMean, average, hz] at h
  obtain ⟨w, hw⟩ := bad
  unfold invCDF average
  rw [div_lt_iff₀ hpos, one_mul, ← word_mass]
  refine sum_lt_sum ?_ ⟨w, mem_univ w, by simp [hw.ne']⟩
  intro u _
  by_cases hu : inversions (finish t x u) = 0 <;> simp [hu]

def spaced (n g : ℕ) : Config n := fun i => (i.val : ℤ) * g

lemma spacing (g : ℕ) {i j : Fin n} (h : i < j) :
    (g : ℤ) ≤ spaced n g j - spaced n g i := by
  have hh : (1 : ℤ) ≤ (j.val : ℤ) - i.val := by omega
  unfold spaced
  rw [← sub_mul]
  simpa using mul_le_mul_of_nonneg_right hh (Int.natCast_nonneg g)

lemma ordered (n g : ℕ) (hg : 0 < g) : StrictMono (spaced n g) := by
  intro i j hij
  exact sub_pos.mp (lt_of_lt_of_le (by exact_mod_cast hg) (spacing g hij))

lemma before (hn : 0 < n) (g t : ℕ) (ht : t ≤ g) (m : ℕ) :
    invCDF t (spaced n g) m = 1 := by
  apply empty_law hn
  rw [mean_eq hn]
  refine sum_eq_zero fun p hp => finite_speed n t _ ?_
  exact le_trans (Int.ofNat_le.mpr ht) (spacing g (mem_filter.mp hp).2)

lemma after (hn : 2 ≤ n) (g : ℕ) : invCDF (g+1) (spaced n g) 0 < 1 := by
  have hn' : 0 < n := by omega
  apply nonempty_law hn'
  rw [mean_eq hn']
  apply sum_pos' (fun _ _ => gap_nonneg hn _ _)
  let p : Fin n × Fin n := (⟨0, by omega⟩, ⟨1, by omega⟩)
  refine ⟨p, mem_filter.mpr ⟨mem_univ _, by show (0 : ℕ) < 1; decide⟩, ?_⟩
  have e : spaced n g p.2 - spaced n g p.1 = g := by simp [spaced, p]
  rw [e, first_cross]
  positivity

end ParticleMixing

open ParticleMixing

theorem OMA.solution : type_of% @OMA.S_mo_164849.main := by
  intro n hn
  refine ⟨fun x m => ⟨avg_zero x _, heat hn x m⟩, mean_eq hn, relaxation, ?_⟩
  intro hn2 g hg
  refine ⟨spaced n g, spaced n (g+1), ordered n g hg, ordered n (g+1) (by omega),
    fun t ht m => ⟨before hn g t ht m, before hn (g+1) t (by omega) m⟩, ?_⟩
  rw [before hn (g+1) (g+1) le_rfl 0]
  exact after hn2 g

end
