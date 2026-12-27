import FormalConjectures.Wikipedia.AlgebraicNormality

-- Reduction AlgebraicNormality.irrational_algebraic_absolutely_normal.R2
-- Credit: @ururk

/-!
# A scalar criterion for absolute normality

Separate convergence with an unspecified limit from a one-sided recurrence
test on a positive fraction of residue classes. Neither test mentions
words or intervals.

If A is the supremum of the limits and 1/2 < t < A, the mean over all
residues is at most A - δ(t) * (A - t), contradicting the choice of A.
Negating the point gives the lower bound.

For B = b^k, a translation by j / (B - 1) is fixed modulo one by B.
A difference of fractional parts plus the shift counts visits below a
grid point. Recombine the k residue classes and refine the grid.

The converse follows from a telescoping identity for digit sums.
Simple normality in all bases already implies both tests.
-/

open AlgebraicNormality NormalNumber Filter Topology Finset

namespace OMA.R_AlgebraicNormality_irrational_algebraic_absolutely_normal_R2

/-- Convergence of one real average, with no specification of its value. -/
def H1 : Prop :=
  ∀ B : ℕ, 2 ≤ B → ∀ y : ℝ, IsIrrationalAlgebraic y → ∃ c : ℝ,
    Tendsto (fun n : ℕ => (∑ i ∈ range n, Int.fract ((B : ℝ) ^ i * y)) / (n : ℝ))
      atTop (𝓝 c)

/-- For each threshold above one half, some positive proportion of classes
must have prefix averages below the threshold infinitely often.
The modulus may depend on the point, the base and the threshold.
The return times may depend on the individual residue class. -/
def H2 : Prop :=
  ∀ t : ℝ, 1 / 2 < t → ∃ δ : ℝ, 0 < δ ∧
    ∀ b : ℕ, 2 ≤ b → ∀ x : ℝ, IsIrrationalAlgebraic x →
      ∃ k : ℕ, 0 < k ∧ ∃ G : Finset ℕ, G ⊆ range k ∧ δ * k ≤ (G.card : ℝ) ∧
        ∀ r ∈ G, ∃ᶠ n : ℕ in atTop,
          (∑ i ∈ range n, Int.fract ((b : ℝ) ^ (k * i + r) * x)) / (n : ℝ) < t

lemma along_multiples {k : ℕ} (f a : ℕ → ℝ)
    (h : ∀ r < k, Tendsto
      (fun n : ℕ => (∑ i ∈ range n, f (k * i + r)) / (n : ℝ)) atTop (𝓝 (a r))) :
    Tendsto (fun m : ℕ => (∑ i ∈ range (k * m), f i) / ((k * m : ℕ) : ℝ))
      atTop (𝓝 ((∑ r ∈ range k, a r) / (k : ℝ))) := by
  have hsplit (m : ℕ) : ∑ i ∈ range (k * m), f i =
      ∑ r ∈ range k, ∑ i ∈ range m, f (k * i + r) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ, sum_range_add, ih, ← sum_add_distrib]
      exact sum_congr rfl fun r _ => (sum_range_succ (fun i => f (k * i + r)) m).symm
  have H := (tendsto_finsetSum (range k) (fun r hr => h r (mem_range.mp hr))).div_const (k : ℝ)
  refine H.congr' (.of_forall fun m => ?_)
  dsimp only
  rw [hsplit, Nat.cast_mul, div_mul_eq_div_div_swap, ← Finset.sum_div]

/-- A positive proportion of good progressions uniformly lowers any
putative supremum strictly above the threshold. -/
lemma upper_limit (h₁ : H1) (h₂ : H2) {B : ℕ} (hB : 2 ≤ B)
    (y : ℝ) (hy : IsIrrationalAlgebraic y) (c : ℝ)
    (hc : Tendsto (fun n : ℕ => (∑ i ∈ range n, Int.fract ((B : ℝ) ^ i * y)) / (n : ℝ))
      atTop (𝓝 c)) : c ≤ 1 / 2 := by
  let S : Set ℝ := {v | ∃ b : ℕ, 2 ≤ b ∧ ∃ x : ℝ, IsIrrationalAlgebraic x ∧
    Tendsto (fun n : ℕ => (∑ i ∈ range n, Int.fract ((b : ℝ) ^ i * x)) / (n : ℝ)) atTop (𝓝 v)}
  have hmem : c ∈ S := ⟨B, hB, y, hy, hc⟩
  have hbd : BddAbove S := by
    refine ⟨1, ?_⟩
    rintro v ⟨b, _, x, _, hv⟩
    apply le_of_tendsto hv
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [div_le_iff₀ (Nat.cast_pos.mpr hn : 0 < (n : ℝ)), one_mul]
    exact (sum_le_sum (s := range n) (fun i _ => (Int.fract_lt_one ((b : ℝ) ^ i * x)).le)).trans
      (by simp)
  let A := sSup S
  suffices hA : A ≤ 1 / 2 from (le_csSup hbd hmem).trans hA
  by_contra! ha
  obtain ⟨t, ht, htA⟩ := exists_between ha
  obtain ⟨δ, hδ, hgood⟩ := h₂ t ht
  have hbetter : A ≤ A - δ * (A - t) := by
    apply csSup_le (show S.Nonempty from ⟨c, hmem⟩)
    rintro v ⟨b, hb, x, hx, hv⟩
    obtain ⟨k, hk, G, hG, hcard, hret⟩ := hgood b hb x hx
    have hbk : 2 ≤ b ^ k := hb.trans (by simpa using Nat.pow_le_pow_right (by omega : 0 < b) hk)
    have hxr (r : ℕ) : IsIrrationalAlgebraic (((b ^ r : ℕ) : ℝ) * x) :=
      ⟨(isAlgebraic_natCast _).mul hx.1, hx.2.natCast_mul (pow_ne_zero r (by omega))⟩
    choose a haLim using fun r => h₁ _ hbk _ (hxr r)
    have hal (r : ℕ) : Tendsto (fun n : ℕ =>
        (∑ i ∈ range n, Int.fract ((b : ℝ) ^ (k * i + r) * x)) / (n : ℝ)) atTop (𝓝 (a r)) := by
      simpa only [Nat.cast_pow, pow_add, pow_mul, mul_assoc] using haLim r
    have hs := along_multiples (k := k) (fun i => Int.fract ((b : ℝ) ^ i * x)) a (fun r _ => hal r)
    have hmul : Tendsto (fun n : ℕ => k * n) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hk) tendsto_id
    have he := tendsto_nhds_unique (hv.comp hmul) hs
    have hpoint (r : ℕ) :
        a r ≤ A - (if r ∈ G then A - t else 0) := by
      split_ifs with hr
      · rw [sub_sub_cancel]
        by_contra! har
        exact (hret r hr) (((hal r).eventually (lt_mem_nhds har)).mono
          fun n hn => not_lt.mpr (le_of_lt hn))
      · rw [sub_zero]
        exact le_csSup hbd (show a r ∈ S from ⟨b ^ k, hbk, _, hxr r, haLim r⟩)
    have hsum := sum_le_sum (s := range k) (fun r _ => hpoint r)
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← sum_filter,
      show (range k).filter (fun r => r ∈ G) = G from by
        ext r
        exact mem_filter.trans ⟨And.right, fun hr => ⟨hG hr, hr⟩⟩,
      sum_const, nsmul_eq_mul] at hsum
    rw [he, div_le_iff₀ (show 0 < (k : ℝ) by positivity)]
    nlinarith only [hsum, mul_le_mul_of_nonneg_right hcard (sub_nonneg.mpr htA.le)]
  exact (not_lt.mpr hbetter) (sub_lt_self _ (mul_pos hδ (sub_pos.mpr htA)))

lemma centered (h₁ : H1) (h₂ : H2) {B : ℕ} (hB : 2 ≤ B)
    (y : ℝ) (hy : IsIrrationalAlgebraic y) :
    Tendsto (fun n : ℕ => (∑ i ∈ range n, Int.fract ((B : ℝ) ^ i * y)) / (n : ℝ))
      atTop (𝓝 (1 / 2)) := by
  obtain ⟨c, hc⟩ := h₁ B hB y hy
  have hneg : Tendsto (fun n : ℕ => (∑ i ∈ range n, Int.fract ((B : ℝ) ^ i * -y)) / (n : ℝ))
      atTop (𝓝 (1 - c)) := by
    refine (tendsto_const_nhds.sub hc).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hp (i : ℕ) : Int.fract ((B : ℝ) ^ i * y) ≠ 0 := by
      have hi := hy.2.natCast_mul (pow_ne_zero i (show B ≠ 0 by omega))
      rw [Nat.cast_pow] at hi
      intro he
      obtain ⟨z, hz⟩ := Int.fract_eq_zero_iff.mp he
      exact hi.ne_int z hz.symm
    simp only [mul_neg, Int.fract_neg (hp _), sum_sub_distrib, sum_const, card_range,
      nsmul_eq_mul, mul_one, sub_div, div_self (Nat.cast_ne_zero.mpr hn.ne' : (n : ℝ) ≠ 0)]
  have he : c = 1 / 2 := by
    linarith [upper_limit h₁ h₂ hB y hy c hc, upper_limit h₁ h₂ hB (-y) ⟨hy.1.neg, hy.2.neg⟩ (1 - c) hneg]
  rwa [he] at hc

lemma carry (u t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    (if Int.fract u < t then (1 : ℝ) else 0) =
      Int.fract (u - t) - Int.fract u + t := by
  have hu := Int.fract_nonneg u
  have hu' := Int.fract_lt_one u
  have hz := Int.fract_add_floor u
  split_ifs with h
  · have he : Int.fract (u - t) = Int.fract u - t + 1 := by
      refine Int.fract_eq_iff.mpr ⟨by linarith, by linarith, ⌊u⌋ - 1, ?_⟩
      push_cast
      linarith
    rw [he]
    ring
  · have he : Int.fract (u - t) = Int.fract u - t := by
      exact Int.fract_eq_iff.mpr ⟨by linarith, by linarith, ⌊u⌋, by linarith⟩
    rw [he]
    ring

lemma fixed_shift {B : ℕ} {t : ℝ} (ht : ∃ z : ℤ, (B : ℝ) * t - t = z)
    (x : ℝ) (i : ℕ) :
    Int.fract ((B : ℝ) ^ i * (x - t)) = Int.fract ((B : ℝ) ^ i * x - t) := by
  obtain ⟨z, hz⟩ := ht
  have hi : ∃ w : ℤ, (B : ℝ) ^ i * t - t = w := by
    induction i with
    | zero => exact ⟨0, by simp⟩
    | succ i ih =>
      obtain ⟨w, hw⟩ := ih
      refine ⟨(B : ℤ) * w + z, ?_⟩
      push_cast
      rw [← hw, ← hz, pow_succ]
      ring
  obtain ⟨w, hw⟩ := hi
  rw [show (B : ℝ) ^ i * (x - t) = (B : ℝ) ^ i * x - t - w by rw [← hw]; ring,
    Int.fract_sub_intCast]

lemma threshold {B : ℕ}
    (hc : ∀ y : ℝ, IsIrrationalAlgebraic y →
      Tendsto (fun n : ℕ => (∑ i ∈ range n, Int.fract ((B : ℝ) ^ i * y)) / (n : ℝ))
        atTop (𝓝 (1 / 2)))
    (x : ℝ) (hx : IsIrrationalAlgebraic x)
    (q : ℚ) (h0 : 0 ≤ (q : ℝ)) (h1 : (q : ℝ) ≤ 1)
    (hq : ∃ z : ℤ, (B : ℝ) * q - q = z) :
    Tendsto (fun n : ℕ =>
      (∑ i ∈ range n, if Int.fract ((B : ℝ) ^ i * x) < (q : ℝ) then (1 : ℝ) else 0) / n)
      atTop (𝓝 (q : ℝ)) := by
  have hs : IsIrrationalAlgebraic (x - (q : ℝ)) :=
    ⟨hx.1.sub (isAlgebraic_ratCast ℚ q), hx.2.sub_ratCast q⟩
  have hd := ((hc _ hs).sub (hc x hx)).add (tendsto_const_nhds (x := (q : ℝ)))
  rw [sub_self, zero_add] at hd
  refine hd.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [carry _ _ h0 h1, fixed_shift hq, sum_add_distrib, sum_sub_distrib, sum_const,
    card_range, nsmul_eq_mul, add_div, sub_div]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [mul_div_cancel_left₀ _ hn']

lemma power_test (h₁ : H1) (h₂ : H2) {b : ℕ} (hb : 2 ≤ b) (M : ℝ) :
    ∃ k : ℕ, 0 < k ∧ M < (b : ℝ) ^ k - 1 ∧
      ∀ y : ℝ, IsIrrationalAlgebraic y →
        Tendsto (fun n : ℕ => (∑ i ∈ range n, Int.fract (((b ^ k : ℕ) : ℝ) ^ i * y)) / (n : ℝ))
          atTop (𝓝 (1 / 2)) := by
  have hb' : 1 < (b : ℝ) := by exact_mod_cast hb
  obtain ⟨m, hm, hm'⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    ((tendsto_pow_atTop_atTop_of_one_lt hb').eventually (eventually_gt_atTop (M + 1)))).exists
  have hbm : 2 ≤ b ^ m := hb.trans (by simpa using Nat.pow_le_pow_right (by omega : 0 < b) hm)
  exact ⟨m, hm, by linarith, centered h₁ h₂ hbm⟩

lemma grid {B : ℕ} (hB : 2 ≤ B) {t ε : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1)
    (hε : 0 < ε) (hsize : 1 / ε < (B : ℝ) - 1) :
    ∃ p q : ℚ, 0 ≤ (p : ℝ) ∧ (p : ℝ) ≤ t ∧ t ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1 ∧
      (q : ℝ) - p < ε ∧ (∃ z : ℤ, (B : ℝ) * p - p = z) ∧
      (∃ z : ℤ, (B : ℝ) * q - q = z) := by
  let d := B - 1
  have hd : (d : ℝ) = (B : ℝ) - 1 := by simp [d, Nat.cast_sub (show 1 ≤ B by omega)]
  have hpos : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by unfold d; omega)
  let j := ⌊t * d⌋₊
  have hj : (j : ℝ) ≤ t * d := Nat.floor_le (mul_nonneg ht.1 hpos.le)
  have hj' : t * d < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  have hjd : j < d := by
    exact_mod_cast (hj.trans_lt (mul_lt_of_lt_one_left hpos ht.2))
  have hre : (j : ℝ) + 1 ≤ d := by exact_mod_cast hjd
  refine ⟨(j : ℚ) / d, ((j : ℚ) + 1) / d, ?_⟩
  push_cast
  refine ⟨by positivity, (div_le_iff₀ hpos).mpr hj, (le_div_iff₀ hpos).mpr hj'.le,
    (div_le_iff₀ hpos).mpr (by simpa using hre), ?_, ⟨j, ?_⟩, ⟨(j : ℤ) + 1, ?_⟩⟩
  · rw [← sub_div, div_lt_iff₀ hpos]
    rw [← hd, div_lt_iff₀ hε] at hsize
    linarith
  · push_cast
    rw [← sub_one_mul, ← hd, mul_div_cancel₀ _ hpos.ne']
  · push_cast
    rw [← sub_one_mul, ← hd, mul_div_cancel₀ _ hpos.ne']

/-- If all residue classes have the same limiting average, so does the whole sequence. -/
lemma recombine {k : ℕ} (hk : 0 < k) (f : ℕ → ℝ) (hf : ∀ i, f i ∈ Set.Icc (0 : ℝ) 1)
    (a : ℝ) (h : ∀ r < k, Tendsto
      (fun n : ℕ => (∑ i ∈ Finset.range n, f (k * i + r)) / (n : ℝ)) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, f i) / (n : ℝ)) atTop (𝓝 a) := by
  have hblocks := along_multiples (k := k) f (fun _ => a) h
  rw [sum_const, card_range, nsmul_eq_mul, mul_div_cancel_left₀ a (Nat.cast_ne_zero.mpr hk.ne')] at hblocks
  have hscale : Tendsto (fun n : ℕ => ((k * (n / k) : ℕ) : ℝ) / n) atTop (𝓝 1) := by
    have H := (tendsto_mod_div_atTop_nhds_zero_nat hk).const_sub (1 : ℝ)
    rw [sub_zero] at H
    refine H.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have heq := congrArg (Nat.cast : ℕ → ℝ) (Nat.div_add_mod n k)
    rw [Nat.cast_add] at heq
    rw [← div_self (Nat.cast_ne_zero.mpr hn.ne' : (n : ℝ) ≠ 0), ← sub_div,
      sub_eq_iff_eq_add.mpr heq.symm]
  have htail : Tendsto
      (fun n : ℕ => (∑ i ∈ range (n % k), f (k * (n / k) + i)) / (n : ℝ)) atTop (𝓝 0) := by
    refine tendsto_bdd_div_atTop_nhds_zero (b := (0 : ℝ)) (B := (k : ℝ))
      ?_ ?_ tendsto_natCast_atTop_atTop
    · exact .of_forall fun n => sum_nonneg fun i _ => (hf _).1
    · refine .of_forall fun n => ?_
      calc
        _ ≤ ∑ _i ∈ range (n % k), (1 : ℝ) := sum_le_sum fun i _ => (hf _).2
        _ = ((n % k : ℕ) : ℝ) := by simp
        _ ≤ (k : ℝ) := Nat.cast_le.mpr (Nat.mod_lt n hk).le
  have H := ((hblocks.comp (Nat.tendsto_div_const_atTop hk.ne')).mul hscale).add htail
  rw [mul_one, add_zero] at H
  refine H.congr' ?_
  filter_upwards [eventually_ge_atTop k] with n hn
  have hkm : ((k * (n / k) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_pos hk (Nat.div_pos hn hk)).ne'
  dsimp only [Function.comp_apply]
  rw [← mul_div_assoc, div_mul_cancel₀ _ hkm, ← add_div, ← sum_range_add, Nat.div_add_mod]

lemma threshold_all (h₁ : H1) (h₂ : H2) {b : ℕ} (hb : 2 ≤ b)
    (x : ℝ) (hx : IsIrrationalAlgebraic x) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun n : ℕ =>
      (∑ i ∈ range n, if Int.fract ((b : ℝ) ^ i * x) < t then (1 : ℝ) else 0) / n)
      atTop (𝓝 t) := by
  rcases ht.2.eq_or_lt with he|hlt
  · subst t
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp [Int.fract_lt_one, hn.ne']
  let F := fun u : ℝ => fun n : ℕ =>
    (∑ i ∈ range n, if Int.fract ((b : ℝ) ^ i * x) < u then (1 : ℝ) else 0) / n
  have mono {u v : ℝ} (huv : u ≤ v) (n : ℕ) : F u n ≤ F v n := by
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    refine sum_le_sum fun i _ => ?_
    split_ifs <;> first | exact le_rfl | exact zero_le_one | linarith
  change Tendsto (F t) atTop (𝓝 t)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨k, hk, hbig, hc⟩ := power_test h₁ h₂ hb (1 / (ε / 2))
  have hB : 2 ≤ b ^ k := hb.trans (by simpa using Nat.pow_le_pow_right (by omega : 0 < b) hk)
  rw [← Nat.cast_pow] at hbig
  obtain ⟨p, q, hp, hpt, htq, hq, hgap, hpf, hqf⟩ :=
    grid hB (t := t) ⟨ht.1, hlt⟩ (half_pos hε) hbig
  have limits (u : ℚ) (hu : 0 ≤ (u : ℝ)) (hu' : (u : ℝ) ≤ 1)
      (huf : ∃ z : ℤ, ((b ^ k : ℕ) : ℝ) * u - u = z) :
      Tendsto (F u) atTop (𝓝 (u : ℝ)) := by
    refine recombine hk (fun i => if Int.fract ((b : ℝ) ^ i * x) < (u : ℝ)
      then (1 : ℝ) else 0) (fun i => by split <;> simp) _ ?_
    intro r _
    have hyr : IsIrrationalAlgebraic (((b ^ r : ℕ) : ℝ) * x) :=
      ⟨(isAlgebraic_natCast _).mul hx.1, hx.2.natCast_mul (pow_ne_zero r (by omega))⟩
    simpa only [Nat.cast_pow, pow_add, pow_mul, mul_assoc] using threshold hc _ hyr u hu hu' huf
  have hlow := (limits p hp (hpt.trans ht.2) hpf).eventually
    (lt_mem_nhds (show t - ε < (p : ℝ) by linarith))
  have hhigh := (limits q (ht.1.trans htq) hq hqf).eventually
    (gt_mem_nhds (show (q : ℝ) < t + ε by linarith))
  filter_upwards [hlow, hhigh] with n hn hn'
  rw [Real.dist_eq, abs_lt]
  constructor
  · exact neg_lt_sub_iff_lt_add.mpr (by linarith [show t - ε < F p n from hn, mono hpt n])
  · exact sub_lt_iff_lt_add'.mpr (lt_of_le_of_lt (mono htq n) hn')

lemma interval_visits (h₁ : H1) (h₂ : H2) {b : ℕ} (hb : 2 ≤ b)
    (x : ℝ) (hx : IsIrrationalAlgebraic x) {a c : ℝ}
    (ha : 0 ≤ a) (hac : a ≤ c) (hc : c ≤ 1) :
    Tendsto (fun n : ℕ =>
      (∑ i ∈ range n, if Int.fract ((b : ℝ) ^ i * x) ∈ Set.Ico a c then (1 : ℝ) else 0) / n)
      atTop (𝓝 (c - a)) := by
  refine ((threshold_all h₁ h₂ hb x hx c ⟨ha.trans hac, hc⟩).sub
    (threshold_all h₁ h₂ hb x hx a ⟨ha, hac.trans hc⟩)).congr' (.of_forall fun n => ?_)
  dsimp only
  rw [← sub_div, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  simp only [Set.mem_Ico]
  split_ifs <;> first | ring1 | grind

/- The digit arithmetic below adapts WallBridge to an existential block code
and uses induction on the last digit. WallBridge credits Ralf Stephan's
formalization in formal-conjectures, revision a522a5352dd28df0b5ef08c213c368b5f6a5df6e.
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the License).
You may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an AS IS BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/proofs/AlgebraicNormality.irrational_algebraic_absolutely_normal.R1.H1.lean#L92-L118 (via LTS Wiki)
lemma shifted_digit {b : ℕ} (i j : ℕ) (x : ℝ) :
    digitSeq b x (i + j) = digitSeq b ((b : ℝ) ^ i * x) j := by
  have hnn : 0 ≤ (b : ℝ) ^ i * Int.fract x := mul_nonneg (by positivity) (Int.fract_nonneg x)
  have hfr : Int.fract ((b : ℝ) ^ i * x) =
      (b : ℝ) ^ i * Int.fract x - (⌊(b : ℝ) ^ i * Int.fract x⌋₊ : ℝ) := by
    have h1 : (b : ℝ) ^ i * x = (b : ℝ) ^ i * Int.fract x + ((b ^ i * ⌊x⌋ : ℤ) : ℝ) := by
      push_cast
      rw [← Int.fract_add_floor x]
      ring_nf
      simp
    rw [h1, Int.fract_add_intCast, Int.fract, ← Int.natCast_floor_eq_floor hnn]
    push_cast
    ring
  have hsum : ⌊(b : ℝ) ^ (i + j + 1) * Int.fract x⌋₊ =
      ⌊(b : ℝ) ^ (j + 1) * Int.fract ((b : ℝ) ^ i * x)⌋₊ +
        b ^ (j + 1) * ⌊(b : ℝ) ^ i * Int.fract x⌋₊ := by
    rw [← Nat.floor_add_natCast (mul_nonneg (by positivity) (Int.fract_nonneg _))]
    congr 1
    rw [hfr, add_assoc, pow_add]
    push_cast
    ring
  unfold digitSeq
  rw [hsum, pow_succ' b j, mul_assoc b, Nat.add_mul_mod_self_left]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/proofs/AlgebraicNormality.irrational_algebraic_absolutely_normal.R1.H1.lean#L68-L90 (via LTS Wiki)
lemma block_code {b : ℕ} (hb : 0 < b) (k : ℕ) (w : Fin k → ℕ) (hw : ∀ j, w j < b) :
    ∃ m < b ^ k, ∀ y : ℝ, (∀ j : Fin k, digitSeq b y j = w j) ↔
      ⌊(b : ℝ) ^ k * Int.fract y⌋₊ = m := by
  induction k with
  | zero => exact ⟨0, by simp, fun y => by simp [Int.fract_lt_one]⟩
  | succ k ih =>
    obtain ⟨m, hm, he⟩ := ih (fun j => w j.castSucc) (fun j => hw _)
    have hl := hw (Fin.last k)
    refine ⟨b * m + w (Fin.last k), ?_, fun y => ?_⟩
    · rw [pow_succ']
      exact (show b * m + w (Fin.last k) < b * (m + 1) by linarith).trans_le
        (Nat.mul_le_mul_left b hm)
    · have hd : ⌊(b : ℝ) ^ (k + 1) * Int.fract y⌋₊ / b = ⌊(b : ℝ) ^ k * Int.fract y⌋₊ := by
        rw [← Nat.floor_div_natCast]
        congr 1
        field_simp
        ring
      rw [Fin.forall_fin_succ']
      simp only [Fin.val_castSucc, Fin.val_last, he y]
      constructor
      · rintro ⟨h, h'⟩
        rw [← h, ← h', ← hd]
        exact (Nat.div_add_mod _ _).symm
      · intro h
        rw [← hd, digitSeq, h]
        simp [Nat.mul_add_div hb, Nat.div_eq_of_lt hl, Nat.mod_eq_of_lt hl]

/-- The finite error in replacing fractional parts by normalized digits
is a difference of two endpoints. -/
lemma digit_telescope {b : ℕ} (hb : 2 ≤ b) (x : ℝ) (n : ℕ) :
    (∑ i ∈ range n, (digitSeq b x i : ℝ)) =
      ((b : ℝ) - 1) * (∑ i ∈ range n, Int.fract ((b : ℝ) ^ i * x)) +
        Int.fract x - Int.fract ((b : ℝ) ^ n * x) := by
  have hb' : 0 < b := by omega
  induction n with
  | zero => simp
  | succ n ih =>
    let u := (b : ℝ) ^ n * x
    have hlt : ⌊(b : ℝ) * Int.fract u⌋₊ < b := by
      rw [Nat.floor_lt (mul_nonneg (by positivity) (Int.fract_nonneg _))]
      exact mul_lt_of_lt_one_right (by positivity) (Int.fract_lt_one _)
    have hd : digitSeq b x n = ⌊(b : ℝ) * Int.fract u⌋₊ := by
      change digitSeq b x (n + 0) = _
      rw [shifted_digit]
      change digitSeq b u 0 = _
      rw [digitSeq, zero_add, pow_one, Nat.mod_eq_of_lt hlt]
    have he : Int.fract ((b : ℝ) ^ (n + 1) * x) =
        (b : ℝ) * Int.fract u - (digitSeq b x n : ℝ) := by
      rw [pow_succ', mul_assoc, hd]
      change Int.fract ((b : ℝ) * u) = _
      have heq : (b : ℝ) * u =
          (b : ℝ) * Int.fract u + (((b : ℤ) * ⌊u⌋ : ℤ) : ℝ) := by
        push_cast
        rw [← mul_add, Int.fract_add_floor]
      rw [heq, Int.fract_add_intCast, Int.fract, ← Int.natCast_floor_eq_floor
        (mul_nonneg (Nat.cast_nonneg b) (Int.fract_nonneg u))]
      simp
    rw [sum_range_succ, sum_range_succ, ih, he]
    dsimp [u]
    ring

lemma mean_of_simple {b : ℕ} (hb : 2 ≤ b) (x : ℝ) (hx : IsSimplyNormalInBase b x) :
    Tendsto (fun n : ℕ => (∑ i ∈ range n, Int.fract ((b : ℝ) ^ i * x)) / (n : ℝ))
      atTop (𝓝 (1 / 2)) := by
  have hb' : 1 < (b : ℝ) := by exact_mod_cast hb
  have hsum := tendsto_finsetSum (range b)
    (fun d hd => (hx d (mem_range.mp hd)).const_mul (d : ℝ))
  have hs : (∑ d ∈ range b, (d : ℝ) * (1 / (b : ℝ))) = ((b : ℝ) - 1) / 2 := by
    have h := congrArg (Nat.cast : ℕ → ℝ) (sum_range_id_mul_two b)
    rw [Nat.cast_mul, Nat.cast_sum, Nat.cast_two, Nat.cast_mul, Nat.cast_sub (by omega),
      Nat.cast_one] at h
    rw [← sum_mul]
    field_simp
    linarith
  rw [hs] at hsum
  have hd : Tendsto (fun n : ℕ => (∑ i ∈ range n, (digitSeq b x i : ℝ)) / (n : ℝ))
      atTop (𝓝 (((b : ℝ) - 1) / 2)) := by
    refine hsum.congr' (.of_forall fun n => ?_)
    dsimp only
    simp only [← sum_boole, ← mul_div_assoc, ← sum_div, mul_sum]
    rw [sum_comm]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    have hi : digitSeq b x i ∈ range b := mem_range.mpr (Nat.mod_lt _ (by omega))
    rw [sum_eq_single_of_mem _ hi]
    · simp
    · intro d _ hd
      simp [Ne.symm hd]
  have htail : Tendsto (fun n : ℕ =>
      (Int.fract ((b : ℝ) ^ n * x) - Int.fract x) / (n : ℝ)) atTop (𝓝 0) := by
    refine tendsto_bdd_div_atTop_nhds_zero (b := (-1 : ℝ)) (B := (1 : ℝ))
      (.of_forall fun n => ?_) (.of_forall fun n => ?_) tendsto_natCast_atTop_atTop
    · linarith [Int.fract_nonneg ((b : ℝ) ^ n * x), Int.fract_lt_one x]
    · linarith [Int.fract_lt_one ((b : ℝ) ^ n * x), Int.fract_nonneg x]
  have h := (hd.add htail).div_const ((b : ℝ) - 1)
  have hn := (sub_pos.mpr hb').ne'
  rw [add_zero, div_right_comm, div_self hn] at h
  refine h.congr' (.of_forall fun n => ?_)
  dsimp only
  rw [digit_telescope hb, ← add_div, div_right_comm]
  congr 1
  rw [div_eq_iff hn]
  ring

/-- The two tests are also necessary. In H2 a normal point needs only k = 1. -/
theorem converse (h : ∀ x : ℝ, IsIrrationalAlgebraic x → IsAbsolutelyNormal x) :
    H1 ∧ H2 := by
  constructor
  · intro b hb x hx
    exact ⟨_, mean_of_simple hb x (h x hx b hb).isSimplyNormalInBase⟩
  · intro t ht
    refine ⟨1, one_pos, fun b hb x hx => ⟨1, one_pos, range 1, Subset.rfl, by simp, ?_⟩⟩
    intro r hr
    have hr0 : r = 0 := by simpa using hr
    have hm := mean_of_simple hb x (h x hx b hb).isSimplyNormalInBase
    simpa only [one_mul, hr0, add_zero] using (hm.eventually (gt_mem_nhds ht)).frequently

theorem main : H1 → H2 → type_of% @AlgebraicNormality.irrational_algebraic_absolutely_normal := by
  intro h₁ h₂ x hx b hb k w hw
  obtain ⟨m, hm, he⟩ := block_code (by omega : 0 < b) k w hw
  have hd : 0 < (b : ℝ) ^ k := by positivity
  have htop : ((m : ℝ) + 1) / (b : ℝ) ^ k ≤ 1 := by
    rw [div_le_iff₀ hd, one_mul]
    exact_mod_cast hm
  have hv := interval_visits h₁ h₂ hb x hx (a := (m : ℝ) / (b : ℝ) ^ k)
    (by positivity) (div_le_div_of_nonneg_right (by linarith) hd.le) htop
  rw [← sub_div, add_sub_cancel_left] at hv
  refine hv.congr' (.of_forall fun n => ?_)
  dsimp only
  rw [sum_boole]
  congr 3
  refine filter_congr fun i _ => ?_
  simp only [shifted_digit, he, Nat.floor_eq_iff (mul_nonneg hd.le (Int.fract_nonneg _)),
    Set.mem_Ico, div_le_iff₀ hd, lt_div_iff₀ hd, mul_comm (Int.fract _)]

end OMA.R_AlgebraicNormality_irrational_algebraic_absolutely_normal_R2
