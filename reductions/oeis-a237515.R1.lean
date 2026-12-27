import OMAStatements.S_oeis_a237515

-- Reduction oeis-a237515.R1 of Transcendence of the sum of reciprocals of the strict partition function
-- Credit: @sturdy4days
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a237515_R1

open Finset Filter OMA.S_oeis_a237515
open scoped Topology

/- Zhi-Wei Sun's question about t in MathOverflow 447484 and OEIS A237515.

   The partition count uses the A000009 proofs cited below. See also
   https://github.com/oneski/left-to-solve-dossiers/blob/8d0ada87de3311d77d5ac010f7d29f7de96785d9/dossiers/oeis-a237515.md
   for grouping the tail. At T(k) = k(k+1)/2 + k the next k+2 summands
   are at most 1/2^k each. The upper endpoints decrease because the
   proposed radii satisfy R(k) - R(k+1) = (k+2)/2^k.

   For comparison see PR 3330 on the transcendental variant of Erdős 1050
   for rational tests and a minimal-polynomial split on another series.
   Here we enclose each monomial over a nonnegative interval. The two
   sums of endpoints converge to the polynomial value. This also proves
   completeness of the finite tests, without an irrationality assumption. -/

-- Credit: @Jwolf52 (#20438), as reused by @wispiANt (#21047).
-- Adapted to the explicit Nodup filter in A237515 and named locally.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/539e27ca8f59c813ca9bc9482c17519639a0f0f1/reductions/oeis-a000009.R8.lean#L70-L98
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/539e27ca8f59c813ca9bc9482c17519639a0f0f1/reductions/oeis-a000009.R10.lean#L53-L81
/-- Distinct-part partitions of `n` are the subsets of `{1, …, n}` summing to `n`. -/
private lemma partitionSubsetCount (n : ℕ) :
    q n =
      ((Finset.Icc 1 n).powerset.filter (fun s => ∑ x ∈ s, x = n)).card := by
  unfold q
  refine Finset.card_bij' (fun p _ => p.parts.toFinset)
    (fun s hs => ⟨s.val, fun {i} hi => by
        have := (Finset.mem_powerset.1 (Finset.mem_filter.1 hs).1) hi
        exact (Finset.mem_Icc.1 this).1,
      by simpa [Finset.sum_val] using (Finset.mem_filter.1 hs).2⟩) ?_ ?_ ?_ ?_
  · intro p hp
    have hnd : p.parts.Nodup := (Finset.mem_filter.1 hp).2
    simp only [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨fun i hi => ?_, ?_⟩
    · rw [Multiset.mem_toFinset] at hi
      exact Finset.mem_Icc.2 ⟨p.parts_pos hi, by
        have := Multiset.le_sum_of_mem hi; rw [p.parts_sum] at this; exact this⟩
    · rw [Finset.sum_eq_multiset_sum, Multiset.toFinset_val, Multiset.dedup_eq_self.2 hnd]
      simpa using p.parts_sum
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact s.nodup
  · intro p hp
    have hnd : p.parts.Nodup := (Finset.mem_filter.1 hp).2
    ext1
    simp [Multiset.dedup_eq_self.2 hnd]
  · intro s hs
    ext1
    simp

-- Credit: @wispiANt (#30958).
-- Adapted pow_le_strictCount to q and the local subset-count lemma.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5dfc339dcea0c21f1dbbb7929338923da412da9b/reductions/oeis-a000009.R10.H1.R2.lean#L287-L327 (via LTS Wiki)
/-- Every subset of {1,...,k} extends to a distinct partition of n by adding
a unique part greater than k. -/
lemma partitionGrowth (k n : ℕ) (h : k * (k+1) / 2 + k < n) : 2 ^ k ≤ q n := by
  let base := Icc 1 k
  have hc : base.card = k := by simp [base, Nat.card_Icc]
  have weight {s : Finset ℕ} (h : s ∈ base.powerset) : ∑ i ∈ s, i ≤ k*(k+1)/2 := by
    calc ∑ i ∈ s, i ≤ ∑ i ∈ base, i :=
           sum_le_sum_of_subset_of_nonneg (mem_powerset.mp h) (by intros; omega)
         _ = k*(k+1)/2 := by
           have eq : insert 0 base = range (k+1) := by ext i; simp [base]; omega
           have total := Finset.sum_range_id (k+1)
           rw [← eq,sum_insert (by simp [base])] at total
           simpa [Nat.mul_comm] using total
  let pad (s : Finset ℕ) := n - ∑ i ∈ s, i
  have large {s : Finset ℕ} (h : s ∈ base.powerset) : k < pad s := by
    have := weight h
    dsimp [pad]
    omega
  rw [partitionSubsetCount, ← hc, ← card_powerset]
  apply card_le_card_of_injOn (fun s => insert (pad s) s)
  · intro s hs
    have hl := large hs
    have hf : pad s ∉ s := fun h => (Nat.not_lt_of_ge (mem_Icc.mp (mem_powerset.mp hs h)).2) hl
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_, ?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl | h
      · exact mem_Icc.mpr ⟨by omega, Nat.sub_le ..⟩
      · have := mem_Icc.mp (mem_powerset.mp hs h)
        exact mem_Icc.mpr ⟨this.1, by omega⟩
    · rw [sum_insert hf]
      have := weight hs
      dsimp [pad]
      omega
  · intro s hs t ht he
    have recover {u : Finset ℕ} (hu : u ∈ base.powerset) :
        (insert (pad u) u).filter (· ≤ k) = u := by
      ext i
      have := large hu
      simp only [mem_filter, mem_insert]
      exact ⟨fun ⟨h, hk⟩ => h.resolve_left (by omega),
        fun h => ⟨Or.inr h, (mem_Icc.mp (mem_powerset.mp hu h)).2⟩⟩
    exact (recover hs).symm.trans ((congrArg (fun u : Finset ℕ => u.filter (· ≤ k)) he).trans (recover ht))

/-- Costs of successive blocks telescope against the decreasing radii.
Bounding every prefix also gives summability, so the real tsum is genuine. -/
lemma blockBound (f : ℕ → ℝ) (hp : ∀ i, 0 ≤ f i)
    (h : ∀ k i : ℕ, k*(k+1)/2+k ≤ i → f i ≤ 1 / (2:ℝ)^k) :
    Summable f ∧ ∀ k : ℕ,
       ∑' i, f i ≤ (∑ i ∈ Finset.range (k*(k+1)/2+k), f i) + (2*(k:ℝ)+6)/2^k := by
  let T : ℕ → ℕ := fun k => k * (k+1) / 2 + k
  let R : ℕ → ℝ := fun k => (2 * (k : ℝ) + 6) / 2^k
  have stepT (k : ℕ) : T (k+1) = T k + (k+2) := by
    dsimp [T]
    rw [show (k+1)*(k+1+1) = k*(k+1) + 2*(k+1) by ring]
    omega
  have stepR (k : ℕ) : R k = ((k : ℝ)+2) * (1 / (2 : ℝ)^k) + R (k+1) := by
    simp only [R, Nat.cast_add, Nat.cast_one, pow_succ]
    field_simp
    ring
  have anti : Antitone (fun k => (∑ i ∈ range (T k), f i) + R k) := by
    apply antitone_nat_of_succ_le
    intro k
    have block : (∑ j ∈ range (k+2), f (T k + j)) ≤ ((k : ℝ)+2) * (1 / (2 : ℝ)^k) := by
      simpa only [card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_ofNat] using
        (sum_le_card_nsmul (range (k+2)) (fun j => f (T k + j)) (1 / (2 : ℝ)^k)
          (fun j _ => h k (T k + j) (Nat.le_add_right (T k) j)))
    rw [stepT k, sum_range_add, add_assoc, stepR k]
    exact add_le_add le_rfl (add_le_add block le_rfl)
  have boundPrefix (k m : ℕ) : (∑ i ∈ range m, f i) ≤ (∑ i ∈ range (T k), f i) + R k := by
    have hm : m ≤ T (m+k) := by dsimp [T]; omega
    calc
      _ ≤ ∑ i ∈ range (T (m+k)), f i :=
        sum_le_sum_of_subset_of_nonneg (range_mono hm) (fun i _ _ => hp i)
      _ ≤ (∑ i ∈ range (T (m+k)), f i) + R (m+k) :=
        le_add_of_nonneg_right (by dsimp [R]; positivity)
      _ ≤ _ := anti (Nat.le_add_left k m)
  exact ⟨summable_of_sum_range_le hp (boundPrefix 0),
    fun k => Real.tsum_le_of_sum_range_le hp (boundPrefix k)⟩

lemma radiusLimit : Tendsto (fun k : ℕ => (2*(k:ℝ)+6)/2^k) atTop (𝓝 0) := by
  have h₁ := tendsto_pow_const_div_const_pow_of_one_lt 1 (show (1:ℝ) < 2 by norm_num)
  have h₀ := tendsto_pow_const_div_const_pow_of_one_lt 0 (show (1:ℝ) < 2 by norm_num)
  simpa only [pow_one, pow_zero, mul_zero, add_zero, ← mul_div_assoc, mul_one, ← add_div]
    using (h₁.const_mul 2).add (h₀.const_mul 6)

/-- A rational is outside some closed enclosure precisely when it differs from
the enclosed real. No strict bound is needed on either approximation error. -/
lemma outside_iff (a b : ℕ → ℚ) (s : ℝ)
    (h : ∀ k, (a k : ℝ) ≤ s ∧ s ≤ (b k : ℝ))
    (ha : Tendsto (fun k => (a k : ℝ)) atTop (𝓝 s))
    (hb : Tendsto (fun k => (b k : ℝ)) atTop (𝓝 s)) (r : ℚ) :
    (r : ℝ) ≠ s ↔ ∃ k, r < a k ∨ b k < r := by
  constructor
  · intro hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨k,hk⟩ := (ha.eventually_const_lt hlt).exists
      exact ⟨k, Or.inl (Rat.cast_lt.mp hk)⟩
    · obtain ⟨k,hk⟩ := (hb.eventually_lt_const hgt).exists
      exact ⟨k, Or.inr (Rat.cast_lt.mp hk)⟩
  · rintro ⟨k, hl | hu⟩
    · exact ne_of_lt (lt_of_lt_of_le (Rat.cast_lt.mpr hl) (h k).1)
    · exact ne_of_gt (lt_of_le_of_lt (h k).2 (Rat.cast_lt.mpr hu))

/-- Split off the linear case, so the remaining certificates need only
address monic irreducibles of degree at least two. -/
lemma degreeSplit (s : ℝ) :
    Transcendental ℚ s ↔ (∀ r : ℚ, (r : ℝ) ≠ s) ∧
      ∀ p : Polynomial ℚ, p.Monic → Irreducible p →
        2 ≤ p.natDegree → Polynomial.aeval s p ≠ 0 := by
  constructor
  · intro h
    constructor
    · rintro r rfl
      exact h (isIntegral_algebraMap (A := ℝ) (x := r)).isAlgebraic
    · intro p hp _ _ he
      exact h ⟨p, hp.ne_zero, he⟩
  · rintro ⟨hr, hp⟩ hs
    have hi := hs.isIntegral
    have hd : 2 ≤ (minpoly ℚ s).natDegree := by
      apply (minpoly.two_le_natDegree_iff hi).mpr
      rintro ⟨r, he⟩
      exact hr r he
    exact hp _ (minpoly.monic hi) (minpoly.irreducible hi) hd (minpoly.aeval ℚ s)

lemma polyBounds (p : Polynomial ℚ) (a b : ℚ) (s : ℝ) (ha : 0 ≤ a) (hl : (a:ℝ) ≤ s)
    (hu : s ≤ (b:ℝ)) :
    (↑(∑ i ∈ Finset.range (p.natDegree + 1), min (p.coeff i * a^i) (p.coeff i * b^i) : ℚ) : ℝ)
      ≤ Polynomial.aeval s p ∧
    Polynomial.aeval s p ≤
      (↑(∑ i ∈ Finset.range (p.natDegree + 1), max (p.coeff i * a^i) (p.coeff i * b^i) : ℚ) : ℝ) := by
  have ha' : 0 ≤ (a : ℝ) := by exact_mod_cast ha
  have term (i : ℕ) (c : ℝ) :
      min (c * (a : ℝ)^i) (c * (b : ℝ)^i) ≤ c * s^i ∧
      c * s^i ≤ max (c * (a : ℝ)^i) (c * (b : ℝ)^i) := by
    have h₁ := pow_le_pow_left₀ ha' hl i
    have h₂ := pow_le_pow_left₀ (ha'.trans hl) hu i
    rcases le_total 0 c with hc | hc
    · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_left h₁ hc),
        le_max_of_le_right (mul_le_mul_of_nonneg_left h₂ hc)⟩
    · exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_left h₂ hc),
        le_max_of_le_left (mul_le_mul_of_nonpos_left h₁ hc)⟩
  simp only [Polynomial.aeval_eq_sum_range, Rat.smul_def, Rat.cast_sum, Rat.cast_min,
    Rat.cast_max, Rat.cast_mul, Rat.cast_pow]
  exact ⟨Finset.sum_le_sum fun i _ => (term i _).1, Finset.sum_le_sum fun i _ => (term i _).2⟩

lemma polyLimits (p : Polynomial ℚ) (a b : ℕ → ℚ) (s : ℝ)
    (ha : Tendsto (fun k => (a k : ℝ)) atTop (𝓝 s))
    (hb : Tendsto (fun k => (b k : ℝ)) atTop (𝓝 s)) :
    Tendsto (fun k => (↑(∑ i ∈ range (p.natDegree + 1),
      min (p.coeff i * (a k)^i) (p.coeff i * (b k)^i) : ℚ) : ℝ)) atTop
        (𝓝 (Polynomial.aeval s p)) ∧
    Tendsto (fun k => (↑(∑ i ∈ range (p.natDegree + 1),
      max (p.coeff i * (a k)^i) (p.coeff i * (b k)^i) : ℚ) : ℝ)) atTop
        (𝓝 (Polynomial.aeval s p)) := by
  simp only [Polynomial.aeval_eq_sum_range, Rat.smul_def, Rat.cast_sum, Rat.cast_min,
    Rat.cast_max, Rat.cast_mul, Rat.cast_pow]
  constructor
  · refine tendsto_finsetSum _ fun i _ => ?_
    simpa only [min_self] using
      ((ha.pow i).const_mul (p.coeff i : ℝ)).min ((hb.pow i).const_mul (p.coeff i : ℝ))
  · refine tendsto_finsetSum _ fun i _ => ?_
    simpa only [max_self] using
      ((ha.pow i).const_mul (p.coeff i : ℝ)).max ((hb.pow i).const_mul (p.coeff i : ℝ))

/-- A finite certificate for each candidate rational. The lower endpoint is
the exact partial sum through k(k+1)/2+k, starting at index one. -/
def H1 : Prop :=
  ∀ r : ℚ, ∃ k : ℕ,
    let a := ∑ i ∈ range (k*(k+1)/2+k), (1 : ℚ) / (q (i+1) : ℚ)
    r < a ∨ a + (2*(k:ℚ)+6)/2^k < r

/-- A finite certificate for each monic irreducible of degree at least two.
The test is rational even when the polynomial has several real roots.
Take extrema term by term, since the coefficients can have different signs. -/
def H2 : Prop :=
  ∀ p : Polynomial ℚ, p.Monic → Irreducible p → 2 ≤ p.natDegree → ∃ k : ℕ,
    let a := ∑ i ∈ range (k*(k+1)/2+k), (1 : ℚ) / (q (i+1) : ℚ)
    let b := a + (2*(k:ℚ)+6)/2^k
    0 < (∑ i ∈ range (p.natDegree+1), min (p.coeff i * a^i) (p.coeff i * b^i)) ∨
      (∑ i ∈ range (p.natDegree+1), max (p.coeff i * a^i) (p.coeff i * b^i)) < 0

/-- Both directions hold. For any fixed rational or polynomial, a nonzero
separation from the series or from zero eventually has a finite certificate. -/
lemma certificates_iff :
    Transcendental ℚ (∑' i : ℕ, (1 : ℝ) / (q (i + 1) : ℝ)) ↔ H1 ∧ H2 := by
  let f : ℕ → ℝ := fun i => 1 / (q (i+1) : ℝ)
  let s := ∑' i, f i
  let a : ℕ → ℚ := fun k => ∑ i ∈ range (k*(k+1)/2+k), (1 : ℚ) / (q (i+1) : ℚ)
  let b : ℕ → ℚ := fun k => a k + (2*(k:ℚ)+6)/2^k
  have hpos : ∀ i, 0 ≤ f i := by intro i; dsimp [f]; positivity
  have hblock : ∀ k i : ℕ, k*(k+1)/2+k ≤ i → f i ≤ 1 / (2:ℝ)^k := by
    intro k i hi
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast partitionGrowth k (i+1) (Nat.lt_succ_of_le hi)
  obtain ⟨hsum,hup⟩ := blockBound f hpos hblock
  have lower (k : ℕ) : (a k : ℝ) = ∑ i ∈ range (k*(k+1)/2+k), f i := by
    dsimp [a, f]
    push_cast
    rfl
  have upper (k : ℕ) : (b k : ℝ) = (a k : ℝ) + (2*(k:ℝ)+6)/2^k := by
    dsimp [b]
    push_cast
    rfl
  have hbnd (k : ℕ) : (a k : ℝ) ≤ s ∧ s ≤ (b k : ℝ) := by
    rw [upper, lower]
    exact ⟨hsum.sum_le_tsum _ (fun i _ => hpos i), hup k⟩
  have ha : Tendsto (fun k => (a k : ℝ)) atTop (𝓝 s) := by
    have ht : Tendsto (fun k : ℕ => k*(k+1)/2+k) atTop atTop :=
      tendsto_atTop_mono (fun k => Nat.le_add_left _ _) tendsto_id
    exact (hsum.hasSum.tendsto_sum_nat.comp ht).congr' (Eventually.of_forall fun k => (lower k).symm)
  have hb : Tendsto (fun k => (b k : ℝ)) atTop (𝓝 s) := by
    have ht := ha.add radiusLimit
    rw [add_zero] at ht
    exact ht.congr' (Eventually.of_forall fun k => (upper k).symm)
  change Transcendental ℚ s ↔ H1 ∧ H2
  rw [degreeSplit]
  refine and_congr (forall_congr' (outside_iff a b s hbnd ha hb)) ?_
  unfold H2
  refine forall_congr' fun p => imp_congr_right fun _ =>
    imp_congr_right fun _ => imp_congr_right fun _ => ?_
  let lo : ℕ → ℚ := fun k => ∑ i ∈ range (p.natDegree + 1),
    min (p.coeff i * (a k)^i) (p.coeff i * (b k)^i)
  let hi : ℕ → ℚ := fun k => ∑ i ∈ range (p.natDegree + 1),
    max (p.coeff i * (a k)^i) (p.coeff i * (b k)^i)
  have hn (k : ℕ) : 0 ≤ a k := sum_nonneg (fun _ _ => by positivity)
  have hp (k : ℕ) : (lo k : ℝ) ≤ Polynomial.aeval s p ∧ Polynomial.aeval s p ≤ (hi k : ℝ) :=
    polyBounds p _ _ s (hn k) (hbnd k).1 (hbnd k).2
  obtain ⟨hlo, hhi⟩ := polyLimits p a b s ha hb
  simpa only [Rat.cast_zero, ne_comm] using outside_iff lo hi _ hp hlo hhi 0

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a237515.main := by
  intro h₁ h₂
  exact certificates_iff.mpr ⟨h₁, h₂⟩

end OMA.R_oeis_a237515_R1
