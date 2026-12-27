import OMAStatements.S_piercing_the_chessboard_n_minus_1_lines

-- Reduction piercing-the-chessboard-n-minus-1-lines.R1 of Piercing the chessboard: are n - 1 lines always needed?
-- Credit: @sturdy4days
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_piercing_the_chessboard_n_minus_1_lines_R1

open OMA.S_piercing_the_chessboard_n_minus_1_lines

/- Piercing the chessboard with bounded integer normals.

   Ambrus, Bárány, Frankl and Varga, arXiv:2111.09702v3, Conjecture 5.
   See (4) for digital lines, (13) and the proof of Lemma 10 for normalized
   strict cell inequalities, and Theorem 3 for the geometric upper bound.
   Lucius, doi:10.5281/zenodo.21907214, §2, discusses rational sampling
   of covering patterns. For Farey intervals in a different digital line
   model see McIlroy (1985), as cited in Sivignon (DGCI 2013), §3, Property 2.

   Here a set of cells lies on some digital line iff it has an integral
   projection of width strictly less than the ℓ¹ norm of its normal,
   with that norm between 1 and 4n. Normalize to an interval of slopes.
   The mediant of two extreme constraints has denominator at most 4n.
   The reconstructed line may pierce additional cells. This is enough for
   a cover, even after coincident lines or identical sets are merged. -/


private theorem realWidth_gap {i j d x y : ℝ}
    (hx : x ∈ Set.Ioo (-1 + (i - 1) * d) (-1 + i * d))
    (hy : y ∈ Set.Ioo (-1 + (j - 1) * d) (-1 + j * d)) :
    |(i - j) * d - (x - y)| < d := by
  rw [abs_lt]
  constructor <;> linarith only [hx.1, hx.2, hy.1, hy.2]

private theorem realWidth_bound {a b u v d : ℝ} (h : 0 < |a| + |b|)
    (hu : |u| < d) (hv : |v| < d) :
    a * u + b * v < (|a| + |b|) * d := by
  calc
    a * u + b * v ≤ |a * u| + |b * v| := add_le_add (le_abs_self _) (le_abs_self _)
    _ ≤ (|a| + |b|) * max |u| |v| := by
      rw [abs_mul, abs_mul, add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _))
    _ < _ := mul_lt_mul_of_pos_left (max_lt hu hv) h

private theorem realWidth {n : ℕ} (hn : 3 ≤ n)
    (S : Finset (ℕ × ℕ)) (ℓ : AffineSubspace ℝ (ℝ × ℝ)) (hl : IsLine ℓ)
    (hs : ∀ p ∈ S, Pierces ℓ (cell n p.1 p.2)) :
    ∃ a b : ℝ, 0 < |a| + |b| ∧
      ∀ p ∈ S, ∀ q ∈ S, a * ((p.1 : ℝ) - q.1) + b * ((p.2 : ℝ) - q.2) < |a| + |b| := by
  obtain ⟨w, hw, hspan⟩ := finrank_eq_one_iff'.mp
    (show Module.finrank ℝ ℓ.direction = 1 from hl)
  let a : ℝ := -w.val.2
  let b : ℝ := w.val.1
  have hab : 0 < |a| + |b| := by
    by_cases hb : b = 0
    · have ha : a ≠ 0 := by
        intro ha
        apply hw
        apply Subtype.ext
        change w.val = ((0, 0) : ℝ × ℝ)
        exact Prod.ext hb (neg_eq_zero.mp ha)
      exact add_pos_of_pos_of_nonneg (abs_pos.mpr ha) (abs_nonneg _)
    · exact add_pos_of_nonneg_of_pos (abs_nonneg _) (abs_pos.mpr hb)
  refine ⟨a, b, hab, ?_⟩
  intro p hp q hq
  obtain ⟨x, hx, hix⟩ := hs p hp
  obtain ⟨y, hy, hiy⟩ := hs q hq
  have hdif : x - y ∈ ℓ.direction :=
    AffineSubspace.vsub_mem_direction (show x ∈ ℓ from hx) (show y ∈ ℓ from hy)
  obtain ⟨t, ht⟩ := hspan ⟨x - y, hdif⟩
  have ht' : t • w.val = x - y := congrArg Subtype.val ht
  have tx : t * w.val.1 = x.1 - y.1 := congrArg Prod.fst ht'
  have ty : t * w.val.2 = x.2 - y.2 := congrArg Prod.snd ht'
  have hnormal : a * (x.1 - y.1) + b * (x.2 - y.2) = 0 := by
    rw [← tx, ← ty]
    dsimp only [a, b]
    ring
  rw [cell, interior_prod_eq, interior_Icc, interior_Icc] at hix hiy
  have hu := realWidth_gap hix.1 hiy.1
  have hv := realWidth_gap hix.2 hiy.2
  have hn' : 0 < n := by omega
  have hd : 0 < 2 / (n : ℝ) := by positivity
  apply lt_of_mul_lt_mul_right _ hd.le
  calc
    _ = a * (((p.1 : ℝ) - q.1) * (2 / n) - (x.1 - y.1)) +
        b * (((p.2 : ℝ) - q.2) * (2 / n) - (x.2 - y.2)) := by
      linear_combination hnormal
    _ < _ := realWidth_bound hab hu hv

private theorem rationalWindow {ι : Type} (s : Finset ι) (u v : ι → ℤ)
    (M : ℤ) (hM : 1 ≤ M) (hu : ∀ i ∈ s, |u i| ≤ M)
    (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) (h : ∀ i ∈ s, (u i : ℝ) * x < (v i : ℝ)) :
    ∃ r d : ℤ, 0 < d ∧ d ≤ 2 * M ∧ 0 ≤ r ∧ r ≤ d ∧ ∀ i ∈ s, u i * r < v i * d := by
  classical
  rcases hx.eq_or_lt with e | hx0
  · subst x
    refine ⟨0, 1, by omega, by omega, le_rfl, zero_le_one, ?_⟩
    intro i hi
    have hi' := h i hi
    simp only [mul_zero, mul_one] at hi' ⊢
    exact_mod_cast hi'
  rcases hx'.eq_or_lt with e | hx1
  · subst x
    refine ⟨1, 1, by omega, by omega, zero_le_one, le_rfl, ?_⟩
    intro i hi
    have hi' := h i hi
    simp only [mul_one] at hi' ⊢
    exact_mod_cast hi'
  -- Each constraint with a nonzero slope gives a lower or an upper endpoint.
  let lo : Finset (ℤ × ℤ) :=
    insert (0, 1) ((s.filter fun i => u i < 0).image fun i => (-v i, -u i))
  let up : Finset (ℤ × ℤ) :=
    insert (1, 1) ((s.filter fun i => 0 < u i).image fun i => (v i, u i))
  let val : ℤ × ℤ → ℝ := fun z => (z.1 : ℝ) / z.2
  have h0 : (0, 1) ∈ lo := Finset.mem_insert_self _ _
  have h1 : (1, 1) ∈ up := Finset.mem_insert_self _ _
  obtain ⟨l, hl, hmax⟩ := lo.exists_max_image val ⟨_, h0⟩
  obtain ⟨b, hb, hmin⟩ := up.exists_min_image val ⟨_, h1⟩
  have ldata : 0 < l.2 ∧ l.2 ≤ M ∧ val l < x := by
    rcases Finset.mem_insert.mp hl with rfl | he
    · simpa [val] using And.intro hM hx0
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hi, hiu⟩ := Finset.mem_filter.mp hi
    have hn : 0 < -u i := neg_pos.mpr hiu
    refine ⟨hn, neg_le_abs _ |>.trans (hu i hi), ?_⟩
    change ((-v i : ℤ) : ℝ) / ((-u i : ℤ) : ℝ) < x
    rw [div_lt_iff₀ (by exact_mod_cast hn)]
    push_cast
    linarith only [h i hi]
  have bdata : 0 < b.2 ∧ b.2 ≤ M ∧ x < val b := by
    rcases Finset.mem_insert.mp hb with rfl | he
    · simpa [val] using And.intro hM hx1
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hi, hiu⟩ := Finset.mem_filter.mp hi
    refine ⟨hiu, (le_abs_self _).trans (hu i hi), ?_⟩
    change x < (v i : ℝ) / (u i : ℝ)
    rw [lt_div_iff₀ (by exact_mod_cast hiu), mul_comm]
    exact h i hi
  obtain ⟨hlp, hle, hlx⟩ := ldata
  obtain ⟨hbp, hbe, hxb⟩ := bdata
  have hl' : 0 < (l.2 : ℝ) := by exact_mod_cast hlp
  have hb' : 0 < (b.2 : ℝ) := by exact_mod_cast hbp
  have hcross := (div_lt_div_iff₀ hl' hb').mp (hlx.trans hxb)
  -- The mediant lies strictly between both extreme endpoints.
  let z : ℤ × ℤ := (l.1 + b.1, l.2 + b.2)
  have hd : 0 < z.2 := add_pos hlp hbp
  have hd' : 0 < (z.2 : ℝ) := by exact_mod_cast hd
  have hzl : val l < val z := by
    apply (div_lt_div_iff₀ hl' hd').mpr
    simp only [z, Int.cast_add]
    linarith only [hcross]
  have hzb : val z < val b := by
    apply (div_lt_div_iff₀ hd' hb').mpr
    simp only [z, Int.cast_add]
    linarith only [hcross]
  have z0 : 0 < (z.1 : ℝ) / z.2 := by simpa [val] using (hmax _ h0).trans_lt hzl
  have z1 : (z.1 : ℝ) / z.2 < 1 := by simpa [val] using hzb.trans_le (hmin _ h1)
  rw [lt_div_iff₀ hd', zero_mul] at z0
  rw [div_lt_iff₀ hd', one_mul] at z1
  refine ⟨z.1, z.2, hd, show l.2 + b.2 ≤ 2 * M by omega,
    by exact_mod_cast z0.le, by exact_mod_cast z1.le, ?_⟩
  intro i hi
  rcases lt_trichotomy (u i) 0 with e | e | e
  · have he : (-v i, -u i) ∈ lo :=
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hi, e⟩))
    have hi' := (hmax _ he).trans_lt hzl
    have hne : 0 < ((-u i : ℤ) : ℝ) := by exact_mod_cast neg_pos.mpr e
    have hz : -v i * z.2 < z.1 * -u i := by
      exact_mod_cast (div_lt_div_iff₀ hne hd').mp hi'
    linarith only [hz]
  · have hv : (0 : ℤ) < v i := by
      have hv' := h i hi
      rw [e, Int.cast_zero, zero_mul] at hv'
      exact_mod_cast hv'
    rw [e, zero_mul]
    exact mul_pos hv hd
  · have he : (v i, u i) ∈ up :=
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hi, e⟩))
    have hi' := hzb.trans_le (hmin _ he)
    rw [mul_comm (u i)]
    have hpos : 0 < (u i : ℝ) := by exact_mod_cast e
    exact_mod_cast (div_lt_div_iff₀ hd' hpos).mp hi'


private theorem integerWidth {n : ℕ} (hn : 3 ≤ n)
    (S : Finset (ℕ × ℕ)) (hs : S ⊆ Finset.Icc 1 n ×ˢ Finset.Icc 1 n)
    (a b : ℝ) (hp : 0 < |a| + |b|)
    (h : ∀ p ∈ S, ∀ q ∈ S, a * ((p.1 : ℝ) - q.1) + b * ((p.2 : ℝ) - q.2) < |a| + |b|) :
    ∃ A B : ℤ, 0 < |A| + |B| ∧ |A| + |B| ≤ 4 * (n : ℤ) ∧
      ∀ p ∈ S, ∀ q ∈ S, A * ((p.1 : ℤ) - q.1) + B * ((p.2 : ℤ) - q.2) < |A| + |B| := by

  -- Normalize the absolute values of the coefficients to x and 1 - x.
  have unitSign : ∀ z : ℝ, ∃ e : ℤ, |e| = 1 ∧ (e : ℝ) * |z| = z := by
    intro z
    rcases le_total 0 z with hz | hz
    · exact ⟨1, by simp, by simp [abs_of_nonneg hz]⟩
    · exact ⟨-1, by simp, by simp [abs_of_nonpos hz]⟩
  obtain ⟨σ, hσ, ha⟩ := unitSign a
  obtain ⟨τ, hτ, hb⟩ := unitSign b
  let x := |a| / (|a| + |b|)
  have hx : 0 ≤ x := div_nonneg (abs_nonneg _) hp.le
  have hx' : x ≤ 1 := (div_le_one hp).2 (le_add_of_nonneg_right (abs_nonneg _))
  -- For each ordered pair of cells, the width condition becomes u * x < v.
  let u := fun w : (ℕ × ℕ) × (ℕ × ℕ) =>
    σ * ((w.1.1 : ℤ) - w.2.1) - τ * ((w.1.2 : ℤ) - w.2.2)
  let v := fun w : (ℕ × ℕ) × (ℕ × ℕ) => 1 - τ * ((w.1.2 : ℤ) - w.2.2)
  have hu : ∀ w ∈ S ×ˢ S, |u w| ≤ 2 * (n : ℤ) := by
    rintro ⟨p, q⟩ hw
    obtain ⟨hpS, hqS⟩ := Finset.mem_product.mp hw
    have hP := hs hpS
    have hQ := hs hqS
    simp only [Finset.mem_product, Finset.mem_Icc] at hP hQ
    dsimp only [u]
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_mul, hσ, hτ, one_mul, one_mul, two_mul]
    apply add_le_add <;> rw [abs_le] <;> omega
  have hw : ∀ w ∈ S ×ˢ S, (u w : ℝ) * x < (v w : ℝ) := by
    rintro ⟨p, q⟩ hw
    obtain ⟨hpS, hqS⟩ := Finset.mem_product.mp hw
    dsimp only [u, v, x]
    rw [← mul_div_assoc, div_lt_iff₀ hp]
    push_cast
    linear_combination h p hpS q hqS + ((p.1 : ℝ) - q.1) * ha + ((p.2 : ℝ) - q.2) * hb
  obtain ⟨r, d, hd, hd', hr, hr', hrd⟩ :=
    rationalWindow (S ×ˢ S) u v (2 * n) (by omega) hu x hx hx' hw
  have hnorm : |σ * r| + |τ * (d - r)| = d := by
    rw [abs_mul, abs_mul, hσ, hτ, one_mul, one_mul, abs_of_nonneg hr,
      abs_of_nonneg (sub_nonneg.mpr hr')]
    omega
  refine ⟨σ * r, τ * (d - r), by rw [hnorm]; exact hd, ?_, ?_⟩
  · rw [hnorm]
    omega
  · intro p hpS q hqS
    rw [hnorm]
    have hpair := hrd (p, q) (Finset.mem_product.mpr ⟨hpS, hqS⟩)
    dsimp only [u, v] at hpair
    linear_combination hpair

-- Adapted from @bufoproover's level_line to the product plane and a linear map.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/proofs/mo-248225.lean#L14-L38 (via LTS Wiki)
private theorem pierLevelLine (f : (ℝ × ℝ) →ₗ[ℝ] ℝ) (hf : f ≠ 0) (r : ℝ) :
    ∃ L : AffineSubspace ℝ (ℝ × ℝ), Module.finrank ℝ L.direction = 1 ∧
      ∀ p : ℝ × ℝ, p ∈ L ↔ f p = r := by
  have hft : Function.Surjective f := by
    obtain ⟨p, hp⟩ : ∃ p, f p ≠ 0 := by
      by_contra! h
      exact hf (LinearMap.ext h)
    intro y
    refine ⟨(y / f p) • p, ?_⟩
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hp]
  obtain ⟨p, hp⟩ := hft r
  refine ⟨AffineSubspace.mk' p f.ker, ?_, ?_⟩
  · have he : Module.finrank ℝ (ℝ × ℝ) = 2 := by
      rw [Module.finrank_prod, Module.finrank_self]
    have h := f.finrank_range_add_finrank_ker
    have hg : f.range = ⊤ := LinearMap.range_eq_top.mpr hft
    rw [hg, finrank_top, Module.finrank_self, he] at h
    rw [AffineSubspace.direction_mk']
    omega
  · intro z
    rw [AffineSubspace.mem_mk', LinearMap.mem_ker]
    change f (z - p) = 0 ↔ f z = r
    rw [map_sub, hp, sub_eq_zero]

-- A strict width bound puts every projection within half that width of one level.
private theorem pierMidpoint {ι : Type*} (S : Finset ι) (f : ι → ℝ) (d : ℝ)
    (h : ∀ p ∈ S, ∀ q ∈ S, f p - f q < d) :
    ∃ m : ℝ, ∀ p ∈ S, |m - f p| < d / 2 := by
  by_cases hS : S.Nonempty
  · obtain ⟨p, hp, hmax⟩ := S.exists_max_image f hS
    obtain ⟨q, hq, hmin⟩ := S.exists_min_image f hS
    refine ⟨(f p + f q) / 2, ?_⟩
    intro w hw
    rw [abs_lt]
    constructor <;> linarith only [hmax w hw, hmin w hw, h p hp q hq]
  · exact ⟨0, fun p hp => (hS ⟨p, hp⟩).elim⟩

private theorem pierSignedOffset (a t : ℝ) (ht : |t| < 1 / 2) :
    ∃ u : ℝ, |u| < 1 / 2 ∧ a * u = |a| * t := by
  by_cases ha : 0 ≤ a
  · exact ⟨t, ht, by rw [abs_of_nonneg ha]⟩
  · refine ⟨-t, by simpa only [abs_neg] using ht, ?_⟩
    rw [abs_of_neg (lt_of_not_ge ha), mul_neg, neg_mul]

-- The projections of the open unit square cover the whole open interval.
private theorem pierOpenSquare (a b d : ℝ) (hp : 0 < |a| + |b|)
    (hd : |d| < (|a| + |b|) / 2) :
    ∃ u v : ℝ, |u| < 1 / 2 ∧ |v| < 1 / 2 ∧ a * u + b * v = d := by
  let t := d / (|a| + |b|)
  have ht : |t| < 1 / 2 := by
    dsimp [t]
    rw [abs_div, abs_of_pos hp, div_lt_iff₀ hp]
    linarith only [hd]
  obtain ⟨u, hu, eau⟩ := pierSignedOffset a t ht
  obtain ⟨v, hv, ebv⟩ := pierSignedOffset b t ht
  refine ⟨u, v, hu, hv, ?_⟩
  rw [eau, ebv, ← add_mul, mul_comm]
  exact div_mul_cancel₀ _ hp.ne'

private theorem pierOpenCoord {n : ℕ} (hn : 3 ≤ n) (i : ℕ) (u : ℝ)
    (hu : |u| < 1 / 2) :
    -1 + ((i : ℝ) - 1 / 2 + u) * (2 / (n : ℝ)) ∈
      Set.Ioo (-1 + ((i : ℝ) - 1) * (2 / (n : ℝ))) (-1 + (i : ℝ) * (2 / (n : ℝ))) := by
  have hn' : 0 < n := by omega
  have hs : (0 : ℝ) < 2 / (n : ℝ) := by positivity
  rw [abs_lt] at hu
  rw [Set.mem_Ioo, add_lt_add_iff_left, add_lt_add_iff_left]
  constructor <;> apply mul_lt_mul_of_pos_right _ hs <;> linarith only [hu]

private theorem realizeWidth {n : ℕ} (hn : 3 ≤ n)
    (S : Finset (ℕ × ℕ)) (a b : ℤ) (hp : 0 < |a| + |b|)
    (h : ∀ p ∈ S, ∀ q ∈ S, a * ((p.1 : ℤ) - q.1) + b * ((p.2 : ℤ) - q.2) < |a| + |b|) :
    ∃ ℓ : AffineSubspace ℝ (ℝ × ℝ), IsLine ℓ ∧
      ∀ p ∈ S, Pierces ℓ (cell n p.1 p.2) := by

  let A : ℝ := a
  let B : ℝ := b
  have hpos : 0 < |A| + |B| := by
    dsimp [A, B]
    exact_mod_cast hp
  let proj (p : ℕ × ℕ) : ℝ := A * p.1 + B * p.2
  have hwidth : ∀ p ∈ S, ∀ q ∈ S, proj p - proj q < |A| + |B| := by
    intro p hpS q hqS
    rw [show proj p - proj q = A * ((p.1 : ℝ) - q.1) + B * ((p.2 : ℝ) - q.2) by
      dsimp [proj]
      ring]
    dsimp [A, B]
    exact_mod_cast h p hpS q hqS
  obtain ⟨m, hm⟩ := pierMidpoint S proj (|A| + |B|) hwidth
  let f : (ℝ × ℝ) →ₗ[ℝ] ℝ := A • LinearMap.fst ℝ ℝ ℝ + B • LinearMap.snd ℝ ℝ ℝ
  have hf : f ≠ 0 := by
    intro hz
    have hA : A = 0 := by simpa [f] using DFunLike.congr_fun hz ((1, 0) : ℝ × ℝ)
    have hB : B = 0 := by simpa [f] using DFunLike.congr_fun hz ((0, 1) : ℝ × ℝ)
    simp [hA, hB] at hpos
  obtain ⟨L, hL, hmem⟩ := pierLevelLine f hf (-A - B + (m - (A + B) / 2) * (2 / n))
  refine ⟨L, hL, ?_⟩
  intro p hpS
  obtain ⟨u, v, hu, hv, huv⟩ := pierOpenSquare A B (m - proj p) hpos (hm p hpS)
  refine ⟨(-1 + ((p.1 : ℝ) - 1 / 2 + u) * (2 / n),
           -1 + ((p.2 : ℝ) - 1 / 2 + v) * (2 / n)), ?_, ?_⟩
  · apply (hmem _).mpr
    have hm' : m = proj p + (A * u + B * v) := by rw [huv]; ring
    rw [hm']
    simp only [f, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, smul_eq_mul, proj]
    ring
  · rw [cell, interior_prod_eq, interior_Icc, interior_Icc]
    exact ⟨pierOpenCoord hn p.1 u hu, pierOpenCoord hn p.2 v hv⟩

/-- Finite upper bound. Construct at most n − 1 groups of cells.
Each group admits a nonzero integral normal with ℓ¹ norm at most 4n.
Testing both orders of every pair of centers enforces strict width. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    ∃ F : Finset (Finset (ℕ × ℕ)), F.card ≤ n - 1 ∧
      (∀ p ∈ Finset.Icc 1 n ×ˢ Finset.Icc 1 n, ∃ S ∈ F, p ∈ S) ∧
      ∀ S ∈ F, S ⊆ Finset.Icc 1 n ×ˢ Finset.Icc 1 n ∧
        ∃ A B : ℤ, 0 < |A| + |B| ∧ |A| + |B| ≤ 4 * (n : ℤ) ∧
          ∀ p ∈ S, ∀ q ∈ S, A * ((p.1 : ℤ) - q.1) + B * ((p.2 : ℤ) - q.2) < |A| + |B|

/-- Finite lower bound. Rule out covers by fewer than n − 1 such groups.
These are sets of integer pairs, with no quantification over real lines. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ F : Finset (Finset (ℕ × ℕ)),
    (∀ p ∈ Finset.Icc 1 n ×ˢ Finset.Icc 1 n, ∃ S ∈ F, p ∈ S) →
    (∀ S ∈ F, S ⊆ Finset.Icc 1 n ×ˢ Finset.Icc 1 n ∧
      ∃ A B : ℤ, 0 < |A| + |B| ∧ |A| + |B| ≤ 4 * (n : ℤ) ∧
        ∀ p ∈ S, ∀ q ∈ S, A * ((p.1 : ℤ) - q.1) + B * ((p.2 : ℤ) - q.2) < |A| + |B|) →
    n - 1 ≤ F.card

theorem main : H1 → H2 → type_of% @OMA.S_piercing_the_chessboard_n_minus_1_lines.main := by
  classical
  intro upper lower n hn
  -- Choose one line for each group. Taking an image can only decrease the count.
  obtain ⟨F, hsize, hcover, hwidth⟩ := upper n hn
  have can : ∀ s : ↥F, ∃ ℓ : AffineSubspace ℝ (ℝ × ℝ), IsLine ℓ ∧
      ∀ p ∈ s.val, Pierces ℓ (cell n p.1 p.2) := by
    intro s
    obtain ⟨a, b, hp, _, hw⟩ := (hwidth s.val s.property).2
    exact realizeWidth hn s.val a b hp hw
  let f := fun s : ↥F => (can s).choose
  let L := F.attach.image f
  have hL : PiercesBoard n L := by
    constructor
    · intro ℓ hℓ
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hℓ
      exact (can s).choose_spec.1
    · intro i hi j hj
      obtain ⟨S, hS, hp⟩ := hcover (i, j) (Finset.mem_product.mpr ⟨hi, hj⟩)
      let s : ↥F := ⟨S, hS⟩
      exact ⟨f s, Finset.mem_image_of_mem f (Finset.mem_attach _ s),
        (can s).choose_spec.2 (i, j) hp⟩
  let sizes := {m : ℕ | ∃ K : Finset (AffineSubspace ℝ (ℝ × ℝ)), PiercesBoard n K ∧ K.card = m}
  have hmem : L.card ∈ sizes := ⟨L, hL, rfl⟩
  refine le_antisymm ?_ ?_
  · calc
      p n ≤ L.card := Nat.sInf_le hmem
      _ ≤ F.attach.card := Finset.card_image_le
      _ ≤ n - 1 := by simpa using hsize
  -- Conversely, replace each line in a minimum cover by the cells it pierces.
  · have hmin : p n ∈ sizes := Nat.sInf_mem ⟨L.card, hmem⟩
    obtain ⟨K, hK, hcard⟩ := hmin
    let board := Finset.Icc 1 n ×ˢ Finset.Icc 1 n
    let traceCells := fun ℓ : AffineSubspace ℝ (ℝ × ℝ) =>
      board.filter fun p => Pierces ℓ (cell n p.1 p.2)
    rw [← hcard]
    refine le_trans (lower n hn (K.image traceCells) ?_ ?_) Finset.card_image_le
    · rintro ⟨i, j⟩ hij
      obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij
      obtain ⟨ℓ, hℓ, hp⟩ := hK.2 i hi j hj
      exact ⟨traceCells ℓ, Finset.mem_image_of_mem _ hℓ, Finset.mem_filter.mpr ⟨hij, hp⟩⟩
    · intro S hS
      obtain ⟨ℓ, hℓ, rfl⟩ := Finset.mem_image.mp hS
      have hsub : traceCells ℓ ⊆ board := Finset.filter_subset _ _
      obtain ⟨a, b, hp, hw⟩ := realWidth hn (traceCells ℓ) ℓ (hK.1 ℓ hℓ)
        (fun _ h => (Finset.mem_filter.mp h).2)
      exact ⟨hsub, integerWidth hn _ hsub a b hp hw⟩


end OMA.R_piercing_the_chessboard_n_minus_1_lines_R1
