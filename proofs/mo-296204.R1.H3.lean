import OMAReductions.R_mo_296204_R1

-- Step mo-296204.R1.H3: hypothesis H3 of reduction mo-296204.R1
-- Credit: @Whiteoak789

open OMA.S_mo_296204

private lemma edgeSet_re_le {n : ℕ} (p : Polygon ℂ n) (i : Fin n) {w : ℂ}
    (hw : w ∈ p.edgeSet ℝ i) :
    w.re ≤ max (p i).re (p (finRotate n i)).re := by
  rw [Polygon.edgeSet, affineSegment_eq_segment, segment_eq_image] at hw
  rcases hw with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  have h1 : (1 - t) * (p i).re ≤ (1 - t) * max (p i).re (p (finRotate n i)).re :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)
  have h2 : t * (p (finRotate n i)).re ≤ t * max (p i).re (p (finRotate n i)).re :=
    mul_le_mul_of_nonneg_left (le_max_right _ _) ht0
  linarith

private lemma edgeSet_re_ge {n : ℕ} (p : Polygon ℂ n) (i : Fin n) {w : ℂ}
    (hw : w ∈ p.edgeSet ℝ i) :
    min (p i).re (p (finRotate n i)).re ≤ w.re := by
  rw [Polygon.edgeSet, affineSegment_eq_segment, segment_eq_image] at hw
  rcases hw with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  have h1 : (1 - t) * min (p i).re (p (finRotate n i)).re ≤ (1 - t) * (p i).re :=
    mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith)
  have h2 : t * min (p i).re (p (finRotate n i)).re ≤ t * (p (finRotate n i)).re :=
    mul_le_mul_of_nonneg_left (min_le_right _ _) ht0
  linarith

private lemma edgeSet_im_point {n : ℕ} (p : Polygon ℂ n) (i : Fin n) {y : ℝ}
    (hmin : min (p i).im (p (finRotate n i)).im ≤ y)
    (hmax : y < max (p i).im (p (finRotate n i)).im) :
    ∃ w ∈ p.edgeSet ℝ i, w.im = y ∧
      w.re = (p i).re + ((y - (p i).im) / ((p (finRotate n i)).im - (p i).im)) *
        ((p (finRotate n i)).re - (p i).re) := by
  set a := (p i).im
  set b := (p (finRotate n i)).im
  have hab : a ≠ b := by
    intro h
    rw [h, min_self] at hmin; rw [h, max_self] at hmax
    linarith
  set t := (y - a) / (b - a)
  have ht0 : 0 ≤ t := by
    rcases lt_or_gt_of_ne hab with h | h
    · rw [min_eq_left h.le] at hmin
      exact div_nonneg (by linarith) (by linarith)
    · rw [max_eq_left h.le] at hmax
      exact div_nonneg_of_nonpos (by linarith) (by linarith)
  have ht1 : t ≤ 1 := by
    rcases lt_or_gt_of_ne hab with h | h
    · rw [max_eq_right h.le] at hmax
      rw [div_le_one (by linarith)]
      linarith
    · rw [min_eq_right h.le] at hmin
      rw [div_le_iff_of_neg (by linarith)]
      linarith
  refine ⟨(1 - t) • p i + t • p (finRotate n i), ?_, ?_, ?_⟩
  · rw [Polygon.edgeSet, affineSegment_eq_segment, segment_eq_image]
    exact ⟨t, ⟨ht0, ht1⟩, rfl⟩
  · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, t, a, b]
    have hba : (p (finRotate n i)).im - (p i).im ≠ 0 := sub_ne_zero.mpr hab.symm
    field_simp
    ring
  · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, t, a, b]
    ring

private lemma edgeSet_im_unique {n : ℕ} (p : Polygon ℂ n) (i : Fin n) {y : ℝ}
    (hab : (p i).im ≠ (p (finRotate n i)).im) {w : ℂ}
    (hw : w ∈ p.edgeSet ℝ i) (him : w.im = y) :
    w.re = (p i).re + ((y - (p i).im) / ((p (finRotate n i)).im - (p i).im)) *
      ((p (finRotate n i)).re - (p i).re) := by
  rw [Polygon.edgeSet, affineSegment_eq_segment, segment_eq_image] at hw
  rcases hw with ⟨t, _, rfl⟩
  have hba : (p (finRotate n i)).im - (p i).im ≠ 0 := sub_ne_zero.mpr hab.symm
  have ht : t = (y - (p i).im) / ((p (finRotate n i)).im - (p i).im) := by
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero] at him
    rw [eq_div_iff hba]
    linarith
  rw [ht]
  simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  ring

private lemma even_sign_changes {n : ℕ} (f : Fin n → Bool) :
    Even {i : Fin n | f i ≠ f (finRotate n i)}.ncard := by
  classical
  have hcard : {i : Fin n | f i ≠ f (finRotate n i)}.ncard =
      (Finset.univ.filter (fun i : Fin n => f i ≠ f (finRotate n i))).card := by
    rw [Set.ncard_eq_toFinset_card']
    congr 1
    ext i
    simp
  rw [hcard, ← ZMod.natCast_eq_zero_iff_even]
  let g : Fin n → ZMod 2 := fun i => if f i then 1 else 0
  have hterm : ∀ i : Fin n,
      (if f i ≠ f (finRotate n i) then (1 : ZMod 2) else 0) = g i + g (finRotate n i) := by
    intro i
    dsimp only [g]
    cases h1 : f i <;> cases h2 : f (finRotate n i) <;> decide
  calc ((Finset.univ.filter (fun i : Fin n => f i ≠ f (finRotate n i))).card : ZMod 2)
      = ∑ i : Fin n, if f i ≠ f (finRotate n i) then (1 : ZMod 2) else 0 := by
        rw [Finset.sum_boole]
    _ = ∑ i : Fin n, (g i + g (finRotate n i)) := Finset.sum_congr rfl (fun i _ => hterm i)
    _ = (∑ i : Fin n, g i) + (∑ i : Fin n, g (finRotate n i)) := Finset.sum_add_distrib
    _ = (∑ i : Fin n, g i) + (∑ i : Fin n, g i) := by
        congr 1
        exact Equiv.sum_comp (finRotate n) g
    _ = 0 := by
        rw [← two_mul]
        have : (2 : ZMod 2) = 0 := rfl
        rw [this, zero_mul]

private lemma region_bounded {n : ℕ} (p : Polygon ℂ n) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ z ∈ region p, ‖z‖ ≤ R := by
  let M : ℝ := (∑ i : Fin n, ‖p i‖) + 1
  have hM : 0 < M := by
    have : 0 ≤ ∑ i : Fin n, ‖p i‖ := Finset.sum_nonneg (fun i _ => norm_nonneg _)
    linarith
  have hpM : ∀ i : Fin n, ‖p i‖ < M := by
    intro i
    have hle : ‖p i‖ ≤ ∑ j : Fin n, ‖p j‖ :=
      Finset.single_le_sum (fun j _ => norm_nonneg _) (Finset.mem_univ i)
    linarith
  refine ⟨2 * M, by linarith, ?_⟩
  have hsub : {z : ℂ | z ∉ p.boundary ℝ ∧ Odd {i : Fin n | Crosses p z i}.ncard} ⊆
      Metric.closedBall (0 : ℂ) (2 * M) := by
    intro z ⟨_, hodd⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have him : |z.im| ≤ M := by
      by_contra hgt
      push Not at hgt
      have hempty : {i : Fin n | Crosses p z i} = ∅ := by
        ext i
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hmin, hmax, _⟩
        have h1 : |(p i).im| < M := lt_of_le_of_lt (Complex.abs_im_le_norm _) (hpM i)
        have h2 : |(p (finRotate n i)).im| < M :=
          lt_of_le_of_lt (Complex.abs_im_le_norm _) (hpM (finRotate n i))
        rw [abs_lt] at h1 h2
        rcases lt_or_gt_of_ne (show z.im ≠ 0 by intro h0; rw [h0, abs_zero] at hgt; linarith) with hz | hz
        · have : z.im < -M := by linarith [abs_of_neg hz]
          have : -M < min (p i).im (p (finRotate n i)).im := lt_min h1.1 h2.1
          linarith
        · have : M < z.im := by linarith [abs_of_pos hz]
          have : max (p i).im (p (finRotate n i)).im < M := max_lt h1.2 h2.2
          linarith
      rw [hempty, Set.ncard_empty] at hodd
      exact Nat.not_even_iff_odd.mpr hodd (⟨0, rfl⟩ : Even 0)
    have hre_le : z.re ≤ M := by
      by_contra hgt
      push Not at hgt
      have hempty : {i : Fin n | Crosses p z i} = ∅ := by
        ext i
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨_, _, w, hw, _, hzw⟩
        have h1 : (p i).re < M := lt_of_le_of_lt (Complex.re_le_norm _) (hpM i)
        have h2 : (p (finRotate n i)).re < M :=
          lt_of_le_of_lt (Complex.re_le_norm _) (hpM (finRotate n i))
        have hwle := edgeSet_re_le p i hw
        linarith [max_lt h1 h2]
      rw [hempty, Set.ncard_empty] at hodd
      exact Nat.not_even_iff_odd.mpr hodd (⟨0, rfl⟩ : Even 0)
    have hre_ge : -M ≤ z.re := by
      by_contra hlt
      push Not at hlt
      let f : Fin n → Bool := fun i => decide ((p i).im ≤ z.im)
      have heq : {i : Fin n | Crosses p z i} = {i : Fin n | f i ≠ f (finRotate n i)} := by
        ext i
        simp only [Set.mem_setOf_eq, Crosses, f]
        constructor
        · rintro ⟨hmin, hmax, _⟩
          rcases le_or_gt (p i).im (p (finRotate n i)).im with h | h
          · rw [min_eq_left h] at hmin
            rw [max_eq_right h] at hmax
            have h1 : decide ((p i).im ≤ z.im) = true := decide_eq_true hmin
            have h2 : decide ((p (finRotate n i)).im ≤ z.im) = false := decide_eq_false (not_le.mpr hmax)
            rw [h1, h2]; decide
          · rw [min_eq_right h.le] at hmin
            rw [max_eq_left h.le] at hmax
            have h1 : decide ((p i).im ≤ z.im) = false := decide_eq_false (not_le.mpr hmax)
            have h2 : decide ((p (finRotate n i)).im ≤ z.im) = true := decide_eq_true hmin
            rw [h1, h2]; decide
        · intro hne
          have hminmax : min (p i).im (p (finRotate n i)).im ≤ z.im ∧
              z.im < max (p i).im (p (finRotate n i)).im := by
            by_cases h1 : (p i).im ≤ z.im
            · have h2 : ¬ (p (finRotate n i)).im ≤ z.im := by
                intro h2
                exact hne (by rw [decide_eq_true h1, decide_eq_true h2])
              push Not at h2
              exact ⟨le_trans (min_le_left _ _) h1, lt_of_lt_of_le h2 (le_max_right _ _)⟩
            · have h2 : (p (finRotate n i)).im ≤ z.im := by
                by_contra h2
                exact hne (by rw [decide_eq_false h1, decide_eq_false h2])
              push Not at h1
              exact ⟨le_trans (min_le_right _ _) h2, lt_of_lt_of_le h1 (le_max_left _ _)⟩
          obtain ⟨w, hw, hwim, _⟩ := edgeSet_im_point p i hminmax.1 hminmax.2
          have h1 : -M < (p i).re := (abs_lt.mp (lt_of_le_of_lt (Complex.abs_re_le_norm _) (hpM i))).1
          have h2 : -M < (p (finRotate n i)).re :=
            (abs_lt.mp (lt_of_le_of_lt (Complex.abs_re_le_norm _) (hpM (finRotate n i)))).1
          have hwge := edgeSet_re_ge p i hw
          exact ⟨hminmax.1, hminmax.2, w, hw, hwim, by linarith [lt_min h1 h2]⟩
      rw [heq] at hodd
      exact Nat.not_even_iff_odd.mpr hodd (even_sign_changes f)
    have hre : |z.re| ≤ M := abs_le.mpr ⟨hre_ge, hre_le⟩
    calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
      _ ≤ M + M := add_le_add hre him
      _ = 2 * M := by ring
  intro z hz
  have hmem := closure_minimal hsub Metric.isClosed_closedBall hz
  rwa [Metric.mem_closedBall, dist_zero_right] at hmem

private lemma boundary_isClosed {n : ℕ} (p : Polygon ℂ n) :
    IsClosed (p.boundary ℝ) := by
  rw [Polygon.boundary]
  refine isClosed_iUnion_of_finite (fun i => ?_)
  rw [Polygon.edgeSet, affineSegment_eq_segment, segment_eq_image]
  exact (isCompact_Icc.image (by fun_prop)).isClosed

private lemma interior_region_nonempty {n : ℕ} (p : Polygon ℂ n) (hne : (region p).Nonempty) :
    ∃ c : ℂ, ∃ r : ℝ, 0 < r ∧ Metric.ball c r ⊆ interior (region p) := by
  classical
  have hUne : {z : ℂ | z ∉ p.boundary ℝ ∧ Odd {i : Fin n | Crosses p z i}.ncard}.Nonempty :=
    closure_nonempty_iff.mp hne
  obtain ⟨z0, hz0_bd, hz0_odd⟩ := hUne
  have hopen_bd : IsOpen (p.boundary ℝ)ᶜ := (boundary_isClosed p).isOpen_compl
  obtain ⟨ε1, hε1, hball1⟩ := Metric.isOpen_iff.mp hopen_bd z0 hz0_bd
  -- Positive gap to any vertex with im > z0.im
  let above : Finset (Fin n) := Finset.univ.filter (fun i => z0.im < (p i).im)
  have hε2_ex : ∃ ε2 : ℝ, 0 < ε2 ∧ ε2 ≤ ε1 ∧ ∀ i : Fin n, z0.im < (p i).im → z0.im + ε2 ≤ (p i).im := by
    by_cases ha : above.Nonempty
    · obtain ⟨im, him, hmin⟩ := Finset.exists_min_image above (fun i => (p i).im) ha
      have hpos : 0 < (p im).im - z0.im := sub_pos.mpr (Finset.mem_filter.mp him).2
      refine ⟨min ε1 ((p im).im - z0.im), lt_min hε1 hpos, min_le_left _ _, ?_⟩
      intro i hi
      have hle := hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
      linarith [min_le_right ε1 ((p im).im - z0.im)]
    · refine ⟨ε1, hε1, le_rfl, ?_⟩
      intro i hi
      exact absurd ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩ ha
  obtain ⟨ε2, hε2, hε2_le, hgap⟩ := hε2_ex
  -- Continuity of crossing x-coordinate for each crossing edge
  have hδ_ex : ∀ i : Fin n, ∃ δ : ℝ, 0 < δ ∧
      ∀ w ∈ Metric.ball z0 δ, z0.im ≤ w.im → w.im < z0.im + ε2 →
        (Crosses p w i ↔ Crosses p z0 i) := by
    intro i
    set a := (p i).im
    set b := (p (finRotate n i)).im
    have him_iff : ∀ w : ℂ, z0.im ≤ w.im → w.im < z0.im + ε2 →
        ((min a b ≤ w.im ∧ w.im < max a b) ↔ (min a b ≤ z0.im ∧ z0.im < max a b)) := by
      intro w hlo hhi
      have ha_iff : a ≤ w.im ↔ a ≤ z0.im := by
        constructor
        · intro h
          by_contra hlt
          push Not at hlt
          linarith [hgap i hlt]
        · intro h; linarith
      have hb_iff : b ≤ w.im ↔ b ≤ z0.im := by
        constructor
        · intro h
          by_contra hlt
          push Not at hlt
          linarith [hgap (finRotate n i) hlt]
        · intro h; linarith
      have ha_lt : w.im < a ↔ z0.im < a := by
        rw [← not_le, ← not_le, ha_iff]
      have hb_lt : w.im < b ↔ z0.im < b := by
        rw [← not_le, ← not_le, hb_iff]
      simp only [min_le_iff, lt_max_iff, ha_iff, hb_iff, ha_lt, hb_lt]
    by_cases hband : min a b ≤ z0.im ∧ z0.im < max a b
    · have hab : a ≠ b := by
        intro h; rw [h, min_self, max_self] at hband; linarith
      let xfun : ℝ → ℝ := fun y =>
        (p i).re + ((y - a) / (b - a)) * ((p (finRotate n i)).re - (p i).re)
      have hne_re : z0.re ≠ xfun z0.im := by
        intro heq
        obtain ⟨w, hw, hwim, hwre⟩ := edgeSet_im_point p i hband.1 hband.2
        have hzw : z0 = w := Complex.ext (by rw [heq, hwre]) hwim.symm
        rw [hzw] at hz0_bd
        exact hz0_bd (Set.mem_iUnion.mpr ⟨i, hw⟩)
      let g : ℂ → ℝ := fun w => w.re - xfun w.im
      have hgcont : Continuous g := by
        unfold g xfun
        fun_prop
      have hgnz : g z0 ≠ 0 := sub_ne_zero.mpr hne_re
      have hopen_nz : IsOpen {w : ℂ | g w ≠ 0} := isOpen_ne.preimage hgcont
      -- Even better: keep sign of g w equal to sign of g z0
      rcases lt_or_gt_of_ne hne_re with hlt | hgt
      · have hopen : IsOpen {w : ℂ | g w < 0} := isOpen_Iio.preimage hgcont
        obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen z0 (sub_neg.mpr hlt)
        refine ⟨δ, hδ, ?_⟩
        intro w hw hlo hhi
        have hgw : w.re < xfun w.im := sub_neg.mp (hball hw)
        have hwb : min a b ≤ w.im ∧ w.im < max a b := (him_iff w hlo hhi).mpr hband
        constructor
        · intro _
          obtain ⟨u, hu, huim, hure⟩ := edgeSet_im_point p i hband.1 hband.2
          exact ⟨hband.1, hband.2, u, hu, huim, by linarith⟩
        · intro _
          obtain ⟨u, hu, huim, hure⟩ := edgeSet_im_point p i hwb.1 hwb.2
          exact ⟨hwb.1, hwb.2, u, hu, huim, by linarith⟩
      · have hopen : IsOpen {w : ℂ | 0 < g w} := isOpen_Ioi.preimage hgcont
        obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen z0 (sub_pos.mpr hgt)
        refine ⟨δ, hδ, ?_⟩
        intro w hw hlo hhi
        have hgw : xfun w.im < w.re := sub_pos.mp (hball hw)
        constructor
        · rintro ⟨_, _, u, hu, huim, hure⟩
          have heq := edgeSet_im_unique p i hab hu huim
          linarith
        · rintro ⟨_, _, u, hu, huim, hure⟩
          have heq := edgeSet_im_unique p i hab hu huim
          linarith
    · refine ⟨1, zero_lt_one, ?_⟩
      intro w _ hlo hhi
      constructor
      · intro hw; exact absurd ((him_iff w hlo hhi).mp ⟨hw.1, hw.2.1⟩) hband
      · intro hz; exact absurd ⟨hz.1, hz.2.1⟩ hband
  choose δ hδ_pos hδ_iff using hδ_ex
  have hδmin_ex : ∃ δ0 : ℝ, 0 < δ0 ∧ δ0 ≤ ε2 ∧ ∀ i : Fin n, δ0 ≤ δ i := by
    by_cases hn : (Finset.univ : Finset (Fin n)).Nonempty
    · obtain ⟨im, _, hmin⟩ := Finset.exists_min_image Finset.univ δ hn
      refine ⟨min ε2 (δ im), lt_min hε2 (hδ_pos im), min_le_left _ _, ?_⟩
      intro i
      exact le_trans (min_le_right _ _) (hmin i (Finset.mem_univ i))
    · refine ⟨ε2, hε2, le_rfl, ?_⟩
      intro i
      exact absurd ⟨i, Finset.mem_univ i⟩ hn
  obtain ⟨δ0, hδ0, hδ0_le, hδ0_i⟩ := hδmin_ex
  let c : ℂ := z0 + ((δ0 / 2 : ℝ) : ℂ) * Complex.I
  refine ⟨c, δ0 / 4, by linarith, ?_⟩
  have hsub : Metric.ball c (δ0 / 4) ⊆ region p := by
    intro w hw
    apply subset_closure
    have hdist : dist w z0 < δ0 := by
      have hcz : dist c z0 = δ0 / 2 := by
        simp [c, dist_eq_norm, abs_of_pos hδ0]
      have htri := dist_triangle w c z0
      rw [Metric.mem_ball] at hw
      linarith
    have hw_im_gt : z0.im < w.im := by
      rw [Metric.mem_ball, dist_eq_norm] at hw
      have habs : |(w - c).im| < δ0 / 4 := lt_of_le_of_lt (Complex.abs_im_le_norm _) hw
      have hcim : c.im = z0.im + δ0 / 2 := by simp [c]
      rw [Complex.sub_im, hcim, abs_lt] at habs
      linarith
    have hw_im_lt : w.im < z0.im + ε2 := by
      have habs : |(w - z0).im| < δ0 := lt_of_le_of_lt (Complex.abs_im_le_norm _) (by simpa [dist_eq_norm] using hdist)
      rw [Complex.sub_im, abs_lt] at habs
      linarith
    refine ⟨hball1 (lt_of_lt_of_le hdist (le_trans hδ0_le hε2_le)), ?_⟩
    have heq : {i : Fin n | Crosses p w i} = {i : Fin n | Crosses p z0 i} := by
      ext i
      exact hδ_iff i w (lt_of_lt_of_le hdist (hδ0_i i)) hw_im_gt.le hw_im_lt
    rw [heq]
    exact hz0_odd
  exact interior_maximal hsub Metric.isOpen_ball


private lemma mem_interior_place_eventually {P : Set ℂ} {g : Circle × ℂ} {w : ℂ}
    (hw : w ∈ interior (place P g)) {gs : ℕ → Circle × ℂ}
    (hlim : Filter.Tendsto gs Filter.atTop (nhds g)) :
    ∀ᶠ n in Filter.atTop, w ∈ interior (place P (gs n)) := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior w hw
  have hball_P : Metric.ball ((g.1 : ℂ)⁻¹ * (w - g.2)) ε ⊆ P := by
    intro u hu
    have hmem : (g.1 : ℂ) * u + g.2 ∈ Metric.ball w ε := by
      rw [Metric.mem_ball, dist_eq_norm] at hu ⊢
      have heq : (g.1 : ℂ) * u + g.2 - w = (g.1 : ℂ) * (u - (g.1 : ℂ)⁻¹ * (w - g.2)) := by
        have hne : (g.1 : ℂ) ≠ 0 := Circle.coe_ne_zero g.1
        field_simp; ring
      rw [heq, norm_mul, Circle.norm_coe, one_mul]
      exact hu
    rcases interior_subset (hball hmem) with ⟨v, hvP, hveq⟩
    have hne : (g.1 : ℂ) ≠ 0 := Circle.coe_ne_zero g.1
    have huv : u = v := by
      have : (g.1 : ℂ) * u = (g.1 : ℂ) * v := by linear_combination -hveq
      exact mul_left_cancel₀ hne this
    rwa [huv]
  have hcont : Continuous (fun h : Circle × ℂ => ((h.1 : ℂ)⁻¹ * (w - h.2))) := by
    refine Continuous.mul ?_ (continuous_const.sub continuous_snd)
    exact Continuous.inv₀ (continuous_subtype_val.comp continuous_fst) (fun h => Circle.coe_ne_zero h.1)
  have htend : Filter.Tendsto (fun n => ((gs n).1 : ℂ)⁻¹ * (w - (gs n).2))
      Filter.atTop (nhds ((g.1 : ℂ)⁻¹ * (w - g.2))) :=
    (hcont.tendsto g).comp hlim
  have hev : ∀ᶠ n in Filter.atTop,
      dist (((gs n).1 : ℂ)⁻¹ * (w - (gs n).2)) ((g.1 : ℂ)⁻¹ * (w - g.2)) < ε / 2 :=
    htend.eventually (Metric.ball_mem_nhds _ (by linarith))
  filter_upwards [hev] with n hn
  have hsub : Metric.ball w (ε / 2) ⊆ place P (gs n) := by
    intro y hy
    refine ⟨((gs n).1 : ℂ)⁻¹ * (y - (gs n).2), hball_P ?_, ?_⟩
    · rw [Metric.mem_ball] at hy ⊢
      have hd1 : dist (((gs n).1 : ℂ)⁻¹ * (y - (gs n).2)) (((gs n).1 : ℂ)⁻¹ * (w - (gs n).2)) < ε / 2 := by
        rw [dist_eq_norm] at hy ⊢
        have heq : ((gs n).1 : ℂ)⁻¹ * (y - (gs n).2) - ((gs n).1 : ℂ)⁻¹ * (w - (gs n).2) =
            ((gs n).1 : ℂ)⁻¹ * (y - w) := by ring
        rw [heq, norm_mul, norm_inv, Circle.norm_coe, inv_one, one_mul]
        exact hy
      linarith [dist_triangle (((gs n).1 : ℂ)⁻¹ * (y - (gs n).2))
        (((gs n).1 : ℂ)⁻¹ * (w - (gs n).2)) ((g.1 : ℂ)⁻¹ * (w - g.2))]
    · have hne : ((gs n).1 : ℂ) ≠ 0 := Circle.coe_ne_zero (gs n).1
      field_simp; ring
  exact interior_maximal hsub Metric.isOpen_ball (Metric.mem_ball_self (by linarith))

theorem OMA.solution : OMA.R_mo_296204_R1.H3 := by
  classical
  intro n _ p F hfin hdisj
  by_cases hne : (region p).Nonempty
  · obtain ⟨R, hR, hbd⟩ := region_bounded p
    obtain ⟨c, r, hr, hball_c⟩ := interior_region_nonempty p hne
    have hc_reg : c ∈ region p := interior_subset (hball_c (Metric.mem_ball_self hr))
    let φ : Circle × ℂ → ℂ := fun g => (g.1 : ℂ) * c + g.2
    have hball_place : ∀ g : Circle × ℂ, Metric.ball (φ g) r ⊆ interior (place (region p) g) := by
      intro g
      have hsub : Metric.ball (φ g) r ⊆ place (region p) g := by
        intro w hw
        refine ⟨(g.1 : ℂ)⁻¹ * (w - g.2), interior_subset (hball_c ?_), ?_⟩
        · rw [Metric.mem_ball, dist_eq_norm] at hw ⊢
          have h1 : (g.1 : ℂ)⁻¹ * (w - g.2) - c = (g.1 : ℂ)⁻¹ * (w - φ g) := by
            have hne : (g.1 : ℂ) ≠ 0 := Circle.coe_ne_zero g.1
            simp only [φ]; field_simp; ring
          rw [h1, norm_mul, norm_inv, Circle.norm_coe, inv_one, one_mul]
          exact hw
        · have hne : (g.1 : ℂ) ≠ 0 := Circle.coe_ne_zero g.1
          field_simp; ring
      exact interior_maximal hsub Metric.isOpen_ball
    -- For each radius m, compact box K m and uniform cardinality bound N m
    let K : ℕ → Set (Circle × ℂ) := fun m => Set.univ ×ˢ Metric.closedBall (0 : ℂ) ((m : ℝ) + 3 * R)
    have hK_comp : ∀ m, IsCompact (K m) := fun m =>
      isCompact_univ.prod (isCompact_closedBall _ _)
    have hK_nonempty : ∀ m, (1, (0 : ℂ)) ∈ K m := by
      intro m
      refine ⟨Set.mem_univ _, ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, norm_zero]
      positivity
    -- Finite cover of closedBall 0 (m + 2*R) by balls of radius r/2
    have hcov_ex : ∀ m : ℕ, ∃ C : Finset ℂ,
        Metric.closedBall (0 : ℂ) ((m : ℝ) + 2 * R) ⊆ ⋃ x ∈ C, Metric.ball x (r / 2) := by
      intro m
      obtain ⟨C, _, hC⟩ := (isCompact_closedBall (0 : ℂ) ((m : ℝ) + 2 * R)).elim_nhds_subcover
        (fun x => Metric.ball x (r / 2)) (fun x _ => Metric.ball_mem_nhds x (by linarith))
      exact ⟨C, hC⟩
    choose C hC using hcov_ex
    let N : ℕ → ℕ := fun m => (C m).card
    let Fm : ℕ → ℕ → Set (Circle × ℂ) := fun m k =>
      {g ∈ F k | (place (region p) g ∩ Metric.closedBall (0 : ℂ) (m : ℝ)).Nonempty}
    have hFm_sub_K : ∀ m k, Fm m k ⊆ K m := by
      intro m k g hg
      rcases hg.2 with ⟨w, ⟨z1, hz1, rfl⟩, hw⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hw
      refine ⟨Set.mem_univ _, ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have h1 : ‖(g.1 : ℂ) * z1‖ ≤ R := by
        rw [norm_mul, Circle.norm_coe, one_mul]; exact hbd z1 hz1
      have h2 : g.2 = ((g.1 : ℂ) * z1 + g.2) - (g.1 : ℂ) * z1 := by ring
      rw [h2]
      calc ‖((g.1 : ℂ) * z1 + g.2) - (g.1 : ℂ) * z1‖
          ≤ ‖(g.1 : ℂ) * z1 + g.2‖ + ‖(g.1 : ℂ) * z1‖ := norm_sub_le _ _
        _ ≤ (m : ℝ) + R := add_le_add hw h1
        _ ≤ (m : ℝ) + 3 * R := by linarith
    have hFm_card : ∀ m k, ((hfin k).subset (fun _ (hg : _ ∈ Fm m k) => hg.1)).toFinset.card ≤ N m := by
      intro m k
      set S := ((hfin k).subset (fun _ (hg : _ ∈ Fm m k) => hg.1)).toFinset
      have hsep : ∀ g1 ∈ S, ∀ g2 ∈ S, g1 ≠ g2 → r ≤ dist (φ g1) (φ g2) := by
        intro g1 hg1 g2 hg2 hne
        have h1 : g1 ∈ F k := (Set.Finite.mem_toFinset _).mp hg1 |>.1
        have h2 : g2 ∈ F k := (Set.Finite.mem_toFinset _).mp hg2 |>.1
        by_contra hlt
        push Not at hlt
        have hd := hdisj k h1 h2 hne
        have hm1 : φ g2 ∈ interior (place (region p) g1) :=
          hball_place g1 (by rwa [Metric.mem_ball, dist_comm])
        have hm2 : φ g2 ∈ interior (place (region p) g2) :=
          hball_place g2 (Metric.mem_ball_self hr)
        exact Set.disjoint_left.mp hd hm1 hm2
      have hphi_mem : ∀ g ∈ S, ∃ x ∈ C m, φ g ∈ Metric.ball x (r / 2) := by
        intro g hg
        have hgFm : g ∈ Fm m k := (Set.Finite.mem_toFinset _).mp hg
        rcases hgFm.2 with ⟨w, ⟨z1, hz1, rfl⟩, hw⟩
        rw [Metric.mem_closedBall, dist_zero_right] at hw
        have hphi_bd : φ g ∈ Metric.closedBall (0 : ℂ) ((m : ℝ) + 2 * R) := by
          rw [Metric.mem_closedBall, dist_zero_right]
          have hdiff : φ g - ((g.1 : ℂ) * z1 + g.2) = (g.1 : ℂ) * (c - z1) := by
            simp only [φ]; ring
          have hnd : ‖φ g - ((g.1 : ℂ) * z1 + g.2)‖ ≤ 2 * R := by
            rw [hdiff, norm_mul, Circle.norm_coe, one_mul]
            calc ‖c - z1‖ ≤ ‖c‖ + ‖z1‖ := norm_sub_le c z1
              _ ≤ R + R := add_le_add (hbd c hc_reg) (hbd z1 hz1)
              _ = 2 * R := by ring
          linarith [norm_le_insert' (φ g) ((g.1 : ℂ) * z1 + g.2)]
        rcases Set.mem_iUnion₂.mp (hC m hphi_bd) with ⟨x, hxC, hmem⟩
        exact ⟨x, hxC, hmem⟩
      choose ψ hψC hψball using hphi_mem
      have hψ_inj : ∀ (g1 : Circle × ℂ) (hg1 : g1 ∈ S) (g2 : Circle × ℂ) (hg2 : g2 ∈ S),
          ψ g1 hg1 = ψ g2 hg2 → g1 = g2 := by
        intro g1 hg1 g2 hg2 heq
        by_contra hne
        have hge := hsep g1 hg1 g2 hg2 hne
        have hb1 := hψball g1 hg1
        have hb2 := hψball g2 hg2
        rw [heq] at hb1
        rw [Metric.mem_ball] at hb1 hb2
        have htri := dist_triangle (φ g1) (ψ g2 hg2) (φ g2)
        rw [dist_comm (ψ g2 hg2) (φ g2)] at htri
        linarith
      exact Finset.card_le_card_of_injOn (fun g => if h : g ∈ S then ψ g h else 0)
        (fun g hg => by
          have hg' : g ∈ S := hg
          simp only [dif_pos hg']
          exact hψC g hg')
        (fun g1 hg1 g2 hg2 heq => by
          have hg1' : g1 ∈ S := hg1
          have hg2' : g2 ∈ S := hg2
          simp only [dif_pos hg1', dif_pos hg2'] at heq
          exact hψ_inj g1 hg1' g2 hg2' heq)
    -- Encode Fm m k into Fin (N m) → Bool × ↥(K m)
    haveI : ∀ m, CompactSpace ↥(K m) := fun m => isCompact_iff_compactSpace.mp (hK_comp m)
    let X := ∀ m : ℕ, Fin (N m) → Bool × ↥(K m)
    have henc : ∀ k m, ∃ f : Fin (N m) → Bool × ↥(K m),
        (∀ i, (f i).1 = true → ((f i).2 : Circle × ℂ) ∈ Fm m k) ∧
        (∀ g ∈ Fm m k, ∃ i, (f i).1 = true ∧ ((f i).2 : Circle × ℂ) = g) := by
      intro k m
      set S := ((hfin k).subset (fun _ (hg : _ ∈ Fm m k) => hg.1)).toFinset
      have hle : S.card ≤ N m := hFm_card m k
      let l : List (Circle × ℂ) := S.toList
      have hlen : l.length = S.card := Finset.length_toList S
      let dflt : ↥(K m) := ⟨(1, 0), hK_nonempty m⟩
      refine ⟨fun i =>
        if h : i.val < l.length then
          (true, ⟨l.get ⟨i.val, h⟩, hFm_sub_K m k ((Set.Finite.mem_toFinset _).mp (Finset.mem_toList.mp (List.get_mem l ⟨i.val, h⟩)))⟩)
        else (false, dflt), ?_, ?_⟩
      · intro i hi
        by_cases h : i.val < l.length
        · simp only [dif_pos h]
          exact (Set.Finite.mem_toFinset _).mp (Finset.mem_toList.mp (List.get_mem l ⟨i.val, h⟩))
        · simp only [dif_neg h] at hi
          exact absurd hi (by decide)
      · intro g hg
        have hgS : g ∈ S := (Set.Finite.mem_toFinset _).mpr hg
        have hgl : g ∈ l := Finset.mem_toList.mpr hgS
        obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hgl
        refine ⟨⟨idx.val, lt_of_lt_of_le idx.isLt (by omega)⟩, ?_, ?_⟩
        · simp [idx.isLt]
        · simp only [dif_pos idx.isLt]
          exact hidx
    choose a ha_mem ha_surj using henc
    -- Extract a convergent subsequence in the compact first-countable space X
    obtain ⟨L, _, σ, hσ_mono, hσ_lim⟩ :=
      (isCompact_univ (X := X)).tendsto_subseq (fun k => Set.mem_univ (a k))
    let G : Set (Circle × ℂ) :=
      {g | ∃ m i, (L m i).1 = true ∧ ((L m i).2 : Circle × ℂ) = g}
    refine ⟨G, ?_, ?_⟩
    · -- PairwiseDisjoint
      intro g1 hg1 g2 hg2 hne
      dsimp only [Function.onFun]
      rw [Set.disjoint_left]
      intro w hw1 hw2
      rcases hg1 with ⟨m1, i1, ht1, rfl⟩
      rcases hg2 with ⟨m2, i2, ht2, rfl⟩
      have hlim1 : Filter.Tendsto (fun k => a (σ k) m1 i1) Filter.atTop (nhds (L m1 i1)) :=
        (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hσ_lim) m1)) i1
      have hlim2 : Filter.Tendsto (fun k => a (σ k) m2 i2) Filter.atTop (nhds (L m2 i2)) :=
        (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hσ_lim) m2)) i2
      have hbool1 : ∀ᶠ k in Filter.atTop, (a (σ k) m1 i1).1 = true := by
        have := (continuous_fst.tendsto _).comp hlim1
        rw [ht1] at this
        exact this.eventually (isOpen_discrete {true} |>.mem_nhds rfl)
      have hbool2 : ∀ᶠ k in Filter.atTop, (a (σ k) m2 i2).1 = true := by
        have := (continuous_fst.tendsto _).comp hlim2
        rw [ht2] at this
        exact this.eventually (isOpen_discrete {true} |>.mem_nhds rfl)
      have hg1_lim : Filter.Tendsto (fun k => ((a (σ k) m1 i1).2 : Circle × ℂ))
          Filter.atTop (nhds ((L m1 i1).2 : Circle × ℂ)) :=
        (continuous_subtype_val.comp continuous_snd).continuousAt.tendsto.comp hlim1
      have hg2_lim : Filter.Tendsto (fun k => ((a (σ k) m2 i2).2 : Circle × ℂ))
          Filter.atTop (nhds ((L m2 i2).2 : Circle × ℂ)) :=
        (continuous_subtype_val.comp continuous_snd).continuousAt.tendsto.comp hlim2
      have hint1 := mem_interior_place_eventually hw1 hg1_lim
      have hint2 := mem_interior_place_eventually hw2 hg2_lim
      have hne_ev : ∀ᶠ k in Filter.atTop,
          ((a (σ k) m1 i1).2 : Circle × ℂ) ≠ ((a (σ k) m2 i2).2 : Circle × ℂ) :=
        (hg1_lim.prodMk_nhds hg2_lim).eventually (isClosed_diagonal.isOpen_compl.mem_nhds hne)
      obtain ⟨k, hk1, hk2, hi1, hi2, hkne⟩ :=
        (hbool1.and (hbool2.and (hint1.and (hint2.and hne_ev)))).exists
      have hmem1 : ((a (σ k) m1 i1).2 : Circle × ℂ) ∈ F (σ k) := (ha_mem (σ k) m1 i1 hk1).1
      have hmem2 : ((a (σ k) m2 i2).2 : Circle × ℂ) ∈ F (σ k) := (ha_mem (σ k) m2 i2 hk2).1
      exact Set.disjoint_left.mp (hdisj (σ k) hmem1 hmem2 hkne) hi1 hi2
    · -- Covering of eventually-covered points
      intro z ⟨K0, hK0⟩
      obtain ⟨m, hm⟩ := exists_nat_ge ‖z‖
      have hex_idx : ∀ k ≥ K0, ∃ i : Fin (N m),
          (a (σ k) m i).1 = true ∧ z ∈ place (region p) ((a (σ k) m i).2 : Circle × ℂ) := by
        intro k hk
        have hσk : K0 ≤ σ k := le_trans hk (hσ_mono.id_le k)
        rcases Set.mem_iUnion₂.mp (hK0 (σ k) hσk) with ⟨g, hgF, hzg⟩
        have hgFm : g ∈ Fm m (σ k) := ⟨hgF, z, hzg, by rwa [Metric.mem_closedBall, dist_zero_right]⟩
        obtain ⟨i, hi_true, hi_eq⟩ := ha_surj (σ k) m g hgFm
        exact ⟨i, hi_true, by rwa [hi_eq]⟩
      -- By pigeonhole on Fin (N m), some index i occurs infinitely often
      have hfreq : ∃ i : Fin (N m), ∃ᶠ k in Filter.atTop,
          (a (σ k) m i).1 = true ∧ z ∈ place (region p) ((a (σ k) m i).2 : Circle × ℂ) := by
        by_contra hall
        push Not at hall
        have hfin_ev := Filter.eventually_all.mpr hall
        obtain ⟨k, hk0, hknot⟩ := (Filter.eventually_ge_atTop K0 |>.and hfin_ev).exists
        obtain ⟨i, hi1, hi2⟩ := hex_idx k hk0
        exact hknot i hi1 hi2
      obtain ⟨i, hi_freq⟩ := hfreq
      have hlim : Filter.Tendsto (fun k => a (σ k) m i) Filter.atTop (nhds (L m i)) :=
        (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hσ_lim) m)) i
      have hL_true : (L m i).1 = true := by
        have hbool : ∀ᶠ k in Filter.atTop, (a (σ k) m i).1 = (L m i).1 :=
          ((continuous_fst.tendsto _).comp hlim).eventually (isOpen_discrete {(L m i).1} |>.mem_nhds rfl)
        obtain ⟨k, ⟨hk1, _⟩, hkeq⟩ := (hi_freq.and_eventually hbool).exists
        exact hkeq.symm.trans hk1
      have hg_mem : ((L m i).2 : Circle × ℂ) ∈ G := ⟨m, i, hL_true, rfl⟩
      refine Set.mem_iUnion₂.mpr ⟨((L m i).2 : Circle × ℂ), hg_mem, ?_⟩
      set g := ((L m i).2 : Circle × ℂ)
      have hg_lim : Filter.Tendsto (fun k => ((a (σ k) m i).2 : Circle × ℂ)) Filter.atTop (nhds g) :=
        (continuous_subtype_val.comp continuous_snd).continuousAt.tendsto.comp hlim
      have hcont : Continuous (fun h : Circle × ℂ => ((h.1 : ℂ)⁻¹ * (z - h.2))) := by
        refine Continuous.mul ?_ (continuous_const.sub continuous_snd)
        exact Continuous.inv₀ (continuous_subtype_val.comp continuous_fst) (fun h => Circle.coe_ne_zero h.1)
      have hu_lim : Filter.Tendsto (fun k => (((a (σ k) m i).2 : Circle × ℂ).1 : ℂ)⁻¹ *
          (z - ((a (σ k) m i).2 : Circle × ℂ).2)) Filter.atTop (nhds ((g.1 : ℂ)⁻¹ * (z - g.2))) :=
        (hcont.tendsto g).comp hg_lim
      have hu_freq : ∃ᶠ k in Filter.atTop,
          (((a (σ k) m i).2 : Circle × ℂ).1 : ℂ)⁻¹ * (z - ((a (σ k) m i).2 : Circle × ℂ).2) ∈ region p := by
        refine hi_freq.mono (fun k ⟨_, hzk⟩ => ?_)
        rcases hzk with ⟨v, hv, hveq⟩
        have hne : (((a (σ k) m i).2 : Circle × ℂ).1 : ℂ) ≠ 0 := Circle.coe_ne_zero _
        have : (((a (σ k) m i).2 : Circle × ℂ).1 : ℂ)⁻¹ * (z - ((a (σ k) m i).2 : Circle × ℂ).2) = v := by
          rw [← hveq]; field_simp; ring
        rwa [this]
      have hu_in : (g.1 : ℂ)⁻¹ * (z - g.2) ∈ region p :=
        isClosed_closure.mem_of_frequently_of_tendsto hu_freq hu_lim
      refine ⟨(g.1 : ℂ)⁻¹ * (z - g.2), hu_in, ?_⟩
      have hne : (g.1 : ℂ) ≠ 0 := Circle.coe_ne_zero g.1
      field_simp; ring
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨∅, Set.pairwiseDisjoint_empty, ?_⟩
    intro z ⟨K0, hK0⟩
    have hz := hK0 K0 le_rfl
    simp [hne, place] at hz
