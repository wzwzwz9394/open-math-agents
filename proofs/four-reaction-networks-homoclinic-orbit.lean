import OMAStatements.S_four_reaction_networks_homoclinic_orbit

/-!
Problem: Can any of seven four-reaction networks have a homoclinic orbit?
Upstream: statements/four-reaction-networks-homoclinic-orbit.lean
  (declaration OMA.S_four_reaction_networks_homoclinic_orbit.main)
Credit: @drdedge (statement and first proof, #350565); @agi2029 (this shorter, independent proof)

PROOF. The answer is yes, already for the first network `2X → 3X`, `Y → ∅`, `X + Y → 2Y`, `2Y → 2X`: with the rate
constants `2e/9, 1, 1, 1/(2e)` it has a homoclinic orbit for some `e` in `[1, 12]` (numerically `e` is between 4 and 5).

Outline. In the coordinates `x`, `y/e` the system is

  `x' = e (y - x/3) (y - 2x/3)`,  `y' = y (x - y - 1)`,

whose positive equilibria are the saddle `S = (3, 2)` and the point `F = (3/2, 1/2)`, for every `e`.

1. (`stay_out`, `stay_in`, `first_exit`, `open_ex`, `hit_cont`) Real-variable lemmas on barriers and hitting times.
2. (`eA`, `eO`, `eI`) Seventeen oriented straight segments: six are crossed inwards by the flow for all `e` in `[1, 12]`,
   six for `e = 1`, and five are crossed outwards for `e = 12`. Each is a quadratic inequality in one variable.
3. (`flow_exists`, `exists_flow`) The field is cut off outside a box to get a global flow, continuous in `e` as well.
4. (`Sys.conv`, `Sys.near`) A path which stays in a compact region where `y` is monotone converges to `S` or `F`, and it
   cannot converge to `F`, because paths turn around `F`.
5. (`Sys.phaseA`, `Sys.phaseB`) From `(h+1, h)`, `h < 2` close to 2, the path runs down and crosses the line `x = y + 1`
   below `F`; then it rises until it crosses that line again below `h`, or passes above `h` (or beyond `x = 10`), or
   returns exactly to `(h+1, h)`.
6. (`Sys.ret`) The first happens for `e = 1`, the second for `e = 12`, and both are open conditions on `e`. As
   `[1, 12]` is connected, for some `e` the path returns exactly.
7. (`Sys.hom`) Let `h → 2`. A limit of the lower crossing points gives a path which stays in the two compact regions
   for all negative and all positive times, so it converges to `S` at both ends.

Scope. One network and one unspecified rate parameter in an explicit interval; nothing is claimed here about the other
six networks, nor about uniqueness or stability.
-/

namespace Hom
open Set Filter Topology

lemma right_pos {φ : ℝ → ℝ} {d x : ℝ} (hφ : HasDerivAt φ d x) (h0 : 0 ≤ φ x) (h : φ x = 0 → 0 < d) :
    ∀ᶠ t in 𝓝[>] x, 0 < φ t := by
  rcases h0.eq_or_lt with h1 | h1
  · have h3 : ∀ᶠ t in 𝓝[≠] x, 0 < slope φ x t :=
      (hasDerivAt_iff_tendsto_slope.1 hφ).eventually (lt_mem_nhds (h h1.symm))
    filter_upwards [h3.filter_mono (nhdsWithin_mono x (fun t (ht : x < t) => ht.ne')),
      self_mem_nhdsWithin] with t ht hxt
    rwa [slope_def_field, ← h1, sub_zero, div_pos_iff_of_pos_right (sub_pos.2 hxt)] at ht
  · exact (hφ.continuousAt.eventually (lt_mem_nhds h1)).filter_mono nhdsWithin_le_nhds

/-- a finite family of barriers which the path never crosses downwards -/
lemma stay_out {ι : Type*} [Finite ι] {g g' : ι → ℝ → ℝ} {T : ℝ}
    (hd : ∀ i t, HasDerivAt (g i) (g' i t) t) (h0 : ∀ i, 0 ≤ g i 0)
    (h : ∀ t ∈ Icc 0 T, (∀ i, 0 ≤ g i t) → ∀ i, g i t = 0 → 0 < g' i t) :
    ∀ t ∈ Icc 0 T, ∀ i, 0 ≤ g i t := by
  have hc : ∀ i, Continuous (g i) := fun i => continuous_iff_continuousAt.2 fun t => (hd i t).continuousAt
  have hcl : IsClosed {t | ∀ i, 0 ≤ g i t} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (hc i)
  refine fun t ht => (IsClosed.Icc_subset_of_forall_mem_nhdsWithin (hcl.inter isClosed_Icc) h0 ?_ ht)
  rintro x ⟨hx, hx1⟩
  exact eventually_all.2 fun i => (right_pos (hd i x) (hx i) (h x ⟨hx1.1, hx1.2.le⟩ hx i)).mono fun _ => le_of_lt

/-- the dual statement: the path stays on the far side of the convex region -/
lemma stay_in {ι : Type*} [Finite ι] {g g' : ι → ℝ → ℝ} {T : ℝ}
    (hd : ∀ i t, HasDerivAt (g i) (g' i t) t) (h0 : ∃ i, g i 0 ≤ 0)
    (h : ∀ t ∈ Icc 0 T, (∀ i, 0 ≤ g i t) → ∀ i, g i t = 0 → g' i t < 0) :
    ∀ t ∈ Icc 0 T, ∃ i, g i t ≤ 0 := by
  have hc : ∀ i, Continuous (g i) := fun i => continuous_iff_continuousAt.2 fun t => (hd i t).continuousAt
  have hcl : IsClosed {t | ∃ i, g i t ≤ 0} := by
    simp only [ofPred_exists]
    exact isClosed_iUnion_of_finite fun i => isClosed_le (hc i) continuous_const
  refine fun t ht => (IsClosed.Icc_subset_of_forall_mem_nhdsWithin (hcl.inter isClosed_Icc) h0 ?_ ht)
  rintro x ⟨hx, hx1⟩
  by_cases hn : ∃ i, g i x < 0
  · obtain ⟨i, hi⟩ := hn
    exact ((((hc i).continuousAt.eventually (gt_mem_nhds hi)).filter_mono nhdsWithin_le_nhds)).mono
      fun t ht => ⟨i, le_of_lt ht⟩
  · push Not at hn
    obtain ⟨i, hi⟩ := hx
    have h1 := h x ⟨hx1.1, hx1.2.le⟩ hn i (le_antisymm hi (hn i))
    exact (right_pos (hd i x).neg (by simpa using hi) (fun _ => by simpa using h1)).mono
      fun t ht => ⟨i, by simp at ht; linarith⟩

/-- first exit from a closed set -/
lemma first_exit {X : Type*} [TopologicalSpace X] {z : ℝ → X} (hz : Continuous z) {K : Set X}
    (hK : IsClosed K) (h0 : z 0 ∈ K) (hn : ¬ ∀ t, 0 ≤ t → z t ∈ K) :
    ∃ T, 0 ≤ T ∧ (∀ t ∈ Icc 0 T, z t ∈ K) ∧ ¬ ∀ᶠ t in 𝓝[>] T, z t ∈ K := by
  by_contra hcon
  push Not at hcon
  refine hn fun t ht => ?_
  let A : Set ℝ := {t | ∀ s ∈ Icc 0 t, z s ∈ K}
  have hA : IsClosed (A ∩ Icc 0 t) := by
    have : A ∩ Icc 0 t = {r | ∀ s ∈ Icc (0:ℝ) t, z (min s r) ∈ K} ∩ Icc 0 t := by
      ext r
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨fun s hs => h1 _ ⟨le_min hs.1 h2.1, min_le_right _ _⟩, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨fun s hs => by simpa [min_eq_left hs.2] using h1 s ⟨hs.1, hs.2.trans h2.2⟩, h2⟩
    rw [this]
    refine IsClosed.inter ?_ isClosed_Icc
    simp only [ofPred_forall]
    exact isClosed_biInter fun s _ => hK.preimage (hz.comp (by fun_prop))
  have := IsClosed.Icc_subset_of_forall_mem_nhdsWithin hA
    (fun s hs => by have : s = 0 := le_antisymm hs.2 hs.1
                    rw [this]; exact h0) ?_ ⟨ht, le_rfl⟩
  · exact this t ⟨ht, le_rfl⟩
  · rintro x ⟨hx, hx1⟩
    have h2 := hcon x hx1.1 hx
    obtain ⟨u, hu, hu2⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 h2
    filter_upwards [Ioo_mem_nhdsGT hu] with r hr s hs
    rcases le_or_gt s x with h | h
    · exact hx s ⟨hs.1, h⟩
    · exact hu2 ⟨h, hs.2.trans_lt hr.2⟩

/-- openness of "at some time P, and Q until then" -/
lemma open_ex {Y : Type*} [TopologicalSpace Y] {P Q : Set (Y × ℝ)} (hP : IsOpen P) (hQ : IsOpen Q) :
    IsOpen {y | ∃ t, 0 ≤ t ∧ (y, t) ∈ P ∧ ∀ s ∈ Icc 0 t, (y, s) ∈ Q} := by
  rw [isOpen_iff_mem_nhds]
  rintro y ⟨t, ht, h1, h2⟩
  have e1 : ∀ᶠ y' in 𝓝 y, (y', t) ∈ P :=
    (Continuous.prodMk continuous_id continuous_const).continuousAt.eventually (hP.mem_nhds h1)
  have e2 : ∀ᶠ y' in 𝓝 y, ∀ s ∈ Icc 0 t, (y', s) ∈ Q :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => hQ.mem_nhds (h2 s hs)
  filter_upwards [e1, e2] with y' a b
  exact ⟨t, ht, a, b⟩

/-- the hitting time of a level that is crossed strictly is continuous -/
lemma hit_cont {Y : Type*} [TopologicalSpace Y] {g : Y × ℝ → ℝ} (hg : Continuous g) {T : Y → ℝ}
    (h0 : ∀ y, 0 ≤ T y) (h1 : ∀ y, ∀ t ∈ Ico 0 (T y), 0 < g (y, t))
    (h2 : ∀ y, ∀ᶠ t in 𝓝[>] (T y), g (y, t) < 0) : Continuous T := by
  rw [continuous_iff_continuousAt]
  intro y
  rw [ContinuousAt, tendsto_order]
  constructor
  · intro a ha
    rcases lt_or_ge a 0 with h | h
    · exact Eventually.of_forall fun y' => h.trans_le (h0 y')
    have e : ∀ᶠ y' in 𝓝 y, ∀ s ∈ Icc 0 a, 0 < g (y', s) :=
      isCompact_Icc.eventually_forall_of_forall_eventually fun s hs =>
        hg.continuousAt.eventually (lt_mem_nhds (h1 y s ⟨hs.1, hs.2.trans_lt ha⟩))
    filter_upwards [e] with y' h3
    by_contra hcon
    push Not at hcon
    have h4 := h3 (T y') ⟨h0 y', hcon⟩
    have h5 : ∀ᶠ t in 𝓝[>] (T y'), 0 < g (y', t) :=
      ((hg.comp (Continuous.prodMk continuous_const continuous_id)).continuousAt.eventually
        (lt_mem_nhds h4)).filter_mono nhdsWithin_le_nhds
    obtain ⟨t, a1, a2⟩ := ((h2 y').and h5).exists
    linarith
  · intro b hb
    obtain ⟨t, a1, a2, a3⟩ := ((h2 y).and (Ioo_mem_nhdsGT hb)).exists
    have e : ∀ᶠ y' in 𝓝 y, g (y', t) < 0 :=
      (hg.comp (Continuous.prodMk continuous_id continuous_const)).continuousAt.eventually (gt_mem_nhds a1)
    filter_upwards [e] with y' h3
    by_contra hcon
    push Not at hcon
    exact absurd (h1 y' t ⟨(h0 y).trans a2.le, by linarith⟩) (not_lt.2 h3.le)
end Hom

namespace Hom
noncomputable def fx (e x y : ℝ) : ℝ := e * (y - x / 3) * (y - 2 * x / 3)
noncomputable def fy (x y : ℝ) : ℝ := y * (x - y - 1)
lemma aff {e A B : ℝ} (e1 : 1 ≤ e) (e2 : e ≤ 12) (h1 : 0 < 1 * A + B) (h2 : 0 < 12 * A + B) : 0 < e * A + B := by
  rcases e1.eq_or_lt with h | h
  · rw [← h]; exact h1
  · nlinarith [mul_pos (sub_pos.2 h) h2, mul_nonneg (sub_nonneg.2 e2) h1.le]
lemma eA0 {e x y : ℝ} (e1 : 1 ≤ e) (e2 : e ≤ 12) (h1 : 0 ≤ 1000*x + -1100*y + -389) (hL : x - y - 1 ≤ 0) (hy : y < 2) (h : 149*x + -205*y + -37 = 0) :
    0 < 149 * fx e x y + -205 * fy x y := by
  have hu : 0 ≤ y - (51/100) := by linarith
  have hv : 0 < 2 - y := by linarith
  obtain rfl : x = -(-205*y + -37)/(149) := by linarith
  have h7 := aff e1 e2 (A := 149 * ((y - (-(-205*y + -37)/(149)) / 3) * (y - 2 * (-(-205*y + -37)/(149)) / 3))) (B := -205 * fy (-(-205*y + -37)/(149)) y) (by
    have h5 : 0 < (6336700/66603)*(y - (51/100)) + (4949566/199809)*(2 - y) := by linarith
    have h6 := mul_pos hv h5
    unfold fy; linarith) (by
    have h5 : 0 < (90800/22201)*(y - (51/100)) + (477424/66603)*(2 - y) := by linarith
    have h6 := mul_pos hv h5
    unfold fy; linarith)
  unfold fx; linarith
lemma eA1 {e x y : ℝ} (e1 : 1 ≤ e) (e2 : e ≤ 12) (h0 : 0 ≤ 149*x + -205*y + -37) (h2 : 0 ≤ 500*x + -400*y + -241) (hL : x - y - 1 ≤ 0) (hy : y ≤ 2) (h : 1000*x + -1100*y + -389 = 0) :
    0 < 1000 * fx e x y + -1100 * fy x y := by
  have hu : 0 ≤ y - (31/100) := by linarith
  have hv : 0 ≤ (51/100) - y := by linarith
  obtain rfl : x = -(-1100*y + -389)/(1000) := by linarith
  have h7 := aff e1 e2 (A := 1000 * ((y - (-(-1100*y + -389)/(1000)) / 3) * (y - 2 * (-(-1100*y + -389)/(1000)) / 3))) (B := -1100 * fy (-(-1100*y + -389)/(1000)) y) (by
    have p1 := mul_nonneg hu hu
    have p2 := mul_nonneg hu hv
    have p3 := mul_nonneg hv hv
    unfold fy; linarith) (by
    have p1 := mul_nonneg hu hu
    have p2 := mul_nonneg hu hv
    have p3 := mul_nonneg hv hv
    unfold fy; linarith)
  unfold fx; linarith
lemma eA2 {e x y : ℝ} (e1 : 1 ≤ e) (e2 : e ≤ 12) (h1 : 0 ≤ 1000*x + -1100*y + -389) (h3 : 0 ≤ 20*x + 0*y + -13) (hL : x - y - 1 ≤ 0) (hy : y ≤ 2) (h : 500*x + -400*y + -241 = 0) :
    0 < 500 * fx e x y + -400 * fy x y := by
  have hu : 0 ≤ y - (21/100) := by linarith
  have hv : 0 ≤ (31/100) - y := by linarith
  obtain rfl : x = -(-400*y + -241)/(500) := by linarith
  have h7 := aff e1 e2 (A := 500 * ((y - (-(-400*y + -241)/(500)) / 3) * (y - 2 * (-(-400*y + -241)/(500)) / 3))) (B := -400 * fy (-(-400*y + -241)/(500)) y) (by
    have p1 := mul_nonneg hu hu
    have p2 := mul_nonneg hu hv
    have p3 := mul_nonneg hv hv
    unfold fy; linarith) (by
    have p1 := mul_nonneg hu hu
    have p2 := mul_nonneg hu hv
    have p3 := mul_nonneg hv hv
    unfold fy; linarith)
  unfold fx; linarith
lemma eA3 {e x y : ℝ} (e1 : 1 ≤ e) (e2 : e ≤ 12) (h2 : 0 ≤ 500*x + -400*y + -241) (h4 : 0 ≤ 80*x + 220*y + -63) (hL : x - y - 1 ≤ 0) (hy : y ≤ 2) (h : 20*x + 0*y + -13 = 0) :
    0 < 20 * fx e x y + 0 * fy x y := by
  have hu : 0 ≤ y - (1/20) := by linarith
  have hv : 0 ≤ (21/100) - y := by linarith
  obtain rfl : x = -(0*y + -13)/(20) := by linarith
  have h7 := aff e1 e2 (A := 20 * ((y - (-(0*y + -13)/(20)) / 3) * (y - 2 * (-(0*y + -13)/(20)) / 3))) (B := 0 * fy (-(0*y + -13)/(20)) y) (by
    have p1 := mul_nonneg hu hu
    have p2 := mul_nonneg hu hv
    have p3 := mul_nonneg hv hv
    unfold fy; linarith) (by
    have p1 := mul_nonneg hu hu
    have p2 := mul_nonneg hu hv
    have p3 := mul_nonneg hv hv
    unfold fy; linarith)
  unfold fx; linarith
lemma eA4 {e x y : ℝ} (e1 : 1 ≤ e) (e2 : e ≤ 12) (h3 : 0 ≤ 20*x + 0*y + -13) (h5 : 0 ≤ 16*x + 484*y + -17) (hL : x - y - 1 ≤ 0) (hy : y ≤ 2) (h : 80*x + 220*y + -63 = 0) :
    0 < 80 * fx e x y + 220 * fy x y := by
  have hu : 0 ≤ y - (1/100) := by linarith
  have hv : 0 ≤ (1/20) - y := by linarith
  obtain rfl : x = -(220*y + -63)/(80) := by linarith
  have h7 := aff e1 e2 (A := 80 * ((y - (-(220*y + -63)/(80)) / 3) * (y - 2 * (-(220*y + -63)/(80)) / 3))) (B := 220 * fy (-(220*y + -63)/(80)) y) (by
    have p1 := mul_nonneg hu hu
    have p2 := mul_nonneg hu hv
    have p3 := mul_nonneg hv hv
    unfold fy; linarith) (by
    have p1 := mul_nonneg hu hu
    have p2 := mul_nonneg hu hv
    have p3 := mul_nonneg hv hv
    unfold fy; linarith)
  unfold fx; linarith
lemma eA5 {e x y : ℝ} (e1 : 1 ≤ e) (e2 : e ≤ 12) (h4 : 0 ≤ 80*x + 220*y + -63) (hL : x - y - 1 ≤ 0) (hy : y ≤ 2) (h : 16*x + 484*y + -17 = 0) :
    0 < 16 * fx e x y + 484 * fy x y := by
  have hu : 0 ≤ x - (19/25) := by linarith
  have hv : 0 ≤ (501/500) - x := by linarith
  obtain rfl : y = -(16*x + -17)/(484) := by linarith
  have h7 := aff e1 e2 (A := 16 * (((-(16*x + -17)/(484)) - x / 3) * ((-(16*x + -17)/(484)) - 2 * x / 3))) (B := 484 * fy x (-(16*x + -17)/(484))) (by
    have p1 := mul_nonneg hu hu
    have p2 := mul_nonneg hu hv
    have p3 := mul_nonneg hv hv
    unfold fy; linarith) (by
    have p1 := mul_nonneg hu hu
    have p2 := mul_nonneg hu hv
    have p3 := mul_nonneg hv hv
    unfold fy; linarith)
  unfold fx; linarith
lemma eO0 {x y : ℝ} (h1 : 0 ≤ 45*x + -30*y + -47) (hL : x - y - 1 ≤ 0) (hy : y < 2) (h : 41*x + -46*y + -31 = 0) :
    0 < 41 * fx 1 x y + -46 * fy x y := by
  have hu : 0 ≤ y - (19/30) := by linarith
  have hv : 0 < 2 - y := by linarith
  obtain rfl : x = -(-46*y + -31)/(41) := by linarith
  have h7 : 0 < 41 * fx 1 (-(-46*y + -31)/(41)) y + -46 * fy (-(-46*y + -31)/(41)) y := by
    have h5 : 0 < (1090/1681)*(y - (19/30)) + (22807/15129)*(2 - y) := by linarith
    have h6 := mul_pos hv h5
    unfold fx fy; linarith
  exact h7
lemma eO1 {x y : ℝ} (h0 : 0 ≤ 41*x + -46*y + -31) (h2 : 0 ≤ 3*x + 0*y + -4) (hL : x - y - 1 ≤ 0) (hy : y ≤ 2) (h : 45*x + -30*y + -47 = 0) :
    0 < 45 * fx 1 x y + -30 * fy x y := by
  have hu : 0 ≤ y - (13/30) := by linarith
  have hv : 0 ≤ (19/30) - y := by linarith
  obtain rfl : x = -(-30*y + -47)/(45) := by linarith
  have h7 : 0 < 45 * fx 1 (-(-30*y + -47)/(45)) y + -30 * fy (-(-30*y + -47)/(45)) y := by
    have p1 := mul_nonneg hu hu
    have p2 := mul_nonneg hu hv
    have p3 := mul_nonneg hv hv
    unfold fx fy; linarith
  exact h7
lemma eO2 {x y : ℝ} (h1 : 0 ≤ 45*x + -30*y + -47) (hL : x - y - 1 ≤ 0) (hy : y ≤ 2) (h : 3*x + 0*y + -4 = 0) :
    0 < 3 * fx 1 x y + 0 * fy x y := by
  have hu : 0 ≤ y - (1/3) := by linarith
  have hv : 0 ≤ (13/30) - y := by linarith
  obtain rfl : x = -(0*y + -4)/(3) := by linarith
  have h7 : 0 < 3 * fx 1 (-(0*y + -4)/(3)) y + 0 * fy (-(0*y + -4)/(3)) y := by
    have p1 := mul_nonneg hu hu
    have p2 := mul_nonneg hu hv
    have p3 := mul_nonneg hv hv
    unfold fx fy; linarith
  exact h7
lemma eO3 {x y : ℝ} (h4 : 0 ≤ -210*x + 510*y + 169) (hL : 0 ≤ x - y - 1) (hy : y ≤ 2) (h : 3*x + 18*y + -10 = 0) :
    0 < 3 * fx 1 x y + 18 * fy x y := by
  have hu : 0 ≤ x - (4/3) := by linarith
  have hv : 0 ≤ (23/15) - x := by linarith
  obtain rfl : y = -(3*x + -10)/(18) := by linarith
  have h7 : 0 < 3 * fx 1 x (-(3*x + -10)/(18)) + 18 * fy x (-(3*x + -10)/(18)) := by
    have p1 := mul_nonneg hu hu
    have p2 := mul_nonneg hu hv
    have p3 := mul_nonneg hv hv
    unfold fx fy; linarith
  exact h7
lemma eO4 {x y : ℝ} (h3 : 0 ≤ 3*x + 18*y + -10) (h5 : 0 ≤ -234*x + 132*y + 421) (hL : 0 ≤ x - y - 1) (hy : y ≤ 2) (h : -210*x + 510*y + 169 = 0) :
    0 < -210 * fx 1 x y + 510 * fy x y := by
  have hu : 0 ≤ y - (3/10) := by linarith
  have hv : 0 ≤ (8/15) - y := by linarith
  obtain rfl : x = -(510*y + 169)/(-210) := by linarith
  have h7 : 0 < -210 * fx 1 (-(510*y + 169)/(-210)) y + 510 * fy (-(510*y + 169)/(-210)) y := by
    have p1 := mul_nonneg hu hu
    have p2 := mul_nonneg hu hv
    have p3 := mul_nonneg hv hv
    unfold fx fy; linarith
  exact h7
lemma eO5 {x y : ℝ} (h4 : 0 ≤ -210*x + 510*y + 169) (hL : 0 ≤ x - y - 1) (hy : y ≤ 2) (h : -234*x + 132*y + 421 = 0) :
    0 < -234 * fx 1 x y + 132 * fy x y := by
  have hu : 0 ≤ y - (8/15) := by linarith
  have hv : 0 ≤ (11/6) - y := by linarith
  obtain rfl : x = -(132*y + 421)/(-234) := by linarith
  have h7 : 0 < -234 * fx 1 (-(132*y + 421)/(-234)) y + 132 * fy (-(132*y + 421)/(-234)) y := by
    have p1 := mul_nonneg hu hu
    have p2 := mul_nonneg hu hv
    have p3 := mul_nonneg hv hv
    unfold fx fy; linarith
  exact h7
lemma eI0 {x y : ℝ} (h1 : 0 ≤ 45*x + -15*y + -37) (hL : x - y - 1 ≤ 0) (hy : y ≤ 2) (h : 65*x + -85*y + -26 = 0) :
    0 < -65 * fx 12 x y + 85 * fy x y := by
  have hu : 0 ≤ y - (13/30) := by linarith
  have hv : 0 ≤ (39/20) - y := by linarith
  obtain rfl : x = -(-85*y + -26)/(65) := by linarith
  have h7 : 0 < -65 * fx 12 (-(-85*y + -26)/(65)) y + 85 * fy (-(-85*y + -26)/(65)) y := by
    have p1 := mul_nonneg hu hu
    have p2 := mul_nonneg hu hv
    have p3 := mul_nonneg hv hv
    unfold fx fy; linarith
  exact h7
lemma eI1 {x y : ℝ} (h0 : 0 ≤ 65*x + -85*y + -26) (h2 : 0 ≤ -5*x + 65*y + -17) (hL : x - y - 1 ≤ 0) (hy : y ≤ 2) (h : 45*x + -15*y + -37 = 0) :
    0 < -45 * fx 12 x y + 15 * fy x y := by
  have hu : 0 ≤ y - (1/3) := by linarith
  have hv : 0 ≤ (13/30) - y := by linarith
  obtain rfl : x = -(-15*y + -37)/(45) := by linarith
  have h7 : 0 < -45 * fx 12 (-(-15*y + -37)/(45)) y + 15 * fy (-(-15*y + -37)/(45)) y := by
    have p1 := mul_nonneg hu hu
    have p2 := mul_nonneg hu hv
    have p3 := mul_nonneg hv hv
    unfold fx fy; linarith
  exact h7
lemma eI2 {x y : ℝ} (h1 : 0 ≤ 45*x + -15*y + -37) (hL : x - y - 1 ≤ 0) (hy : y ≤ 2) (h : -5*x + 65*y + -17 = 0) :
    0 < 5 * fx 12 x y + -65 * fy x y := by
  have hu : 0 ≤ x - (14/15) := by linarith
  have hv : 0 ≤ (41/30) - x := by linarith
  obtain rfl : y = -(-5*x + -17)/(65) := by linarith
  have h7 : 0 < 5 * fx 12 x (-(-5*x + -17)/(65)) + -65 * fy x (-(-5*x + -17)/(65)) := by
    have p1 := mul_nonneg hu hu
    have p2 := mul_nonneg hu hv
    have p3 := mul_nonneg hv hv
    unfold fx fy; linarith
  exact h7
lemma eI3 {x y : ℝ} (h4 : 0 ≤ -690*x + -630*y + 4963) (hL : 0 ≤ x - y - 1) (hy : y ≤ 2) (h : -156*x + 846*y + -97 = 0) :
    0 < 156 * fx 12 x y + -846 * fy x y := by
  have hu : 0 ≤ x - (41/30) := by linarith
  have hv : 0 ≤ (91/15) - x := by linarith
  obtain rfl : y = -(-156*x + -97)/(846) := by linarith
  have h7 : 0 < 156 * fx 12 x (-(-156*x + -97)/(846)) + -846 * fy x (-(-156*x + -97)/(846)) := by
    have p1 := mul_nonneg hu hu
    have p2 := mul_nonneg hu hv
    have p3 := mul_nonneg hv hv
    unfold fx fy; linarith
  exact h7
lemma eI4 {x y : ℝ} (h3 : 0 ≤ -156*x + 846*y + -97) (hL : 0 ≤ x - y - 1) (hy : y ≤ 2) (h : -690*x + -630*y + 4963 = 0) :
    0 < 690 * fx 12 x y + 630 * fy x y := by
  have hu : 0 ≤ y - (37/30) := by linarith
  have hv : 0 ≤ 2 - y := by linarith
  obtain rfl : x = -(-630*y + 4963)/(-690) := by linarith
  have h7 : 0 < 690 * fx 12 (-(-630*y + 4963)/(-690)) y + 630 * fy (-(-630*y + 4963)/(-690)) y := by
    have p1 := mul_nonneg hu hu
    have p2 := mul_nonneg hu hv
    have p3 := mul_nonneg hv hv
    unfold fx fy; linarith
  exact h7
end Hom

namespace Hom
open Set Filter Topology Metric
open scoped NNReal

structure Flw {X : Type*} [TopologicalSpace X] (Φ : ℝ → X → X) : Prop where
  cont : Continuous (fun p : ℝ × X => Φ p.1 p.2)
  zero : ∀ v, Φ 0 v = v
  add : ∀ s t v, Φ (s + t) v = Φ s (Φ t v)

theorem flow_exists {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {V : E → E} {K C : ℝ≥0} (hK : LipschitzWith K V) (hC : ∀ v, ‖V v‖ ≤ C) :
    ∃ Φ : ℝ → E → E, Flw Φ ∧ ∀ v t, HasDerivAt (fun τ => Φ τ v) (V (Φ t v)) t := by
  have hloc : ∀ (v : E) (n : ℕ), ∃ α : ℝ → E, α 0 = v ∧
      ∀ t ∈ Ioo (-((n : ℝ) + 1)) (n + 1), HasDerivAt α (V (α t)) t := by
    intro v n
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    let t0 : Icc (-((n : ℝ) + 1)) (n + 1) := ⟨0, by constructor <;> linarith⟩
    have hP : IsPicardLindelof (fun _ => V) t0 v (C * (n + 1)) 0 C K :=
      IsPicardLindelof.of_time_independent (fun x _ => hC x) hK.lipschitzOnWith (by simp [t0])
    obtain ⟨α, h1, h2⟩ := hP.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    exact ⟨α, h1, fun t ht => (h2 t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩
  choose α h0 hd using hloc
  have agree : ∀ v n m, n ≤ m → EqOn (α v n) (α v m) (Ioo (-((n : ℝ) + 1)) (n + 1)) := by
    intro v n m hnm
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    have hnm' : (n : ℝ) ≤ m := by exact_mod_cast hnm
    refine ODE_solution_unique_of_mem_Ioo (v := fun _ => V) (s := fun _ => univ) (K := K) (t₀ := 0)
      (fun _ _ => hK.lipschitzOnWith) (by constructor <;> linarith)
      (fun t ht => ⟨hd v n t ht, mem_univ _⟩)
      (fun t ht => ⟨hd v m t ⟨by linarith [ht.1], by linarith [ht.2]⟩, mem_univ _⟩) (by rw [h0, h0])
  let Φ : ℝ → E → E := fun t v => α v ⌈|t|⌉₊ t
  have hΦ : ∀ v (n : ℕ), EqOn (fun t => Φ t v) (α v n) (Ioo (-((n : ℝ) + 1)) (n + 1)) := by
    intro v n t ht
    have h1 : |t| < (⌈|t|⌉₊ : ℝ) + 1 := by linarith [Nat.le_ceil |t|]
    rcases le_total ⌈|t|⌉₊ n with h | h
    · exact agree v _ _ h (abs_lt.1 h1)
    · exact (agree v _ _ h ht).symm
  have hder : ∀ v t, HasDerivAt (fun τ => Φ τ v) (V (Φ t v)) t := by
    intro v t
    have h1 : |t| < (⌈|t|⌉₊ : ℝ) + 1 := by linarith [Nat.le_ceil |t|]
    have ht := abs_lt.1 h1
    have h2 := hd v _ t ht
    exact h2.congr_of_eventuallyEq ((hΦ v _).eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2))
  have hz : ∀ v, Φ 0 v = v := fun v => h0 v _
  have huniq : ∀ (f g : ℝ → E), (∀ t, HasDerivAt f (V (f t)) t) → (∀ t, HasDerivAt g (V (g t)) t) →
      f 0 = g 0 → f = g := fun f g hf hg h =>
    ODE_solution_unique_univ (v := fun _ => V) (s := fun _ => univ) (K := K) (t₀ := 0)
      (fun _ => hK.lipschitzOnWith) (fun t => ⟨hf t, mem_univ _⟩) (fun t => ⟨hg t, mem_univ _⟩) h
  have hadd : ∀ s t v, Φ (s + t) v = Φ s (Φ t v) := by
    intro s t v
    have := huniq (fun s => Φ (s + t) v) (fun s => Φ s (Φ t v)) (fun s => by
      simpa using (hder v (s + t)).comp_add_const s t) (hder _) (by simp [hz])
    exact congrFun this s
  have hcd : ∀ v, Continuous fun t => Φ t v := fun v =>
    continuous_iff_continuousAt.2 fun t => (hder v t).continuousAt
  have hpos : ∀ v w t, 0 ≤ t → dist (Φ t v) (Φ t w) ≤ dist v w * Real.exp (K * t) := by
    intro v w t ht
    have := dist_le_of_trajectories_ODE (v := fun _ => V) (K := K) (a := 0) (b := t) (δ := dist v w)
      (fun _ => hK) (hcd v).continuousOn (fun t _ => (hder v t).hasDerivWithinAt)
      (hcd w).continuousOn (fun t _ => (hder w t).hasDerivWithinAt) (by simp [hz]) t ⟨ht, le_rfl⟩
    simpa using this
  have hneg : ∀ v w t, 0 ≤ t → dist (Φ (-t) v) (Φ (-t) w) ≤ dist v w * Real.exp (K * t) := by
    intro v w t ht
    have hr : ∀ v t, HasDerivAt (fun τ => Φ (-τ) v) (-V (Φ (-t) v)) t := fun v t => by
      have := (hder v (-t)).scomp t (hasDerivAt_neg t)
      rw [neg_one_smul] at this
      exact this
    have := dist_le_of_trajectories_ODE (v := fun _ x => -V x) (K := K) (a := 0) (b := t)
      (δ := dist v w) (f := fun t => Φ (-t) v) (g := fun t => Φ (-t) w)
      (fun _ => hK.neg) ((hcd v).comp continuous_neg).continuousOn
      (fun t _ => (hr v t).hasDerivWithinAt)
      ((hcd w).comp continuous_neg).continuousOn (fun t _ => (hr w t).hasDerivWithinAt)
      (by simp [hz]) t ⟨ht, le_rfl⟩
    simpa using this
  have hall : ∀ v w t, dist (Φ t v) (Φ t w) ≤ dist v w * Real.exp (K * |t|) := by
    intro v w t
    rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h]; exact hpos v w t h
    · rw [abs_of_nonpos h]; simpa using hneg v w (-t) (by linarith)
  refine ⟨Φ, ⟨?_, hz, hadd⟩, hder⟩
  rw [continuous_iff_continuousAt]
  rintro ⟨t, v⟩
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have h1 : Tendsto (fun p : ℝ × E => dist p.2 v * Real.exp (K * |p.1|) + dist (Φ p.1 v) (Φ t v))
      (𝓝 (t, v)) (𝓝 0) := by
    have : Continuous fun p : ℝ × E =>
        dist p.2 v * Real.exp (K * |p.1|) + dist (Φ p.1 v) (Φ t v) :=
      ((continuous_snd.dist continuous_const).mul (by fun_prop)).add
        (((hcd v).comp continuous_fst).dist continuous_const)
    simpa using this.tendsto (t, v)
  exact squeeze_zero (fun _ => dist_nonneg)
    (fun p => (dist_triangle _ (Φ p.1 v) _).trans (by gcongr; exact hall _ _ _)) h1


abbrev E := ℝ × ℝ × ℝ
noncomputable def cl (a b x : ℝ) : ℝ := max a (min b x)
lemma cl_lip (a b : ℝ) : LipschitzWith 1 (cl a b) := (LipschitzWith.id.const_min b).const_max a
lemma cl_mem {a b : ℝ} (h : a ≤ b) (x : ℝ) : cl a b x ∈ Icc a b := ⟨le_max_left _ _, max_le h (min_le_left _ _)⟩
lemma cl_eq {a b x : ℝ} (h : x ∈ Icc a b) : cl a b x = x := by
  unfold cl; rw [min_eq_right h.2, max_eq_right h.1]

noncomputable def P (p : E) : E := (fx p.2.2 p.1 p.2.1, fy p.1 p.2.1, 0)
noncomputable def cut (p : E) : E := (cl 0 10 p.1, cl 0 3 p.2.1, cl 1 12 p.2.2)
noncomputable def V (p : E) : E := P (cut p)
def Bx : Set E := Icc 0 10 ×ˢ Icc 0 3 ×ˢ Icc 1 12

lemma cut_mem (p : E) : cut p ∈ Bx :=
  ⟨cl_mem (by norm_num) _, cl_mem (by norm_num) _, cl_mem (by norm_num) _⟩
lemma V_eq {p : E} (h : p ∈ Bx) : V p = P p := by
  unfold V cut; rw [cl_eq h.1, cl_eq h.2.1, cl_eq h.2.2]

structure Sys (Φ : ℝ → E → E) : Prop where
  F : Flw Φ
  d : ∀ v t, HasDerivAt (fun τ => Φ τ v) (V (Φ t v)) t
  eqb : ∀ p, V p = 0 → ∀ t, Φ t p = p

lemma exists_flow : ∃ Φ : ℝ → E → E, Sys Φ := by
  have hP : ContDiff ℝ 1 P := by unfold P fx fy; fun_prop
  have hB : IsCompact Bx := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨K, hK⟩ := (hP.locallyLipschitz.locallyLipschitzOn (s := Bx)).exists_lipschitzOnWith_of_compact hB
  obtain ⟨C, hC⟩ := hB.exists_bound_of_continuousOn hP.continuous.continuousOn
  have hc : LipschitzWith 1 cut := by
    have h1 : LipschitzWith 1 (fun p : E => cl 0 10 p.1) := by
      have := (cl_lip 0 10).comp (LipschitzWith.prod_fst (α := ℝ) (β := ℝ × ℝ))
      rwa [mul_one] at this
    have h2 : LipschitzWith 1 (fun p : E => cl 0 3 p.2.1) := by
      have := (cl_lip 0 3).comp ((LipschitzWith.prod_fst (α := ℝ) (β := ℝ)).comp (LipschitzWith.prod_snd (α := ℝ) (β := ℝ × ℝ)))
      rwa [mul_one, mul_one] at this
    have h3 : LipschitzWith 1 (fun p : E => cl 1 12 p.2.2) := by
      have := (cl_lip 1 12).comp ((LipschitzWith.prod_snd (α := ℝ) (β := ℝ)).comp (LipschitzWith.prod_snd (α := ℝ) (β := ℝ × ℝ)))
      rwa [mul_one, mul_one] at this
    have := h1.prodMk (h2.prodMk h3)
    rwa [max_self, max_self] at this
  have hL : LipschitzWith K V := by
    refine LipschitzWith.of_dist_le_mul fun v w => ?_
    refine (hK.dist_le_mul _ (cut_mem v) _ (cut_mem w)).trans ?_
    gcongr
    simpa using hc.dist_le_mul v w
  obtain ⟨Φ, h1, h2⟩ := flow_exists hL (C := C.toNNReal)
    fun v => (hC _ (cut_mem v)).trans (Real.le_coe_toNNReal C)
  refine ⟨Φ, h1, h2, fun p hp t => ?_⟩
  have := ODE_solution_unique_univ (v := fun _ => V) (s := fun _ => univ) (K := K) (t₀ := 0)
      (f := fun t => Φ t p) (g := fun _ => p)
      (fun _ => hL.lipschitzOnWith) (fun t => ⟨h2 p t, mem_univ _⟩)
      (fun t => ⟨by simpa [hp] using hasDerivAt_const t p, mem_univ _⟩) (h1.zero p)
  exact congrFun this t
end Hom

namespace Hom
open Set Filter Topology Metric

variable {Φ : ℝ → E → E}

lemma Sys.ct (S : Sys Φ) (v : E) : Continuous fun t => Φ t v :=
  S.F.cont.comp (Continuous.prodMk continuous_id continuous_const)
lemma Sys.cs (S : Sys Φ) (t : ℝ) : Continuous fun v => Φ t v :=
  S.F.cont.comp (Continuous.prodMk continuous_const continuous_id)
lemma Sys.dx (S : Sys Φ) (v : E) (t : ℝ) : HasDerivAt (fun τ => (Φ τ v).1) (V (Φ t v)).1 t :=
  by simpa using (S.d v t).hasFDerivAt.fst.hasDerivAt
lemma Sys.dy (S : Sys Φ) (v : E) (t : ℝ) : HasDerivAt (fun τ => (Φ τ v).2.1) (V (Φ t v)).2.1 t :=
  by simpa using (S.d v t).hasFDerivAt.snd.fst.hasDerivAt
lemma Sys.e (S : Sys Φ) (v : E) (t : ℝ) : (Φ t v).2.2 = v.2.2 := by
  have h : ∀ t, HasDerivAt (fun τ => (Φ τ v).2.2) 0 t := fun t =>
    by simpa [V, P] using (S.d v t).hasFDerivAt.snd.snd.hasDerivAt
  have := is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) t 0
  simpa [S.F.zero] using this

lemma P1 (p : E) : (P p).1 = fx p.2.2 p.1 p.2.1 := rfl
lemma P2 (p : E) : (P p).2.1 = fy p.1 p.2.1 := rfl

/-- convergence: in a compact region, if `y` converges then the path converges to an equilibrium -/
lemma Sys.conv (S : Sys Φ) {v : E} {l : Filter ℝ} (hl : ∀ s, Tendsto (fun t => s + t) l l)
    {K : Set E} (hK : IsCompact K) (hB : K ⊆ Bx) (hy : ∀ p ∈ K, 0 < p.2.1) (hin : ∀ᶠ t in l, Φ t v ∈ K)
    {c : ℝ} (hc : Tendsto (fun t => (Φ t v).2.1) l (𝓝 c)) (hne : l.NeBot) :
    Tendsto (fun t => Φ t v) l (𝓝 (c + 1, c, v.2.2)) ∧ (c = 1/2 ∨ c = 2) := by
  have key : ∀ g : Ultrafilter ℝ, ↑g ≤ l →
      Tendsto (fun t => Φ t v) g (𝓝 (c + 1, c, v.2.2)) ∧ (c = 1/2 ∨ c = 2) := by
    intro g hg
    obtain ⟨p, hp, hgp⟩ := hK.ultrafilter_le_nhds (g.map fun t => Φ t v) (by
      rw [le_principal_iff]; exact hg hin)
    have hgp : Tendsto (fun t => Φ t v) g (𝓝 p) := hgp
    have a1 : ∀ s, Tendsto (fun t => Φ (s + t) v) g (𝓝 (Φ s p)) := fun s => by
      simp only [S.F.add]
      exact ((S.cs s).tendsto p).comp hgp
    have a2 : ∀ s, Φ s p ∈ K := fun s =>
      hK.isClosed.mem_of_tendsto (a1 s) (hg ((hl s).eventually hin))
    have a3 : ∀ s, (Φ s p).2.1 = c := fun s =>
      tendsto_nhds_unique (((continuous_fst.comp continuous_snd).tendsto _).comp (a1 s)) ((hc.comp (hl s)).mono_left hg)
    have a4 : ∀ s, (Φ s p).1 = c + 1 := fun s => by
      have h1 := S.dy p s
      rw [V_eq (hB (a2 s)), P2, funext a3] at h1
      have h2 := h1.unique (hasDerivAt_const s c)
      unfold fy at h2
      have h3 := hy _ (a2 s)
      rcases mul_eq_zero.1 h2 with h | h
      · linarith
      · linarith [a3 s]
    have a5 := S.dx p 0
    rw [V_eq (hB (a2 0)), P1, funext a4] at a5
    have a6 := a5.unique (hasDerivAt_const 0 (c + 1))
    have a7 := (hB (a2 0)).2.2.1
    rw [a4, a3] at a6
    unfold fx at a6
    have hpe : p = (c + 1, c, v.2.2) := by
      have b1 := a3 0
      have b2 := a4 0
      rw [S.F.zero] at b1 b2
      have b3 : p.2.2 = v.2.2 := tendsto_nhds_unique
        (((continuous_snd.comp continuous_snd).tendsto _).comp hgp)
        (tendsto_const_nhds.congr fun t => (S.e v t).symm)
      exact Prod.ext b2 (Prod.ext b1 b3)
    refine ⟨hpe ▸ hgp, ?_⟩
    have a8 : (c - 1/2) * (c - 2) = 0 := by
      rcases mul_eq_zero.1 a6 with h | h
      · rcases mul_eq_zero.1 h with h | h
        · linarith
        · nlinarith
      · nlinarith
    rcases mul_eq_zero.1 a8 with h | h
    · left; linarith
    · right; linarith
  refine ⟨tendsto_iff_ultrafilter _ _ _ |>.2 fun g hg => (key g hg).1, ?_⟩
  exact (key (Ultrafilter.of l) (Ultrafilter.of_le l)).2
end Hom

namespace Hom
open Set Filter Topology Metric
variable {Φ : ℝ → E → E}

lemma V_F {e : ℝ} (he : e ∈ Icc (1:ℝ) 12) : V (3/2, 1/2, e) = 0 := by
  rw [V_eq ⟨by norm_num, by norm_num, he⟩]; unfold P fx fy; norm_num
lemma V_S {e : ℝ} (he : e ∈ Icc (1:ℝ) 12) : V (3, 2, e) = 0 := by
  rw [V_eq ⟨by norm_num, by norm_num, he⟩]; unfold P fx fy; norm_num

lemma rot {e x y r : ℝ} (e1 : 1 ≤ e) (e2 : e ≤ 12) (hx : |x - 3/2| ≤ 1/100) (hy : |y - 1/2| ≤ 1/100) :
    1/100 * (1 + r^2) ≤ y + (y + e * (2*x/3 - y) / 3) * r + e * (2*x/3 - y) * r^2 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  obtain ⟨h3, h4⟩ := abs_le.1 hy
  obtain ⟨m, hm⟩ : ∃ m, m = e * (2*x/3 - y) := ⟨_, rfl⟩
  have m1 : 48/100 * e ≤ m := by rw [hm]; nlinarith
  have m2 : m ≤ 52/100 * e := by rw [hm]; nlinarith
  rw [← hm]
  have hq : (y + m/3)^2 ≤ 4 * (y - 1/100) * (m - 1/100) := by
    nlinarith [mul_nonneg (sub_nonneg.2 e1) (sub_nonneg.2 e2)]
  have hp : 0 < m - 1/100 := by linarith
  have : 0 ≤ 4 * (m - 1/100) * ((y - 1/100) + (y + m/3) * r + (m - 1/100) * r^2) := by
    nlinarith [sq_nonneg (2 * (m - 1/100) * r + (y + m/3))]
  have := nonneg_of_mul_nonneg_right this (by linarith)
  linarith

/-- a path cannot stay for a long time near the inner equilibrium on one side of `x = y + 1` -/
lemma Sys.near (S : Sys Φ) {v : E} (he : v.2.2 ∈ Icc (1:ℝ) 12) (hv : ¬ (v.1 = 3/2 ∧ v.2.1 = 1/2)) {a : ℝ}
    (hU : ∀ t ∈ Icc a (a + 1000), |(Φ t v).1 - 3/2| ≤ 1/100 ∧ |(Φ t v).2.1 - 1/2| ≤ 1/100)
    (hL : (∀ t ∈ Icc a (a + 1000), (Φ t v).1 - (Φ t v).2.1 - 1 ≤ 0) ∨
      (∀ t ∈ Icc a (a + 1000), 0 ≤ (Φ t v).1 - (Φ t v).2.1 - 1)) : False := by
  have hB : ∀ t ∈ Icc a (a + 1000), Φ t v ∈ Bx := fun t ht => by
    obtain ⟨h1, h2⟩ := hU t ht
    rw [abs_le] at h1 h2
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by rw [S.e]; exact he⟩
  have dx : ∀ t ∈ Icc a (a + 1000), HasDerivAt (fun t => (Φ t v).1) (fx v.2.2 (Φ t v).1 (Φ t v).2.1) t := fun t ht => by
    have := S.dx v t; rwa [V_eq (hB t ht), P1, S.e] at this
  have dy : ∀ t ∈ Icc a (a + 1000), HasDerivAt (fun t => (Φ t v).2.1) (fy (Φ t v).1 (Φ t v).2.1) t := fun t ht => by
    have := S.dy v t; rwa [V_eq (hB t ht), P2] at this
  have dL := fun t ht => ((dx t ht).sub (dy t ht)).sub_const 1
  have hne : ∀ t ∈ Ioo a (a + 1000), (Φ t v).1 - (Φ t v).2.1 - 1 ≠ 0 := by
    intro t ht h0
    have hn : Icc a (a + 1000) ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have h1 : fx v.2.2 (Φ t v).1 (Φ t v).2.1 - fy (Φ t v).1 (Φ t v).2.1 = 0 := by
      rcases hL with h | h
      · exact IsLocalMax.hasDerivAt_eq_zero (Filter.mem_of_superset hn fun s hs => by
          have := h s hs; simp only [mem_ofPred_eq, Pi.sub_apply]; linarith) (dL t ⟨ht.1.le, ht.2.le⟩)
      · exact IsLocalMin.hasDerivAt_eq_zero (Filter.mem_of_superset hn fun s hs => by
          have := h s hs; simp only [mem_ofPred_eq, Pi.sub_apply]; linarith) (dL t ⟨ht.1.le, ht.2.le⟩)
    obtain ⟨h2, h3⟩ := hU t ⟨ht.1.le, ht.2.le⟩
    rw [abs_le] at h2 h3
    have h4 : fy (Φ t v).1 (Φ t v).2.1 = 0 := by unfold fy; rw [h0, mul_zero]
    rw [h4, sub_zero] at h1
    unfold fx at h1
    have h5 : (Φ t v).2.1 - (Φ t v).1 / 3 = 0 := by
      rcases mul_eq_zero.1 h1 with h | h
      · rcases mul_eq_zero.1 h with h | h
        · linarith [he.1]
        · exact h
      · linarith
    have h6 : Φ t v = (3/2, 1/2, v.2.2) :=
      Prod.ext (by simp only; linarith) (Prod.ext (by simp only; linarith) (S.e v t))
    have h7 : v = (3/2, 1/2, v.2.2) := by
      have := S.eqb _ (V_F he) (-t)
      rw [← h6, ← S.F.add, neg_add_cancel, S.F.zero] at this
      exact this.trans h6
    exact hv ⟨by rw [h7], by rw [h7]⟩
  let r : ℝ → ℝ := fun t => ((Φ t v).2.1 - (Φ t v).1 / 3) / ((Φ t v).1 - (Φ t v).2.1 - 1)
  have dr : ∀ t ∈ Ioo a (a + 1000), ∃ d, 1/100 ≤ d ∧ HasDerivAt (fun t => Real.arctan (r t)) d t := by
    intro t ht
    have ht' : t ∈ Icc a (a + 1000) := ⟨ht.1.le, ht.2.le⟩
    have h1 := (((dy t ht').sub ((dx t ht').div_const 3)).div (dL t ht') (hne t ht)).arctan
    refine ⟨_, ?_, h1⟩
    have h2 := rot (r := r t) he.1 he.2 (hU t ht').1 (hU t ht').2
    have h3 := hne t ht
    simp only [Pi.sub_apply, Pi.div_apply]
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    refine h2.trans (le_of_eq ?_)
    simp only [r, fx, fy]
    field_simp
    ring
  choose! d hd1 hd2 using dr
  have hm := (convex_Icc (a + 250) (a + 750)).mul_sub_le_image_sub_of_le_deriv (C := 1/100)
    (f := fun t => Real.arctan (r t))
    (fun t ht => (hd2 t ⟨by linarith [ht.1], by linarith [ht.2]⟩).continuousAt.continuousWithinAt)
    (fun t ht => by
      rw [interior_Icc] at ht
      exact (hd2 t ⟨by linarith [ht.1], by linarith [ht.2]⟩).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      rw [interior_Icc] at ht
      have : t ∈ Ioo a (a + 1000) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [(hd2 t this).deriv]; exact hd1 t this)
    (a + 250) ⟨le_rfl, by linarith⟩ (a + 750) ⟨by linarith, le_rfl⟩ (by linarith)
  have := Real.arctan_lt_pi_div_two (r (a + 750))
  have := Real.neg_pi_div_two_lt_arctan (r (a + 250))
  have := Real.pi_lt_four
  linarith
end Hom

namespace Hom
open Set Filter Topology Metric
variable {Φ : ℝ → E → E}

lemma Sys.not_eq (S : Sys Φ) {v p : E} (hp : V p = 0) (hv : v ≠ p) (t : ℝ) : Φ t v ≠ p := by
  intro h
  have := S.eqb p hp (-t)
  rw [← h, ← S.F.add, neg_add_cancel, S.F.zero] at this
  exact hv (this.trans h)

lemma Sys.notF (S : Sys Φ) {v : E} (he : v.2.2 ∈ Icc (1:ℝ) 12) (hv : ¬ (v.1 = 3/2 ∧ v.2.1 = 1/2)) (t : ℝ) :
    ¬ ((Φ t v).1 = 3/2 ∧ (Φ t v).2.1 = 1/2) := fun h =>
  S.not_eq (V_F he) (fun h' => hv ⟨by rw [h'], by rw [h']⟩) t (Prod.ext h.1 (Prod.ext h.2 (S.e v t)))

lemma Sys.notS (S : Sys Φ) {v : E} (he : v.2.2 ∈ Icc (1:ℝ) 12) (hv : ¬ (v.1 = 3 ∧ v.2.1 = 2)) (t : ℝ) :
    ¬ ((Φ t v).1 = 3 ∧ (Φ t v).2.1 = 2) := fun h =>
  S.not_eq (V_S he) (fun h' => hv ⟨by rw [h'], by rw [h']⟩) t (Prod.ext h.1 (Prod.ext h.2 (S.e v t)))

lemma mono_lim {f : ℝ → ℝ} (hf : MonotoneOn f (Ici 0)) {B : ℝ} (hB : ∀ t, 0 ≤ t → f t ≤ B) :
    ∃ c, Tendsto f atTop (𝓝 c) ∧ f 0 ≤ c ∧ c ≤ B := by
  have hm : Monotone fun t => f (max t 0) := fun s t h =>
    hf (mem_Ici.2 (le_max_right _ _)) (mem_Ici.2 (le_max_right _ _)) (max_le_max_right 0 h)
  have h1 := tendsto_atTop_ciSup hm ⟨B, by rintro _ ⟨t, rfl⟩; exact hB _ (le_max_right _ _)⟩
  have h2 : Tendsto f atTop (𝓝 (⨆ t, f (max t 0))) := h1.congr' (by
    filter_upwards [eventually_ge_atTop 0] with t ht; rw [max_eq_left ht])
  exact ⟨_, h2, ge_of_tendsto h2 ((eventually_ge_atTop 0).mono fun t ht => hf (mem_Ici.2 le_rfl) ht ht),
    le_of_tendsto h2 ((eventually_ge_atTop 0).mono hB)⟩

/-- long intervals -/
def Lng (l : Filter ℝ) : Prop := ∀ s ∈ l, ∃ a, Icc a (a + 1000) ⊆ s
lemma lng_top : Lng atTop := fun s hs => by
  obtain ⟨a, ha⟩ := mem_atTop_sets.1 hs
  exact ⟨a, fun t ht => ha t ht.1⟩
lemma lng_bot : Lng atBot := fun s hs => by
  obtain ⟨a, ha⟩ := mem_atBot_sets.1 hs
  exact ⟨a - 1000, fun t ht => ha t (by linarith [ht.2])⟩

lemma Sys.noF (S : Sys Φ) {v : E} (he : v.2.2 ∈ Icc (1:ℝ) 12) (hv : ¬ (v.1 = 3/2 ∧ v.2.1 = 1/2))
    {l : Filter ℝ} (hl : Lng l) (ht : Tendsto (fun t => Φ t v) l (𝓝 (3/2, 1/2, v.2.2)))
    (hL : (∀ᶠ t in l, (Φ t v).1 - (Φ t v).2.1 - 1 ≤ 0) ∨ (∀ᶠ t in l, 0 ≤ (Φ t v).1 - (Φ t v).2.1 - 1)) : False := by
  have h1 : ∀ᶠ t in l, |(Φ t v).1 - 3/2| ≤ 1/100 := by
    have := ((continuous_fst.tendsto _).comp ht).eventually (Metric.closedBall_mem_nhds _ (show (0:ℝ) < 1/100 by norm_num))
    exact this
  have h2 : ∀ᶠ t in l, |(Φ t v).2.1 - 1/2| ≤ 1/100 := by
    have := (((continuous_fst.comp continuous_snd).tendsto _).comp ht).eventually
      (Metric.closedBall_mem_nhds _ (show (0:ℝ) < 1/100 by norm_num))
    exact this
  rcases hL with h | h
  · obtain ⟨a, ha⟩ := hl _ (h1.and (h2.and h))
    exact S.near he hv (fun t ht => ⟨(ha ht).1, (ha ht).2.1⟩) (Or.inl fun t ht => (ha ht).2.2)
  · obtain ⟨a, ha⟩ := hl _ (h1.and (h2.and h))
    exact S.near he hv (fun t ht => ⟨(ha ht).1, (ha ht).2.1⟩) (Or.inr fun t ht => (ha ht).2.2)

/-- the six lines that bound phase A for all `e` -/
def lA (x y : ℝ) : Fin 6 → ℝ := ![149*x + -205*y + -37, 1000*x + -1100*y + -389, 500*x + -400*y + -241,
  20*x + 0*y + -13, 80*x + 220*y + -63, 16*x + 484*y + -17]
def KA : Set E := {p | p.1 - p.2.1 - 1 ≤ 0 ∧ p.2.2 ∈ Icc (1:ℝ) 12 ∧ ∀ k, 0 ≤ lA p.1 p.2.1 k}
def KB (h : ℝ) : Set E := {p | 0 ≤ p.1 - p.2.1 - 1 ∧ p.2.1 ≤ h ∧ 1/1000 ≤ p.2.1 ∧ p.1 ≤ 10 ∧ p.2.2 ∈ Icc (1:ℝ) 12}

lemma lA_all {x y : ℝ} (h : ∀ k, 0 ≤ lA x y k) : 0 ≤ 149*x + -205*y + -37 ∧ 0 ≤ 1000*x + -1100*y + -389 ∧
    0 ≤ 500*x + -400*y + -241 ∧ 0 ≤ 20*x + 0*y + -13 ∧ 0 ≤ 80*x + 220*y + -63 ∧ 0 ≤ 16*x + 484*y + -17 :=
  ⟨h 0, h 1, h 2, h 3, h 4, h 5⟩

lemma KA_bd {p : E} (h : p ∈ KA) : p ∈ Bx ∧ 1/500 ≤ p.2.1 ∧ p.2.1 ≤ 2 := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := lA_all h3
  have b1 : 1/500 ≤ p.2.1 := by linarith
  have b2 : p.2.1 ≤ 2 := by linarith
  exact ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, h2⟩, b1, b2⟩

lemma KB_bd {p : E} {h : ℝ} (h2 : h ≤ 2) (hp : p ∈ KB h) : p ∈ Bx := by
  obtain ⟨a, b, c, d, e⟩ := hp
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, e⟩

lemma cBx : IsCompact Bx := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
lemma clA (k : Fin 6) : Continuous fun p : E => lA p.1 p.2.1 k := by
  fin_cases k <;> simp only [lA] <;> simp <;> fun_prop
lemma KA_cl : IsClosed KA := by
  have h1 : IsClosed {p : E | p.1 - p.2.1 - 1 ≤ 0} := isClosed_le (by fun_prop) (by fun_prop)
  have h2 : IsClosed {p : E | p.2.2 ∈ Icc (1:ℝ) 12} := isClosed_Icc.preimage (by fun_prop)
  have h3 : IsClosed {p : E | ∀ k, 0 ≤ lA p.1 p.2.1 k} := by
    simp only [ofPred_forall]; exact isClosed_iInter fun k => isClosed_le continuous_const (clA k)
  exact h1.inter (h2.inter h3)
lemma KA_cpt : IsCompact KA := cBx.of_isClosed_subset KA_cl fun _ h => (KA_bd h).1
lemma KB_cl (h : ℝ) : IsClosed (KB h) := by
  have h1 : IsClosed {p : E | 0 ≤ p.1 - p.2.1 - 1} := isClosed_le (by fun_prop) (by fun_prop)
  have h2 : IsClosed {p : E | p.2.1 ≤ h} := isClosed_le (by fun_prop) (by fun_prop)
  have h3 : IsClosed {p : E | 1/1000 ≤ p.2.1} := isClosed_le (by fun_prop) (by fun_prop)
  have h4 : IsClosed {p : E | p.1 ≤ 10} := isClosed_le (by fun_prop) (by fun_prop)
  have h5 : IsClosed {p : E | p.2.2 ∈ Icc (1:ℝ) 12} := isClosed_Icc.preimage (by fun_prop)
  exact h1.inter (h2.inter (h3.inter (h4.inter h5)))
lemma KB_cpt {h : ℝ} (h2 : h ≤ 2) : IsCompact (KB h) := cBx.of_isClosed_subset (KB_cl h) fun _ => KB_bd h2

lemma Sys.dx' (S : Sys Φ) {v : E} {t : ℝ} (h : Φ t v ∈ Bx) :
    HasDerivAt (fun t => (Φ t v).1) (fx v.2.2 (Φ t v).1 (Φ t v).2.1) t := by
  have := S.dx v t; rwa [V_eq h, P1, S.e] at this
lemma Sys.dy' (S : Sys Φ) {v : E} {t : ℝ} (h : Φ t v ∈ Bx) :
    HasDerivAt (fun t => (Φ t v).2.1) (fy (Φ t v).1 (Φ t v).2.1) t := by
  have := S.dy v t; rwa [V_eq h, P2] at this

/-- `y` falls in phase A -/
lemma Sys.anti (S : Sys Φ) {v : E} {I : Set ℝ} (hI : Convex ℝ I) (h : ∀ t ∈ I, Φ t v ∈ KA) :
    AntitoneOn (fun t => (Φ t v).2.1) I := by
  refine antitoneOn_of_deriv_nonpos hI (fun t ht => (S.dy' (KA_bd (h t ht)).1).continuousAt.continuousWithinAt)
    (fun t ht => (S.dy' (KA_bd (h t (interior_subset ht))).1).differentiableAt.differentiableWithinAt) fun t ht => ?_
  have h1 := h t (interior_subset ht)
  rw [(S.dy' (KA_bd h1).1).deriv]
  exact mul_nonpos_of_nonneg_of_nonpos (by linarith [(KA_bd h1).2.1]) h1.1

lemma Sys.mono (S : Sys Φ) {v : E} {I : Set ℝ} (hI : Convex ℝ I) {b : ℝ} (hb : b ≤ 2) (h : ∀ t ∈ I, Φ t v ∈ KB b) :
    MonotoneOn (fun t => (Φ t v).2.1) I := by
  refine monotoneOn_of_deriv_nonneg hI (fun t ht => (S.dy' (KB_bd hb (h t ht))).continuousAt.continuousWithinAt)
    (fun t ht => (S.dy' (KB_bd hb (h t (interior_subset ht)))).differentiableAt.differentiableWithinAt) fun t ht => ?_
  have h1 := h t (interior_subset ht)
  rw [(S.dy' (KB_bd hb h1)).deriv]
  exact mul_nonneg (by linarith [h1.2.2.1]) h1.1

lemma shift_top (s : ℝ) : Tendsto (fun t => s + t) atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_id
lemma shift_bot (s : ℝ) : Tendsto (fun t => s + t) atBot atBot := tendsto_atBot_add_const_left _ _ tendsto_id
end Hom

namespace Hom
open Set Filter Topology Metric
variable {Φ : ℝ → E → E}

/-- on the line `x = y + 1` the sign of the drift of `x` -/
lemma fx_pos {e x y : ℝ} (he : 1 ≤ e) (hL : x - y - 1 = 0) (h0 : 0 ≤ y) (hy : y < 1/2) : 0 < fx e x y := by
  unfold fx
  have : 0 < (y - x / 3) * (y - 2 * x / 3) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
  rw [mul_assoc]; positivity
lemma fx_neg {e x y : ℝ} (he : 1 ≤ e) (hL : x - y - 1 = 0) (h0 : 1/2 < y) (hy : y < 2) : fx e x y < 0 := by
  unfold fx
  have : (y - x / 3) * (y - 2 * x / 3) < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
  rw [mul_assoc]; exact mul_neg_of_pos_of_neg (by linarith) this
lemma fy_zero {x y : ℝ} (hL : x - y - 1 = 0) : fy x y = 0 := by unfold fy; rw [hL, mul_zero]

lemma Sys.dL (S : Sys Φ) {v : E} {t : ℝ} (h : Φ t v ∈ Bx) :
    HasDerivAt (fun t => (Φ t v).1 - (Φ t v).2.1 - 1) (fx v.2.2 (Φ t v).1 (Φ t v).2.1 - fy (Φ t v).1 (Φ t v).2.1) t :=
  ((S.dx' h).sub (S.dy' h)).sub_const 1

lemma ev_rt {f : ℝ → ℝ} (hf : Continuous f) {T c : ℝ} (h : f T < c) : ∀ᶠ t in 𝓝[>] T, f t < c :=
  (hf.continuousAt.eventually (gt_mem_nhds h)).filter_mono nhdsWithin_le_nhds
lemma ev_gt {f : ℝ → ℝ} (hf : Continuous f) {T c : ℝ} (h : c < f T) : ∀ᶠ t in 𝓝[>] T, c < f t :=
  (hf.continuousAt.eventually (lt_mem_nhds h)).filter_mono nhdsWithin_le_nhds
lemma Sys.cx (S : Sys Φ) (v : E) : Continuous fun t => (Φ t v).1 := continuous_fst.comp (S.ct v)
lemma Sys.cy (S : Sys Φ) (v : E) : Continuous fun t => (Φ t v).2.1 :=
  continuous_fst.comp (continuous_snd.comp (S.ct v))

lemma edgeA {e x y : ℝ} (e1 : 1 ≤ e) (e2 : e ≤ 12) (hL : x - y - 1 ≤ 0) (hy : y < 2) (h : ∀ k, 0 ≤ lA x y k) :
    (lA x y 0 = 0 → 0 < 149 * fx e x y + -205 * fy x y) ∧ (lA x y 1 = 0 → 0 < 1000 * fx e x y + -1100 * fy x y) ∧
    (lA x y 2 = 0 → 0 < 500 * fx e x y + -400 * fy x y) ∧ (lA x y 3 = 0 → 0 < 20 * fx e x y + 0 * fy x y) ∧
    (lA x y 4 = 0 → 0 < 80 * fx e x y + 220 * fy x y) ∧ (lA x y 5 = 0 → 0 < 16 * fx e x y + 484 * fy x y) := by
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := lA_all h
  exact ⟨fun h => eA0 e1 e2 a1 hL hy h, fun h => eA1 e1 e2 a0 a2 hL hy.le h, fun h => eA2 e1 e2 a1 a3 hL hy.le h,
    fun h => eA3 e1 e2 a2 a4 hL hy.le h, fun h => eA4 e1 e2 a3 a5 hL hy.le h, fun h => eA5 e1 e2 a4 hL hy.le h⟩

/-- a point of phase A which is on the line `x = y + 1` below the inner equilibrium, and what follows it -/
lemma Sys.after (S : Sys Φ) {v : E} (he : v.2.2 ∈ Icc (1:ℝ) 12) {T : ℝ} (hB : Φ T v ∈ Bx)
    (hL : (Φ T v).1 - (Φ T v).2.1 - 1 = 0) (hy : (Φ T v).2.1 < 1/2) :
    ∀ᶠ t in 𝓝[>] T, 0 < (Φ t v).1 - (Φ t v).2.1 - 1 :=
  right_pos (S.dL hB) hL.ge fun _ => by
    rw [fy_zero hL, sub_zero]; exact fx_pos he.1 hL hB.2.1.1 hy

lemma Sys.phaseA (S : Sys Φ) {v : E} (he : v.2.2 ∈ Icc (1:ℝ) 12) (h0 : v ∈ KA) (hy1 : 1/2 < v.2.1) (hy2 : v.2.1 < 2) :
    ∃ T, 0 ≤ T ∧ (∀ t ∈ Icc 0 T, Φ t v ∈ KA) ∧ (Φ T v).1 - (Φ T v).2.1 - 1 = 0 ∧ (Φ T v).2.1 < 1/2 := by
  have nF := S.notF he (fun h => by linarith [h.2])
  have nS := S.notS he (fun h => by linarith [h.2])
  have hnot : ¬ ∀ t, 0 ≤ t → Φ t v ∈ KA := by
    intro hall
    have hm := S.anti (convex_Ici 0) (fun t ht => hall t ht)
    obtain ⟨c, hc, hc1, hc2⟩ := mono_lim (f := fun t => -(Φ t v).2.1) hm.neg (B := 0) fun t ht => by
      linarith [(KA_bd (hall t ht)).2.1]
    have hc' : Tendsto (fun t => (Φ t v).2.1) atTop (𝓝 (-c)) := by simpa using hc.neg
    obtain ⟨h1, h2⟩ := S.conv shift_top KA_cpt (fun p hp => (KA_bd hp).1) (fun p hp => by linarith [(KA_bd hp).2.1])
      ((eventually_ge_atTop 0).mono hall) hc' inferInstance
    simp only [S.F.zero] at hc1
    rcases h2 with h2 | h2
    · rw [h2] at h1
      refine S.noF he (fun h => by linarith [h.2]) lng_top (by convert h1 using 3; norm_num)
        (Or.inl ((eventually_ge_atTop 0).mono fun t ht => (hall t ht).1))
    · linarith
  obtain ⟨T, hT, hK, hex⟩ := first_exit (S.ct v) KA_cl (by rw [S.F.zero]; exact h0) hnot
  have hKT := hK T ⟨hT, le_rfl⟩
  have hB := (KA_bd hKT).1
  have hyT : (Φ T v).2.1 < 2 := lt_of_le_of_ne (KA_bd hKT).2.2 fun h => by
    obtain ⟨a0, -⟩ := lA_all hKT.2.2
    exact nS T ⟨by linarith [hKT.1], h⟩
  have hlines : ∀ᶠ t in 𝓝[>] T, ∀ k, 0 ≤ lA (Φ t v).1 (Φ t v).2.1 k := by
    have hd := S.dx' hB
    have hd' := S.dy' hB
    obtain ⟨b0, b1, b2, b3, b4, b5⟩ := edgeA he.1 he.2 hKT.1 hyT hKT.2.2
    have key : ∀ a b c : ℝ, 0 ≤ a * (Φ T v).1 + b * (Φ T v).2.1 + c → (a * (Φ T v).1 + b * (Φ T v).2.1 + c = 0 →
        0 < a * fx v.2.2 (Φ T v).1 (Φ T v).2.1 + b * fy (Φ T v).1 (Φ T v).2.1) →
        ∀ᶠ t in 𝓝[>] T, 0 ≤ a * (Φ t v).1 + b * (Φ t v).2.1 + c := fun a b c h1 h2 =>
      (right_pos (((hd.const_mul a).add (hd'.const_mul b)).add_const c) h1 h2).mono fun _ => le_of_lt
    obtain ⟨a0, a1, a2, a3, a4, a5⟩ := lA_all hKT.2.2
    filter_upwards [key _ _ _ a0 b0, key _ _ _ a1 b1, key _ _ _ a2 b2, key _ _ _ a3 b3, key _ _ _ a4 b4, key _ _ _ a5 b5]
      with t h0 h1 h2 h3 h4 h5 k
    fin_cases k
    exacts [h0, h1, h2, h3, h4, h5]
  have hLn : ¬ ∀ᶠ t in 𝓝[>] T, (Φ t v).1 - (Φ t v).2.1 - 1 ≤ 0 := fun h => hex (by
    filter_upwards [h, hlines] with t h1 h2
    exact ⟨h1, by rw [S.e]; exact he, h2⟩)
  have hL0 : (Φ T v).1 - (Φ T v).2.1 - 1 = 0 := by
    by_contra h
    exact hLn ((ev_rt (((S.cx v).sub (S.cy v)).sub continuous_const) (lt_of_le_of_ne hKT.1 h)).mono fun _ => le_of_lt)
  refine ⟨T, hT, hK, hL0, ?_⟩
  by_contra hge
  push Not at hge
  have hgt : 1/2 < (Φ T v).2.1 := lt_of_le_of_ne hge fun h => nF T ⟨by linarith, h.symm⟩
  refine hLn ((right_pos (S.dL hB).neg (by simp only [Pi.neg_apply]; linarith) fun _ => ?_).mono fun t ht => by
    simp only [Pi.neg_apply] at ht; linarith)
  rw [fy_zero hL0, sub_zero]
  linarith [fx_neg he.1 hL0 hgt hyT]

lemma Sys.phaseB (S : Sys Φ) {v : E} (he : v.2.2 ∈ Icc (1:ℝ) 12) {h : ℝ} (h1 : 39/20 ≤ h) (h2 : h < 2)
    (hL : v.1 - v.2.1 - 1 = 0) (hy1 : 1/500 ≤ v.2.1) (hy2 : v.2.1 < 1/2) :
    ∃ T, 0 ≤ T ∧ (∀ t ∈ Icc 0 T, Φ t v ∈ KB h) ∧
      (((Φ T v).1 - (Φ T v).2.1 - 1 = 0 ∧ 1/2 < (Φ T v).2.1 ∧ (Φ T v).2.1 < h) ∨
       (0 < (Φ T v).1 - (Φ T v).2.1 - 1 ∧ ((Φ T v).2.1 = h ∨ (Φ T v).1 = 10)) ∨
       ((Φ T v).1 - (Φ T v).2.1 - 1 = 0 ∧ (Φ T v).2.1 = h)) := by
  have hvF : ¬ (v.1 = 3/2 ∧ v.2.1 = 1/2) := fun h => by linarith [h.2]
  have nF := S.notF he hvF
  have hnot : ¬ ∀ t, 0 ≤ t → Φ t v ∈ KB h := by
    intro hall
    have hm := S.mono (convex_Ici 0) h2.le (fun t ht => hall t ht)
    obtain ⟨c, hc, hc1, hc2⟩ := mono_lim hm (B := h) fun t ht => (hall t ht).2.1
    obtain ⟨h3, h4⟩ := S.conv shift_top (KB_cpt h2.le) (fun p hp => KB_bd h2.le hp) (fun p hp => by linarith [hp.2.2.1])
      ((eventually_ge_atTop 0).mono hall) hc inferInstance
    rcases h4 with h4 | h4
    · rw [h4] at h3
      refine S.noF he hvF lng_top (by convert h3 using 3; norm_num)
        (Or.inr ((eventually_ge_atTop 0).mono fun t ht => (hall t ht).1))
    · linarith
  obtain ⟨T, hT, hK, hex⟩ := first_exit (S.ct v) (KB_cl h) (by
    rw [S.F.zero]; exact ⟨hL.ge, by linarith, by linarith, by linarith, he⟩) hnot
  refine ⟨T, hT, hK, ?_⟩
  have hKT := hK T ⟨hT, le_rfl⟩
  have hB := KB_bd h2.le hKT
  have hyT : 1/500 ≤ (Φ T v).2.1 := by
    have := S.mono (convex_Icc 0 T) h2.le hK ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
    simp only [S.F.zero] at this; linarith
  by_contra hcon
  push Not at hcon
  obtain ⟨c1, c2, c3⟩ := hcon
  have e3 : ∀ᶠ t in 𝓝[>] T, 1/1000 < (Φ t v).2.1 := ev_gt (S.cy v) (by linarith)
  have fin : (∀ᶠ t in 𝓝[>] T, 0 < (Φ t v).1 - (Φ t v).2.1 - 1) → (Φ T v).2.1 < h → (Φ T v).1 < 10 → False := by
    intro a1 a2 a3
    apply hex
    filter_upwards [a1, e3, ev_rt (S.cy v) a2, ev_rt (S.cx v) a3] with t b1 b2 b3 b4
    exact ⟨b1.le, b3.le, b2.le, b4.le, by rw [S.e]; exact he⟩
  rcases hKT.1.eq_or_lt with h0 | h0
  · have h0 := h0.symm
    have hlt : (Φ T v).2.1 < h := lt_of_le_of_ne hKT.2.1 (c3 h0)
    have hle : (Φ T v).2.1 ≤ 1/2 := by
      by_contra hh; push Not at hh; linarith [c1 h0 hh]
    have hlt2 : (Φ T v).2.1 < 1/2 := lt_of_le_of_ne hle fun hh => nF T ⟨by linarith, hh⟩
    exact fin (S.after he hB h0 hlt2) hlt (by linarith)
  · obtain ⟨d1, d2⟩ := c2 h0
    exact fin (ev_gt (((S.cx v).sub (S.cy v)).sub continuous_const) h0) (lt_of_le_of_ne hKT.2.1 d1)
      (lt_of_le_of_ne hKT.2.2.2.1 d2)
end Hom

namespace Hom
open Set Filter Topology Metric
variable {Φ : ℝ → E → E}

lemma ext_rt {T : ℝ} (hT : 0 ≤ T) {Q R : ℝ → Prop} (h1 : ∀ s ∈ Icc 0 T, Q s) (h2 : ∀ᶠ s in 𝓝[>] T, Q s)
    (h3 : ∀ᶠ s in 𝓝[>] T, R s) : ∃ t, 0 ≤ t ∧ R t ∧ ∀ s ∈ Icc 0 t, Q s := by
  obtain ⟨u, hu, hu2⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 (h2.and h3)
  have hu : T < u := hu
  refine ⟨(T + u)/2, by linarith, (hu2 ⟨by linarith, by linarith⟩).2, fun s hs => ?_⟩
  rcases le_or_gt s T with h | h
  · exact h1 s ⟨hs.1, h⟩
  · exact (hu2 ⟨h, by linarith [hs.2]⟩).1

lemma ev_mem {T s : ℝ} (h0 : 0 ≤ s) (h : s < T) : ∀ᶠ t in 𝓝[>] s, t ∈ Icc 0 T := by
  filter_upwards [Ioo_mem_nhdsGT h] with t ht
  exact ⟨by linarith [ht.1], ht.2.le⟩

def pt (h e : ℝ) : E := (h + 1, h, e)
lemma pt_KA {h e : ℝ} (h1 : 39/20 ≤ h) (h2 : h < 2) (he : e ∈ Icc (1:ℝ) 12) : pt h e ∈ KA := by
  refine ⟨by simp [pt], he, fun k => ?_⟩
  fin_cases k <;> simp only [lA, pt] <;> simp <;> linarith

/-- strictness before the hit -/
lemma Sys.before (S : Sys Φ) {v : E} (he : v.2.2 ∈ Icc (1:ℝ) 12) (hF : ¬ (v.1 = 3/2 ∧ v.2.1 = 1/2)) {T : ℝ}
    (hK : ∀ t ∈ Icc 0 T, Φ t v ∈ KA) : ∀ t ∈ Ico 0 T,
    0 < max (-((Φ t v).1 - (Φ t v).2.1 - 1)) ((Φ t v).2.1 - 1/2) := by
  intro t ht
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := max_le_iff.1 hcon
  have h3 := hK t ⟨ht.1, ht.2.le⟩
  have hL : (Φ t v).1 - (Φ t v).2.1 - 1 = 0 := le_antisymm h3.1 (by linarith)
  have hy : (Φ t v).2.1 < 1/2 := lt_of_le_of_ne (by linarith) fun h => S.notF he hF t ⟨by linarith, h⟩
  obtain ⟨s, a1, a2⟩ := ((S.after he (KA_bd h3).1 hL hy).and (ev_mem ht.1 ht.2)).exists
  linarith [(hK s a2).1]

lemma Sys.caseA (S : Sys Φ) {v : E} (he : v.2.2 ∈ Icc (1:ℝ) 12) {h T : ℝ} (h2 : h < 2) (hT : 0 ≤ T)
    (hK : ∀ t ∈ Icc 0 T, Φ t v ∈ KB h) (hL : (Φ T v).1 - (Φ T v).2.1 - 1 = 0)
    (y1 : 1/2 < (Φ T v).2.1) (y2 : (Φ T v).2.1 < h) :
    ∃ t, 0 ≤ t ∧ ((Φ t v).1 - (Φ t v).2.1 - 1 < 0 ∧ 1/2 < (Φ t v).2.1) ∧
      ∀ s ∈ Icc 0 t, (Φ s v).2.1 < h ∧ (Φ s v).1 < 10 := by
  have hB := KB_bd h2.le (hK T ⟨hT, le_rfl⟩)
  refine ext_rt hT (fun s hs => ⟨?_, ?_⟩) ((ev_rt (S.cy v) y2).and (ev_rt (S.cx v) (by linarith)))
    (Eventually.and ?_ (ev_gt (S.cy v) y1))
  · exact lt_of_le_of_lt (S.mono (convex_Icc 0 T) h2.le hK hs ⟨hT, le_rfl⟩ hs.2) y2
  · refine lt_of_le_of_ne (hK s hs).2.2.2.1 fun hx => ?_
    have hs2 : s < T := lt_of_le_of_ne hs.2 fun h => by rw [h] at hx; linarith
    have hBs := KB_bd h2.le (hK s hs)
    have hys := (hK s hs).2.1
    have hd : 0 < fx v.2.2 (Φ s v).1 (Φ s v).2.1 := by
      unfold fx; rw [hx, mul_assoc]
      exact mul_pos (by linarith [he.1]) (mul_pos_of_neg_of_neg (by linarith) (by linarith))
    obtain ⟨t, a1, a2⟩ := ((right_pos ((S.dx' hBs).sub_const 10) (by linarith) fun _ => hd).and
      (ev_mem hs.1 hs2)).exists
    linarith [(hK t a2).2.2.2.1]
  · refine (right_pos (S.dL hB).neg (by simp only [Pi.neg_apply]; linarith) fun _ => ?_).mono fun t ht => by
      simp only [Pi.neg_apply] at ht; linarith
    rw [fy_zero hL, sub_zero]
    linarith [fx_neg he.1 hL y1 (y2.trans h2)]

lemma Sys.caseB (S : Sys Φ) {v : E} (he : v.2.2 ∈ Icc (1:ℝ) 12) (hF : ¬ (v.1 = 3/2 ∧ v.2.1 = 1/2)) {h T : ℝ}
    (h2 : h < 2) (hT : 0 ≤ T)
    (hK : ∀ t ∈ Icc 0 T, Φ t v ∈ KB h) (hL : 0 < (Φ T v).1 - (Φ T v).2.1 - 1)
    (hx : (Φ T v).2.1 = h ∨ (Φ T v).1 = 10) :
    ∃ t, 0 ≤ t ∧ (h < (Φ t v).2.1 ∨ 10 < (Φ t v).1) ∧
      ∀ s ∈ Icc 0 t, ((Φ s v).2.1 < 1/2 ∨ 0 < (Φ s v).1 - (Φ s v).2.1 - 1) := by
  have hKT := hK T ⟨hT, le_rfl⟩
  have hB := KB_bd h2.le hKT
  refine ext_rt hT (fun s hs => ?_) ((ev_gt (((S.cx v).sub (S.cy v)).sub continuous_const) hL).mono fun _ => Or.inr) ?_
  · by_contra hcon
    push Not at hcon
    obtain ⟨c1, c2⟩ := hcon
    have hKs := hK s hs
    have hL0 : (Φ s v).1 - (Φ s v).2.1 - 1 = 0 := le_antisymm c2 hKs.1
    have hs2 : s < T := lt_of_le_of_ne hs.2 fun h => by rw [h] at hL0; linarith
    have hy : 1/2 < (Φ s v).2.1 := lt_of_le_of_ne c1 fun h => S.notF he hF s ⟨by linarith, h.symm⟩
    have hBs := KB_bd h2.le hKs
    obtain ⟨t, a1, a2⟩ := ((right_pos (S.dL hBs).neg (by simp only [Pi.neg_apply]; linarith) fun _ => by
      rw [fy_zero hL0, sub_zero]; linarith [fx_neg he.1 hL0 hy (by linarith [hKs.2.1])]).and (ev_mem hs.1 hs2)).exists
    simp only [Pi.neg_apply] at a1
    linarith [(hK t a2).1]
  · rcases hx with hx | hx
    · refine (right_pos ((S.dy' hB).sub_const h) (by linarith) fun _ => ?_).mono fun t ht => Or.inl (by linarith)
      exact mul_pos (by linarith [hKT.2.2.1]) hL
    · refine (right_pos ((S.dx' hB).sub_const 10) (by linarith) fun _ => ?_).mono fun t ht => Or.inr (by linarith)
      have := hKT.2.1
      unfold fx; rw [hx, mul_assoc]
      exact mul_pos (by linarith [he.1]) (mul_pos_of_neg_of_neg (by linarith) (by linarith))
end Hom

namespace Hom
open Set Filter Topology Metric
variable {Φ : ℝ → E → E}

lemma Sys.dl (S : Sys Φ) (v : E) (a b c t : ℝ) :
    HasDerivAt (fun t => a * (Φ t v).1 + b * (Φ t v).2.1 + c) (a * (V (Φ t v)).1 + b * (V (Φ t v)).2.1) t :=
  (((S.dx v t).const_mul a).add ((S.dy v t).const_mul b)).add_const c

/-- three lines, kept from one side -/
lemma Sys.out3 (S : Sys Φ) {v : E} {T : ℝ} (a b c : Fin 3 → ℝ) (hB : ∀ t ∈ Icc 0 T, Φ t v ∈ Bx)
    (h0 : ∀ i, 0 ≤ a i * v.1 + b i * v.2.1 + c i)
    (h : ∀ t ∈ Icc 0 T, (∀ i, 0 ≤ a i * (Φ t v).1 + b i * (Φ t v).2.1 + c i) → ∀ i,
      a i * (Φ t v).1 + b i * (Φ t v).2.1 + c i = 0 →
      0 < a i * fx v.2.2 (Φ t v).1 (Φ t v).2.1 + b i * fy (Φ t v).1 (Φ t v).2.1) :
    ∀ t ∈ Icc 0 T, ∀ i, 0 ≤ a i * (Φ t v).1 + b i * (Φ t v).2.1 + c i := by
  refine stay_out (fun i t => S.dl v (a i) (b i) (c i) t) (by simpa [S.F.zero] using h0) fun t ht h1 i h2 => ?_
  rw [V_eq (hB t ht), P1, P2, S.e]; exact h t ht h1 i h2

lemma Sys.in3 {n : ℕ} (S : Sys Φ) {v : E} {T : ℝ} (a b c : Fin n → ℝ) (hB : ∀ t ∈ Icc 0 T, Φ t v ∈ Bx)
    (h0 : ∃ i, a i * v.1 + b i * v.2.1 + c i ≤ 0)
    (h : ∀ t ∈ Icc 0 T, (∀ i, 0 ≤ a i * (Φ t v).1 + b i * (Φ t v).2.1 + c i) → ∀ i,
      a i * (Φ t v).1 + b i * (Φ t v).2.1 + c i = 0 →
      a i * fx v.2.2 (Φ t v).1 (Φ t v).2.1 + b i * fy (Φ t v).1 (Φ t v).2.1 < 0) :
    ∀ t ∈ Icc 0 T, ∃ i, a i * (Φ t v).1 + b i * (Φ t v).2.1 + c i ≤ 0 := by
  refine stay_in (fun i t => S.dl v (a i) (b i) (c i) t) (by simpa [S.F.zero] using h0) fun t ht h1 i h2 => ?_
  rw [V_eq (hB t ht), P1, P2, S.e]; exact h t ht h1 i h2

lemma Sys.O1 (S : Sys Φ) {v : E} (he : v.2.2 = 1) (hv : v.1 - v.2.1 - 1 = 0) (h1 : 1 ≤ v.2.1) (h2 : v.2.1 < 2) {T : ℝ}
    (hT : 0 ≤ T) (hK : ∀ t ∈ Icc 0 T, Φ t v ∈ KA) : 4/3 ≤ (Φ T v).1 := by
  have hx : v.1 = v.2.1 + 1 := by linarith
  have := S.out3 ![41, 45, 3] ![-46, -30, 0] ![-31, -47, -4] (fun t ht => (KA_bd (hK t ht)).1)
    (fun i => by fin_cases i <;> simp <;> rw [hx] <;> linarith) (fun t ht h i => by
      have a0 := h 0; have a1 := h 1; have a2 := h 2
      simp at a0 a1 a2
      have hL := (hK t ht).1
      have hy : (Φ t v).2.1 < 2 := by
        have := S.anti (convex_Icc 0 T) hK ⟨le_rfl, hT⟩ ht ht.1
        simp only [S.F.zero] at this; linarith
      rw [he]
      fin_cases i
      · exact eO0 (by linarith) hL hy
      · exact eO1 (by linarith) (by linarith) hL hy.le
      · exact eO2 (by linarith) hL hy.le) T ⟨hT, le_rfl⟩ 2
  simp at this; linarith

lemma Sys.O2 (S : Sys Φ) {v : E} (he : v.2.2 = 1) (hv : v.1 - v.2.1 - 1 = 0) (h1 : 1/3 ≤ v.2.1) (h2 : v.2.1 < 1/2) {T h : ℝ}
    (hh : h < 2) (hT : 0 ≤ T) (hK : ∀ t ∈ Icc 0 T, Φ t v ∈ KB h) : (Φ T v).2.1 ≤ 11/6 ∧ (Φ T v).1 < 10 := by
  have hx : v.1 = v.2.1 + 1 := by linarith
  have := S.out3 ![3, -210, -234] ![18, 510, 132] ![-10, 169, 421] (fun t ht => KB_bd hh.le (hK t ht))
    (fun i => by fin_cases i <;> simp <;> rw [hx] <;> linarith) (fun t ht h i => by
      have a0 := h 0; have a1 := h 1; have a2 := h 2
      simp at a0 a1 a2
      have hL := (hK t ht).1
      have hy : (Φ t v).2.1 ≤ 2 := by linarith [(hK t ht).2.1]
      rw [he]
      fin_cases i
      · exact eO3 (by linarith) hL hy
      · exact eO4 (by linarith) (by linarith) hL hy
      · exact eO5 (by linarith) hL hy) T ⟨hT, le_rfl⟩ 2
  simp at this
  have hL := (hK T ⟨hT, le_rfl⟩).1
  constructor <;> linarith

lemma Sys.I1 (S : Sys Φ) {v : E} (he : v.2.2 = 12) (hv : v.1 - v.2.1 - 1 = 0) (h1 : 39/20 ≤ v.2.1) {T : ℝ}
    (hT : 0 ≤ T) (hK : ∀ t ∈ Icc 0 T, Φ t v ∈ KA) (hL : (Φ T v).1 - (Φ T v).2.1 - 1 = 0) (hy : (Φ T v).2.1 < 1/2) :
    (Φ T v).2.1 ≤ 11/30 := by
  have hx : v.1 = v.2.1 + 1 := by linarith
  obtain ⟨i, hi⟩ := S.in3 ![65, 45, -5] ![-85, -15, 65] ![-26, -37, -17] (fun t ht => (KA_bd (hK t ht)).1)
    ⟨0, by simp; rw [hx]; linarith⟩ (fun t ht h i => by
      have a0 := h 0; have a1 := h 1; have a2 := h 2
      simp at a0 a1 a2
      have hL := (hK t ht).1
      have hy := (KA_bd (hK t ht)).2.2
      rw [he]
      fin_cases i <;> intro h3 <;> simp at h3 ⊢
      · linarith [eI0 (by linarith) hL hy (by linarith)]
      · linarith [eI1 (by linarith) (by linarith) hL hy (by linarith)]
      · linarith [eI2 (by linarith) hL hy (by linarith)]) T ⟨hT, le_rfl⟩
  have := (KA_bd (hK T ⟨hT, le_rfl⟩)).2.1
  fin_cases i <;> simp at hi <;> linarith

lemma Sys.I2 (S : Sys Φ) {v : E} (he : v.2.2 = 12) (hv : v.1 - v.2.1 - 1 = 0) (h1 : v.2.1 ≤ 11/30) {T h : ℝ}
    (hh : h < 2) (hT : 0 ≤ T) (hK : ∀ t ∈ Icc 0 T, Φ t v ∈ KB h) (hL : (Φ T v).1 - (Φ T v).2.1 - 1 = 0) :
    (Φ T v).2.1 ≤ 1/2 := by
  have hx : v.1 = v.2.1 + 1 := by linarith
  obtain ⟨i, hi⟩ := S.in3 ![-156, -690] ![846, -630] ![-97, 4963] (fun t ht => KB_bd hh.le (hK t ht))
    ⟨0, by simp; rw [hx]; linarith⟩ (fun t ht h i => by
      have a0 := h 0; have a1 := h 1
      simp at a0 a1
      have hL := (hK t ht).1
      have hy : (Φ t v).2.1 ≤ 2 := by linarith [(hK t ht).2.1]
      rw [he]
      fin_cases i <;> intro h3 <;> simp at h3 ⊢
      · linarith [eI3 (by linarith) hL hy (by linarith)]
      · linarith [eI4 (by linarith) hL hy (by linarith)]) T ⟨hT, le_rfl⟩
  have := (hK T ⟨hT, le_rfl⟩).2.1
  fin_cases i <;> simp at hi <;> linarith

/-- for every `h` close to 2 some parameter has a path that leaves `(h+1, h)` and returns to it -/
theorem Sys.ret (S : Sys Φ) {h : ℝ} (h1 : 39/20 ≤ h) (h2 : h < 2) : ∃ e ∈ Icc (1:ℝ) 12, ∃ T T', 0 ≤ T ∧ 0 ≤ T' ∧
    (∀ t ∈ Icc 0 T, Φ t (pt h e) ∈ KA) ∧ (Φ T (pt h e)).1 - (Φ T (pt h e)).2.1 - 1 = 0 ∧
    1/500 ≤ (Φ T (pt h e)).2.1 ∧ (Φ T (pt h e)).2.1 < 1/2 ∧
    (∀ t ∈ Icc 0 T', Φ t (Φ T (pt h e)) ∈ KB h) ∧ Φ T' (Φ T (pt h e)) = pt h e := by
  have A := fun e : Icc (1:ℝ) 12 => S.phaseA (v := pt h e) e.2 (pt_KA h1 h2 e.2) (by simp only [pt]; linarith) h2
  choose T hT hK hL hy using A
  have hF : ∀ e : Icc (1:ℝ) 12, ¬ ((pt h e).1 = 3/2 ∧ (pt h e).2.1 = 1/2) := fun e h' => by
    have := h'.2; simp only [pt] at this; linarith
  have hy' : ∀ e, 1/500 ≤ (Φ (T e) (pt h e)).2.1 := fun e => (KA_bd (hK e _ ⟨hT e, le_rfl⟩)).2.1
  have hpt : Continuous fun e : Icc (1:ℝ) 12 => pt h e := by unfold pt; fun_prop
  have hflow : Continuous fun q : Icc (1:ℝ) 12 × ℝ => Φ q.2 (pt h q.1) :=
    S.F.cont.comp (continuous_snd.prodMk (hpt.comp continuous_fst))
  have c1 : Continuous fun q : Icc (1:ℝ) 12 × ℝ => (Φ q.2 (pt h q.1)).1 := continuous_fst.comp hflow
  have c2 : Continuous fun q : Icc (1:ℝ) 12 × ℝ => (Φ q.2 (pt h q.1)).2.1 := continuous_fst.comp (continuous_snd.comp hflow)
  have hTc : Continuous T := by
    refine hit_cont (g := fun q : Icc (1:ℝ) 12 × ℝ => max (-((Φ q.2 (pt h q.1)).1 - (Φ q.2 (pt h q.1)).2.1 - 1)) ((Φ q.2 (pt h q.1)).2.1 - 1/2))
      (((c1.sub c2).sub continuous_const).neg.max (c2.sub continuous_const)) hT (fun e t ht => S.before e.2 (hF e) (hK e) t ht) fun e => ?_
    filter_upwards [S.after (v := pt h e) e.2 (KA_bd (hK e _ ⟨hT e, le_rfl⟩)).1 (hL e) (hy e), ev_rt (S.cy (pt h e)) (hy e)] with t a1 a2
    exact max_lt (by linarith) (by linarith)
  let w : Icc (1:ℝ) 12 → E := fun e => Φ (T e) (pt h e)
  have hw : Continuous w := S.F.cont.comp (hTc.prodMk hpt)
  have hwe : ∀ e, (w e).2.2 = e := fun e => S.e _ _
  have hwe' : ∀ e, (w e).2.2 ∈ Icc (1:ℝ) 12 := fun e => by rw [hwe]; exact e.2
  have hwF : ∀ e, ¬ ((w e).1 = 3/2 ∧ (w e).2.1 = 1/2) := fun e => S.notF e.2 (hF e) _
  have hW : Continuous fun q : Icc (1:ℝ) 12 × ℝ => Φ q.2 (w q.1) :=
    S.F.cont.comp (continuous_snd.prodMk (hw.comp continuous_fst))
  have B := fun e => S.phaseB (hwe' e) h1 h2 (hL e) (hy' e) (hy e)
  choose U hU hKB hcase using B
  by_contra hcon
  have hno : ∀ e, ¬ ((Φ (U e) (w e)).1 - (Φ (U e) (w e)).2.1 - 1 = 0 ∧ (Φ (U e) (w e)).2.1 = h) := fun e hc =>
    hcon ⟨e, e.2, T e, U e, hT e, hU e, hK e, hL e, hy' e, hy e, hKB e,
      Prod.ext (show (Φ (U e) (w e)).1 = h + 1 by linarith [hc.1, hc.2]) (Prod.ext hc.2 ((S.e _ _).trans (hwe e)))⟩
  have cx : Continuous fun q : Icc (1:ℝ) 12 × ℝ => (Φ q.2 (w q.1)).1 := continuous_fst.comp hW
  have cy : Continuous fun q : Icc (1:ℝ) 12 × ℝ => (Φ q.2 (w q.1)).2.1 := continuous_fst.comp (continuous_snd.comp hW)
  let A' : Set (Icc (1:ℝ) 12) := {e | ∃ t, 0 ≤ t ∧ (e, t) ∈ {q : Icc (1:ℝ) 12 × ℝ | (Φ q.2 (w q.1)).1 - (Φ q.2 (w q.1)).2.1 - 1 < 0 ∧ 1/2 < (Φ q.2 (w q.1)).2.1} ∧
    ∀ s ∈ Icc 0 t, (e, s) ∈ {q : Icc (1:ℝ) 12 × ℝ | (Φ q.2 (w q.1)).2.1 < h ∧ (Φ q.2 (w q.1)).1 < 10}}
  let B' : Set (Icc (1:ℝ) 12) := {e | ∃ t, 0 ≤ t ∧ (e, t) ∈ {q : Icc (1:ℝ) 12 × ℝ | h < (Φ q.2 (w q.1)).2.1 ∨ 10 < (Φ q.2 (w q.1)).1} ∧
    ∀ s ∈ Icc 0 t, (e, s) ∈ {q : Icc (1:ℝ) 12 × ℝ | (Φ q.2 (w q.1)).2.1 < 1/2 ∨ 0 < (Φ q.2 (w q.1)).1 - (Φ q.2 (w q.1)).2.1 - 1}}
  have oA : IsOpen A' := open_ex
    ((isOpen_lt ((cx.sub cy).sub continuous_const) continuous_const).inter (isOpen_lt continuous_const cy))
    ((isOpen_lt cy continuous_const).inter (isOpen_lt cx continuous_const))
  have oB : IsOpen B' := open_ex
    ((isOpen_lt continuous_const cy).union (isOpen_lt continuous_const cx))
    ((isOpen_lt cy continuous_const).union (isOpen_lt continuous_const ((cx.sub cy).sub continuous_const)))
  have inA : ∀ e, (Φ (U e) (w e)).1 - (Φ (U e) (w e)).2.1 - 1 = 0 ∧ 1/2 < (Φ (U e) (w e)).2.1 ∧ (Φ (U e) (w e)).2.1 < h → e ∈ A' :=
    fun e hc => S.caseA (hwe' e) h2 (hU e) (hKB e) hc.1 hc.2.1 hc.2.2
  have inB : ∀ e, 0 < (Φ (U e) (w e)).1 - (Φ (U e) (w e)).2.1 - 1 ∧ ((Φ (U e) (w e)).2.1 = h ∨ (Φ (U e) (w e)).1 = 10) → e ∈ B' :=
    fun e hc => S.caseB (hwe' e) (hwF e) h2 (hU e) (hKB e) hc.1 hc.2
  have cov : ∀ e, e ∈ A' ∨ e ∈ B' := fun e => by
    rcases hcase e with hc | hc | hc
    · exact Or.inl (inA e hc)
    · exact Or.inr (inB e hc)
    · exact absurd hc (hno e)
  have disj : ∀ e, e ∈ A' → e ∈ B' → False := by
    rintro e ⟨t, ht, ⟨p1, p2⟩, p3⟩ ⟨s, hs, q1, q2⟩
    simp only [mem_ofPred_eq] at p1 p2 p3 q1 q2
    rcases le_total s t with hst | hst
    · have := p3 s ⟨hs, hst⟩
      rcases q1 with q | q <;> linarith [this.1, this.2]
    · rcases q2 t ⟨ht, hst⟩ with q | q <;> linarith
  have hcl : IsClopen A' := by
    refine ⟨⟨?_⟩, oA⟩
    have : A'ᶜ = B' := by
      ext e; exact ⟨fun h => (cov e).resolve_left h, fun h h' => disj e h' h⟩
    rw [this]; exact oB
  let e1 : Icc (1:ℝ) 12 := ⟨1, by norm_num, by norm_num⟩
  let e2 : Icc (1:ℝ) 12 := ⟨12, by norm_num, by norm_num⟩
  have m1 : e1 ∈ A' := by
    have a1 := S.O1 (v := pt h e1) rfl (by simp [pt]) (by simp only [pt]; linarith) h2 (hT e1) (hK e1)
    have a2 := S.O2 (v := w e1) (hwe e1) (hL e1) (by linarith [hL e1]) (hy e1) h2 (hU e1) (hKB e1)
    rcases hcase e1 with hc | hc | hc
    · exact inA e1 hc
    · rcases hc.2 with h' | h' <;> linarith [a2.1, a2.2]
    · exact absurd hc (hno e1)
  have m2 : e2 ∈ B' := by
    have a1 := S.I1 (v := pt h e2) rfl (by simp [pt]) h1 (hT e2) (hK e2) (hL e2) (hy e2)
    rcases hcase e2 with hc | hc | hc
    · linarith [S.I2 (v := w e2) (hwe e2) (hL e2) a1 h2 (hU e2) (hKB e2) hc.1, hc.2.1]
    · exact inB e2 hc
    · exact absurd hc (hno e2)
  have : PreconnectedSpace (Icc (1:ℝ) 12) := Subtype.preconnectedSpace isPreconnected_Icc
  rcases isClopen_iff.1 hcl with h' | h'
  · rw [h'] at m1; exact m1
  · exact disj e2 (h' ▸ mem_univ _) m2
end Hom

namespace Hom
open Set Filter Topology Metric
variable {Φ : ℝ → E → E}

lemma Sys.lim (S : Sys Φ) {K : Set E} (hK : IsClosed K) {P : ℕ → E} {p s : E} (hP : Tendsto P atTop (𝓝 p)) (σ : ℝ)
    {τ : ℕ → ℝ} (h0 : ∀ n, 0 ≤ τ n) (h1 : ∀ n, ∀ t ∈ Icc 0 (τ n), Φ (σ * t) (P n) ∈ K)
    (h2 : Tendsto (fun n => Φ (σ * τ n) (P n)) atTop (𝓝 s)) (hs : V s = 0) (hne : p ≠ s) :
    Tendsto τ atTop atTop ∧ ∀ t, 0 ≤ t → Φ (σ * t) p ∈ K := by
  have a : Tendsto τ atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro M
    by_contra hcon
    have hf : ∃ᶠ n in atTop, τ n ∈ Icc 0 M := by
      rw [not_eventually] at hcon
      exact hcon.mono fun n hn => ⟨h0 n, (not_le.1 hn).le⟩
    obtain ⟨a, -, φ, hφ, ha⟩ := isCompact_Icc.tendsto_subseq' hf
    have b1 : Tendsto (fun n => Φ (σ * τ (φ n)) (P (φ n))) atTop (𝓝 (Φ (σ * a) p)) :=
      (S.F.cont.tendsto (σ * a, p)).comp ((ha.const_mul σ).prodMk_nhds (hP.comp hφ.tendsto_atTop))
    exact S.not_eq hs hne _ (tendsto_nhds_unique b1 (h2.comp hφ.tendsto_atTop))
  refine ⟨a, fun t ht => ?_⟩
  exact hK.mem_of_tendsto (((S.cs (σ * t)).tendsto p).comp hP)
    ((a.eventually_ge_atTop t).mono fun n hn => h1 n t ⟨ht, hn⟩)

/-- the homoclinic orbit in the scaled coordinates -/
theorem Sys.hom (S : Sys Φ) : ∃ w : E, w.2.2 ∈ Icc (1:ℝ) 12 ∧ w.2.1 < 1/2 ∧ (∀ t, 0 ≤ t → Φ t w ∈ KB 2) ∧
    (∀ t, t ≤ 0 → Φ t w ∈ KA) ∧ Tendsto (fun t => Φ t w) atTop (𝓝 (3, 2, w.2.2)) ∧
    Tendsto (fun t => Φ t w) atBot (𝓝 (3, 2, w.2.2)) := by
  let h : ℕ → ℝ := fun n => 2 - 1 / (20 * ((n:ℝ) + 1))
  have hh : ∀ n, 39/20 ≤ h n ∧ h n < 2 := fun n => by
    have hn : (0:ℝ) ≤ n := n.cast_nonneg
    have h1 : 1 / (20 * ((n:ℝ) + 1)) ≤ 1/20 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have h2 : 0 < 1 / (20 * ((n:ℝ) + 1)) := by positivity
    constructor <;> simp only [h] <;> linarith
  have hlim : Tendsto h atTop (𝓝 2) := by
    have : Tendsto (fun n : ℕ => 1 / (20 * ((n:ℝ) + 1))) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1/20)
      simp only [mul_zero] at this
      refine this.congr fun n => ?_
      field_simp
    have := this.const_sub 2
    rw [sub_zero] at this
    exact this
  have R := fun n => S.ret (hh n).1 (hh n).2
  choose e he T T' hT hT' hA hL y1 y2 hB hr using R
  let w : ℕ → E := fun n => Φ (T n) (pt (h n) (e n))
  have hwA : ∀ n, w n ∈ KA := fun n => hA n _ ⟨hT n, le_rfl⟩
  obtain ⟨p, hp, φ, hφ, hlimw⟩ := KA_cpt.tendsto_subseq hwA
  have hφ' := hφ.tendsto_atTop
  have hwe : ∀ n, (w n).2.2 = e n := fun n => S.e _ _
  have hee : Tendsto (fun n => e (φ n)) atTop (𝓝 p.2.2) := by
    have := ((continuous_snd.comp continuous_snd).tendsto p).comp hlimw
    exact this.congr fun n => hwe (φ n)
  have hpt : Tendsto (fun n => pt (h (φ n)) (e (φ n))) atTop (𝓝 (3, 2, p.2.2)) := by
    have h1 := hlim.comp hφ'
    have h2 := (h1.add_const 1).prodMk_nhds (h1.prodMk_nhds hee)
    norm_num at h2
    exact h2
  have hpe := hp.2.1
  have hpy : p.2.1 ≤ 1/2 := le_of_tendsto (((continuous_fst.comp continuous_snd).tendsto p).comp hlimw)
    (Eventually.of_forall fun n => (y2 (φ n)).le)
  have hpL : p.1 - p.2.1 - 1 = 0 := by
    have hc : Continuous fun q : E => q.1 - q.2.1 - 1 := by fun_prop
    exact tendsto_nhds_unique ((hc.tendsto p).comp hlimw) (tendsto_const_nhds.congr fun n => (hL (φ n)).symm)
  have hpS : p ≠ (3, 2, p.2.2) := fun h' => by
    have : p.2.1 = 2 := by rw [h']
    linarith
  have hback : ∀ n t, Φ (-1 * t) (w n) = Φ (T n - t) (pt (h n) (e n)) := fun n t => by
    simp only [w]; rw [← S.F.add]; congr 1; ring
  obtain ⟨-, fw⟩ := S.lim (KB_cl 2) hlimw 1 (τ := fun n => T' (φ n)) (fun n => hT' _)
    (fun n t ht => by
      rw [one_mul]
      obtain ⟨c1, c2, c3⟩ := hB (φ n) t ht
      exact ⟨c1, c2.trans (hh _).2.le, c3⟩)
    (hpt.congr fun n => by rw [one_mul]; exact (hr (φ n)).symm) (V_S hpe) hpS
  obtain ⟨hTinf, bw⟩ := S.lim KA_cl hlimw (-1) (τ := fun n => T (φ n)) (fun n => hT _)
    (fun n t ht => by
      simp only [Function.comp]
      rw [hback]
      exact hA (φ n) _ ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    (hpt.congr fun n => by simp only [Function.comp]; rw [hback, sub_self, S.F.zero]) (V_S hpe) hpS
  have fw' : ∀ t, 0 ≤ t → Φ t p ∈ KB 2 := fun t ht => by simpa using fw t ht
  have bw' : ∀ t, t ≤ 0 → Φ t p ∈ KA := fun t ht => by simpa using bw (-t) (by linarith)
  have hpF : ¬ (p.1 = 3/2 ∧ p.2.1 = 1/2) := by
    rintro ⟨q1, q2⟩
    have hpq : p = (3/2, 1/2, p.2.2) := Prod.ext q1 (Prod.ext q2 rfl)
    have hfix : ∀ t, Φ t p = p := fun t => S.eqb p (by rw [hpq]; exact V_F hpe) t
    have near : ∀ᶠ q in 𝓝 p, ∀ t ∈ Icc (-1000:ℝ) 0, |(Φ t q).1 - 3/2| < 1/100 ∧ |(Φ t q).2.1 - 1/2| < 1/100 := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
      have hc : Continuous fun z : E × ℝ => Φ z.2 z.1 := S.F.cont.comp (continuous_snd.prodMk continuous_fst)
      have o1 : IsOpen {z : E × ℝ | |(Φ z.2 z.1).1 - 3/2| < 1/100 ∧ |(Φ z.2 z.1).2.1 - 1/2| < 1/100} :=
        (isOpen_lt ((continuous_fst.comp hc).sub continuous_const).abs continuous_const).inter
          (isOpen_lt ((continuous_fst.comp (continuous_snd.comp hc)).sub continuous_const).abs continuous_const)
      refine o1.mem_nhds ?_
      simp only [mem_ofPred_eq, hfix, q1, q2]
      norm_num
    obtain ⟨n, a1, a2⟩ := ((hlimw.eventually near).and (hTinf.eventually_ge_atTop 1000)).exists
    simp only [Function.comp] at a1
    refine S.near (v := w (φ n)) (a := -1000) (by rw [hwe]; exact he _) (fun h' => ?_)
      (fun t ht => ?_) (Or.inl fun t ht => ?_)
    · have := y2 (φ n); have := h'.2; simp only [w] at this; linarith
    · have := a1 t ⟨ht.1, by linarith [ht.2]⟩
      exact ⟨this.1.le, this.2.le⟩
    · have := hback (φ n) (-t)
      rw [show -1 * -t = t by ring] at this
      rw [this]
      exact (hA (φ n) _ ⟨by linarith [ht.1], by linarith [ht.2]⟩).1
  have hpy' : p.2.1 < 1/2 := lt_of_le_of_ne hpy fun h' => hpF ⟨by linarith, h'⟩
  refine ⟨p, hpe, hpy', fw', bw', ?_, ?_⟩
  · obtain ⟨c, hc, -, -⟩ := mono_lim (S.mono (convex_Ici 0) le_rfl fun t ht => fw' t ht) (B := 2) fun t ht => (fw' t ht).2.1
    obtain ⟨g1, g2 | g2⟩ := S.conv shift_top (KB_cpt le_rfl) (fun q hq => KB_bd le_rfl hq)
      (fun q hq => by linarith [hq.2.2.1]) ((eventually_ge_atTop 0).mono fw') hc inferInstance
    · rw [g2] at g1
      exact (S.noF hpe hpF lng_top (by convert g1 using 3; norm_num)
        (Or.inr ((eventually_ge_atTop 0).mono fun t ht => (fw' t ht).1))).elim
    · rw [g2] at g1; convert g1 using 3; norm_num
  · have hm : MonotoneOn (fun t => (Φ (-t) p).2.1) (Ici 0) := fun s hs t ht hst =>
      S.anti (convex_Iic 0) (fun t ht => bw' t ht) (by simpa using ht) (by simpa using hs) (by linarith)
    obtain ⟨c, hc, -, -⟩ := mono_lim hm (B := 2) fun t ht => (KA_bd (bw' (-t) (by linarith))).2.2
    have hc' : Tendsto (fun t => (Φ t p).2.1) atBot (𝓝 c) := by
      exact (hc.comp tendsto_neg_atBot_atTop).congr fun t => by simp
    obtain ⟨g1, g2 | g2⟩ := S.conv shift_bot KA_cpt (fun q hq => (KA_bd hq).1)
      (fun q hq => by linarith [(KA_bd hq).2.1]) ((eventually_le_atBot 0).mono bw') hc' inferInstance
    · rw [g2] at g1
      exact (S.noF hpe hpF lng_bot (by convert g1 using 3; norm_num)
        (Or.inl ((eventually_le_atBot 0).mono fun t ht => (bw' t ht).1))).elim
    · rw [g2] at g1; convert g1 using 3; norm_num
end Hom

namespace Hom
open Set Filter Topology OMA.S_four_reaction_networks_homoclinic_orbit

theorem final : ∃ (i : Fin 7) (k : Fin 4 → ℝ), (∀ j, 0 < k j) ∧ ∃ x y : ℝ → ℝ, IsHomoclinic (network i) k x y := by
  obtain ⟨Φ, S⟩ := exists_flow
  obtain ⟨w, he, hy, hf, hb, ht, hbt⟩ := S.hom
  obtain ⟨e, hee⟩ : ∃ e, e = w.2.2 := ⟨_, rfl⟩
  rw [← hee] at he ht hbt
  have e0 : 0 < e := by linarith [he.1]
  have e0' : e ≠ 0 := e0.ne'
  have hB : ∀ t, Φ t w ∈ Bx ∧ 0 < (Φ t w).1 ∧ 0 < (Φ t w).2.1 := fun t => by
    rcases le_total 0 t with h | h
    · have := hf t h
      exact ⟨KB_bd le_rfl this, by linarith [this.1, this.2.2.1], by linarith [this.2.2.1]⟩
    · have := KA_bd (hb t h)
      obtain ⟨-, -, -, a3, -⟩ := lA_all (hb t h).2.2
      exact ⟨this.1, by linarith, by linarith [this.2.1]⟩
  have px := continuous_fst.tendsto ((3, 2, e) : E)
  have py := (continuous_fst.comp continuous_snd).tendsto ((3, 2, e) : E)
  refine ⟨0, ![2 * e / 9, 1, 1, 1 / (2 * e)], fun j => ?_, fun t => (Φ t w).1, fun t => e * (Φ t w).2.1, ?_, ?_, ?_, ?_,
    3, e * 2, by norm_num, by positivity, ?_, ?_, ?_, ?_⟩
  · fin_cases j <;> simp <;> positivity
  · intro t
    refine (S.dx' (hB t).1).congr_deriv ?_
    rw [← hee]
    simp [velX, network, Fin.sum_univ_four, fx]
    field_simp
    ring
  · intro t
    refine ((S.dy' (hB t).1).const_mul e).congr_deriv ?_
    simp [velY, network, Fin.sum_univ_four, fy]
    field_simp
    ring
  · exact fun t => ⟨(hB t).2.1, mul_pos e0 (hB t).2.2⟩
  · have h1 : ∀ᶠ t in atTop, 1/2 < (Φ t w).2.1 := (py.comp ht).eventually (lt_mem_nhds (by norm_num))
    obtain ⟨t, h2⟩ := h1.exists
    refine ⟨0, t, fun h => ?_⟩
    have h3 := mul_left_cancel₀ e0' (Prod.ext_iff.1 h).2
    simp only [S.F.zero] at h3
    linarith
  · simp [velX, network, Fin.sum_univ_four]
    field_simp
    ring
  · simp [velY, network, Fin.sum_univ_four]
    field_simp
    ring
  · exact (px.comp hbt).prodMk_nhds ((py.comp hbt).const_mul e)
  · exact (px.comp ht).prodMk_nhds ((py.comp ht).const_mul e)
end Hom

theorem OMA.solution : type_of% @OMA.S_four_reaction_networks_homoclinic_orbit.main := Hom.final
