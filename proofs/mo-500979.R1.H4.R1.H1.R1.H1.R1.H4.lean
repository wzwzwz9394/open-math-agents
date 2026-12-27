import OMAReductions.R_mo_500979_R1_H4_R1_H1_R1_H1_R1
import Mathlib

/-! Extend a finite table by blending extensions on successive balls. -/

-- Credit: @bigdegenenergy

namespace OMA.P_mo_500979_R1_H4_R1_H1_R1_H1_R1_H4

open Set Metric
open scoped NNReal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def cutoff (n : ℕ) (x : E) : ℝ := max 0 (min 1 ((n : ℝ) + 1 - ‖x‖))

private theorem cutoffLipschitz (n : ℕ) : LipschitzWith 1 (cutoff (E := E) n) := by
  unfold cutoff
  apply LipschitzWith.const_max
  apply LipschitzWith.const_min
  simpa using (LipschitzWith.const ((n : ℝ) + 1)).sub
    (lipschitzWith_one_norm : LipschitzWith 1 (norm : E → ℝ))

private theorem cutoffMem (n : ℕ) (x : E) : cutoff n x ∈ Icc 0 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private theorem cutoffOne {n : ℕ} {x : E} (h : ‖x‖ ≤ n) : cutoff n x = 1 := by
  unfold cutoff
  rw [min_eq_left (by linarith), max_eq_right (by norm_num)]

private theorem cutoffZero {n : ℕ} {x : E} (h : (n : ℝ) + 1 ≤ ‖x‖) : cutoff n x = 0 := by
  unfold cutoff
  rw [max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr h))]

private def stitch (n : ℕ) (u v : C(E, E)) : C(E, E) where
  toFun x := cutoff n x • u x + (1 - cutoff n x) • v x
  continuous_toFun :=
    (((cutoffLipschitz n).continuous).smul u.continuous).add
      ((continuous_const.sub (cutoffLipschitz n).continuous).smul v.continuous)

private def localBound (r : ℕ) (M L : ℝ) (u : C(E, E)) : Prop :=
  (∀ x, ‖x‖ ≤ r → ‖u x‖ ≤ M) ∧
    ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → dist (u x) (u y) ≤ L * dist x y

private theorem stitchBound {r n : ℕ} {M L : ℝ} {u v : C(E, E)}
    (hu : localBound r M L u) (hv : localBound r M L v) (_hM : 0 ≤ M) :
    localBound r M (L + 2 * M) (stitch n u v) := by
  refine ⟨fun x hx ↦ ?_, fun x y hx hy ↦ ?_⟩
  · let a := cutoff n x
    have h : a ∈ Icc 0 1 := cutoffMem n x
    change ‖a • u x + (1 - a) • v x‖ ≤ M
    calc
      _ ≤ a * ‖u x‖ + (1 - a) * ‖v x‖ := by
        simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg h.1,
          abs_of_nonneg (sub_nonneg.mpr h.2)] using norm_add_le (a • u x) ((1 - a) • v x)
      _ ≤ a * M + (1 - a) * M :=
        add_le_add (mul_le_mul_of_nonneg_left (hu.1 x hx) h.1)
          (mul_le_mul_of_nonneg_left (hv.1 x hx) (sub_nonneg.mpr h.2))
      _ = M := by ring
  · let a := cutoff n x
    let b := cutoff n y
    have h : a ∈ Icc 0 1 := cutoffMem n x
    have hd : |a - b| ≤ dist x y := by
      simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using (cutoffLipschitz n).dist_le_mul x y
    have hsub : ‖u y - v y‖ ≤ 2 * M := by
      linarith [norm_sub_le (u y) (v y), hu.1 y hy, hv.1 y hy]
    rw [dist_eq_norm]
    change ‖(a • u x + (1 - a) • v x) - (b • u y + (1 - b) • v y)‖ ≤ _
    rw [show (a • u x + (1 - a) • v x) - (b • u y + (1 - b) • v y) =
        a • (u x - u y) + (1 - a) • (v x - v y) + (a - b) • (u y - v y) by module]
    calc
      _ ≤ a * ‖u x - u y‖ + (1 - a) * ‖v x - v y‖ + |a - b| * ‖u y - v y‖ := by
        have hn := (norm_add_le (a • (u x - u y) + (1 - a) • (v x - v y))
          ((a - b) • (u y - v y))).trans
          (add_le_add (norm_add_le (a • (u x - u y)) ((1 - a) • (v x - v y))) le_rfl)
        simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg h.1,
          abs_of_nonneg (sub_nonneg.mpr h.2)] using hn
      _ ≤ a * (L * dist x y) + (1 - a) * (L * dist x y) + dist x y * (2 * M) :=
        add_le_add
          (add_le_add (mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using hu.2 x y hx hy) h.1)
            (mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using hv.2 x y hx hy)
              (sub_nonneg.mpr h.2)))
          (mul_le_mul hd hsub (norm_nonneg _) (by positivity))
      _ = _ := by ring

private theorem goodStitch {n : ℕ} {f : E → E} {s : Set E} {u v : C(E, E)}
    (hu : ∀ x ∈ s, ‖x‖ ≤ (n : ℝ) + 1 → u x = f x)
    (hv : ∀ x ∈ s, ‖x‖ ≤ (n : ℝ) + 2 → v x = f x) :
    ∀ x ∈ s, ‖x‖ ≤ (n : ℝ) + 2 → stitch n u v x = f x := by
  intro x hx hb
  change cutoff n x • u x + (1 - cutoff n x) • v x = f x
  rw [hv x hx hb]
  by_cases hc : ‖x‖ ≤ (n : ℝ) + 1
  · rw [hu x hx hc, ← add_smul]
    simp
  · rw [cutoffZero (le_of_not_ge hc)]
    simp

private theorem finiteLipschitz (s : Set E) (hs : s.Finite) (f : E → E) :
    ∃ K : ℝ≥0, LipschitzOnWith K f s := by
  let ratio (p : E × E) := dist (f p.1) (f p.2) / dist p.1 p.2
  obtain ⟨t, ht⟩ := ((hs.prod hs).image ratio).bddAbove
  obtain ⟨K, hK⟩ := exists_nat_gt t
  refine ⟨K, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  by_cases h : x = y
  · simp [h]
  have hv : ratio (x, y) ≤ t := ht ⟨(x, y), ⟨hx, hy⟩, rfl⟩
  have hp : 0 < dist x y := dist_pos.mpr h
  exact (div_le_iff₀ hp).mp (hv.trans hK.le)

private def joinMaps (g : ℕ → C(E, E)) : ℕ → C(E, E)
  | 0 => g 0
  | k + 1 => stitch k (joinMaps g k) (g (k + 1))

private theorem joinStable (g : ℕ → C(E, E)) (x : E) {r n : ℕ}
    (hx : ‖x‖ ≤ r) (hr : r ≤ n) : joinMaps g n x = joinMaps g r x := by
  induction n, hr using Nat.le_induction with
  | base => rfl
  | succ k hkr ih =>
    have h : ‖x‖ ≤ k := hx.trans (by exact_mod_cast hkr)
    change cutoff k x • joinMaps g k x + (1 - cutoff k x) • g (k + 1) x = _
    simpa [cutoffOne h] using ih

private theorem joinBound (g : ℕ → C(E, E)) {r : ℕ} {M L : ℝ}
    (hM : 0 ≤ M) (h : ∀ j ≤ r, localBound r M L (g j)) (k : ℕ) (hk : k ≤ r) :
    localBound r M (L + 2 * M * k) (joinMaps g k) := by
  induction k with
  | zero => simpa [joinMaps] using h 0 (Nat.zero_le r)
  | succ k ih =>
    have h' := h (k + 1) hk
    have hmono : localBound r M (L + 2 * M * k) (g (k + 1)) :=
      ⟨h'.1, fun x y hx hy ↦ (h'.2 x y hx hy).trans
        (mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ (2 * M * k : ℝ) by positivity]) dist_nonneg)⟩
    have hc := stitchBound (n := k) (ih (Nat.le_of_succ_le hk)) hmono hM
    have hnum : L + 2 * M * (↑(k + 1) : ℝ) = L + 2 * M * (k : ℝ) + 2 * M := by push_cast; ring
    simpa only [hnum, joinMaps] using hc

private theorem joinEq (g : ℕ → C(E, E)) {s : Set E} {f : E → E} {n : ℕ}
    (h : ∀ j ≤ n, ∀ x ∈ s, ‖x‖ ≤ (j : ℝ) + 1 → g j x = f x) :
    ∀ x ∈ s, ‖x‖ ≤ (n : ℝ) + 1 → joinMaps g n x = f x := by
  induction n with
  | zero => exact h 0 le_rfl
  | succ n ih =>
    have hprev := ih (fun j hj ↦ h j (Nat.le_succ_of_le hj))
    have hcur (x) (hx : x ∈ s) (hb : ‖x‖ ≤ (n : ℝ) + 2) : g (n + 1) x = f x :=
      h (n + 1) le_rfl x hx (by simpa only [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using hb)
    simpa only [joinMaps, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using goodStitch hprev hcur

variable [FiniteDimensional ℝ E]

private theorem controlledExtension (B L : ℕ → ℕ) :
    ∃ (M C : ℕ → ℝ), (∀ r, 0 ≤ M r ∧ 0 ≤ C r) ∧
      ∀ (n : ℕ) (s : Set E) (f : E → E), s.Finite →
        (∀ j ≤ n,
          (∀ x ∈ s, ‖x‖ ≤ (j : ℝ) + 1 → ‖f x‖ ≤ B j) ∧
          LipschitzOnWith (L j) f (s ∩ closedBall 0 ((j : ℝ) + 1))) →
        ∃ u : C(E, E), EqOn u f s ∧ ∀ r ≤ n, localBound r (M r) (C r) u := by
  let A (j : ℕ) : ℝ≥0 := lipschitzExtensionConstant E * (L j : ℝ≥0)
  let a (r : ℕ) : ℝ≥0 := (Finset.range (r+1)).sup A
  let b (r : ℕ) : ℕ := (Finset.range (r+1)).sup B
  let M (r : ℕ) : ℝ := b r + a r * (2 * r + 1)
  let C (r : ℕ) : ℝ := a r + 2 * M r * r
  have hM (r : ℕ) : 0 ≤ M r := by unfold M; positivity
  refine ⟨M, C, fun r ↦ ⟨hM r, by unfold C; positivity⟩, fun n s f hs hf ↦ ?_⟩
  have select (j : ℕ) : ∃ g : C(E, E), j ≤ n →
      LipschitzWith (A j) g ∧ ‖g 0‖ ≤ B j + A j * ((j : ℝ) + 1) ∧
      ∀ x ∈ s, ‖x‖ ≤ (j : ℝ) + 1 → g x = f x := by
    by_cases hj : j ≤ n
    · rcases (s ∩ closedBall (0 : E) ((j : ℝ) + 1)).eq_empty_or_nonempty with he | he
      · refine ⟨0, fun _ ↦ ⟨(LipschitzWith.const 0).weaken zero_le, ?_, ?_⟩⟩
        · simp only [ContinuousMap.zero_apply, norm_zero]
          positivity
        · intro x hx hb
          have hmem : x ∈ s ∩ closedBall (0 : E) ((j : ℝ) + 1) :=
            ⟨hx, mem_closedBall_zero_iff.mpr hb⟩
          rw [he] at hmem
          exact hmem.elim
      · obtain ⟨g, hg, heq⟩ := (hf j hj).2.extend_finite_dimension
        obtain ⟨x, hx⟩ := he
        have hnorm := mem_closedBall_zero_iff.mp hx.2
        refine ⟨⟨g, hg.continuous⟩, fun _ ↦ ⟨hg, ?_, ?_⟩⟩
        · change ‖g 0‖ ≤ _
          have htri : ‖g 0‖ ≤ dist (g 0) (g x) + ‖g x‖ := by
            simpa only [dist_zero_right] using dist_triangle (g 0) (g x) (0 : E)
          have hdist := hg.dist_le_mul 0 x
          rw [dist_zero_left, ← heq hx] at hdist
          rw [← heq hx] at htri
          have hb := (hf j hj).1 x hx.1 hnorm
          calc
            _ ≤ A j * ‖x‖ + B j := htri.trans (add_le_add hdist hb)
            _ ≤ _ := by rw [add_comm]; gcongr
        · exact fun y hy hny ↦ (heq ⟨hy, mem_closedBall_zero_iff.mpr hny⟩).symm
    · exact ⟨0, fun h ↦ (hj h).elim⟩
  choose g hg using select
  have hpieces (r j : ℕ) (hjr : j ≤ r) (hrn : r ≤ n) :
      localBound r (M r) (a r) (g j) := by
    obtain ⟨hl, h0, _⟩ := hg j (hjr.trans hrn)
    have hjr' : j ∈ Finset.range (r+1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hjr)
    have hA : A j ≤ a r := Finset.le_sup hjr'
    have hB : (B j : ℝ) ≤ b r := by exact_mod_cast (Finset.le_sup (f := B) hjr')
    refine ⟨fun x hx ↦ ?_, fun x y _ _ ↦ (hl.dist_le_mul x y).trans ?_⟩
    · have htri : ‖g j x‖ ≤ dist (g j x) (g j 0) + ‖g j 0‖ := by
        simpa only [dist_zero_right] using dist_triangle (g j x) (g j 0) (0 : E)
      have hdist := hl.dist_le_mul x 0
      rw [dist_zero_right] at hdist
      calc
        _ ≤ A j * ‖x‖ + (B j + A j * ((j : ℝ) + 1)) := htri.trans (add_le_add hdist h0)
        _ ≤ a r * r + (b r + a r * ((r : ℝ) + 1)) := by
          have hcast : (j : ℝ) ≤ r := by exact_mod_cast hjr
          gcongr
        _ = M r := by unfold M; ring
    · gcongr
  obtain ⟨K, hK⟩ := finiteLipschitz s hs f
  obtain ⟨v, hvl, hve⟩ := hK.extend_finite_dimension
  let w : C(E, E) := ⟨v, hvl.continuous⟩
  refine ⟨stitch n (joinMaps g n) w, ?_, fun r hr ↦ ?_⟩
  · intro x hx
    have hfx : w x = f x := (hve hx).symm
    change cutoff n x • joinMaps g n x + (1 - cutoff n x) • w x = f x
    rw [hfx]
    by_cases hball : ‖x‖ ≤ (n : ℝ) + 1
    · rw [joinEq g (fun j hj ↦ (hg j hj).2.2) x hx hball, ← add_smul]
      simp
    · rw [cutoffZero (le_of_not_ge hball)]
      simp
  · have he x (hx : ‖x‖ ≤ r) : stitch n (joinMaps g n) w x = joinMaps g r x := by
      change cutoff n x • joinMaps g n x + (1 - cutoff n x) • w x = _
      have hxn : ‖x‖ ≤ n := hx.trans (by exact_mod_cast hr)
      rw [cutoffOne hxn]
      simpa using joinStable g x hx hr
    have hloc := joinBound g (hM r) (fun j hj ↦ hpieces r j hj hr) r le_rfl
    exact ⟨fun x hx ↦ he x hx ▸ hloc.1 x hx, fun x y hx hy ↦ by
      rw [he x hx, he y hy]
      exact hloc.2 x y hx hy⟩


private abbrev Ambient := EuclideanSpace ℝ (Fin 3) × ℝ

private def tol (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private def stageControlled (B : ℕ → ℕ) (D : ℕ → ℕ → ℕ) (n : ℕ)
    (f : C(Ambient, Ambient)) : Prop :=
  (∀ r ≤ n, ∀ x : Ambient, ‖x‖ ≤ r → ‖f x‖ ≤ B r) ∧
  ∀ r ≤ n, ∀ m ≤ n, ∀ x y : Ambient,
    ‖x‖ ≤ r → ‖y‖ ≤ r → dist x y ≤ tol (D r m) → dist (f x) (f y) ≤ tol m

private def tableControl (B L : ℕ → ℕ) (n : ℕ) {s : Finset Ambient} (f : s → Ambient) : Prop :=
  ∀ r ≤ n,
    (∀ x : s, ‖x.val‖ ≤ (r : ℝ) + 1 → ‖f x‖ ≤ B r) ∧
    (∀ x y : s, ‖x.val‖ ≤ (r : ℝ) + 1 → ‖y.val‖ ≤ (r : ℝ) + 1 →
      dist (f x) (f y) ≤ (L r : ℝ) * dist x.val y.val)

private theorem positiveTol (m : ℕ) : 0 < tol m := by unfold tol; positivity

private theorem extendTable :
    ∀ (B L : ℕ → ℕ), ∃ (B' : ℕ → ℕ) (D : ℕ → ℕ → ℕ),
      ∀ (n : ℕ) (s : Finset Ambient) (f : s → Ambient), tableControl B L n f →
        ∃ g : C(Ambient, Ambient), stageControlled B' D n g ∧ ∀ x : s, g x.val = f x := by
  classical
  intro B L
  obtain ⟨M, C₀, hmc, extend⟩ := controlledExtension (E := Ambient) B L
  have hdenom r : 0 < C₀ r + 1 := by linarith [(hmc r).2]
  let B' (r : ℕ) : ℕ := (exists_nat_gt (M r)).choose
  let D (r m : ℕ) : ℕ := (exists_nat_one_div_lt
    (div_pos (positiveTol m) (hdenom r))).choose
  refine ⟨B', D, fun n s f hf ↦ ?_⟩
  let F (x : Ambient) := if h : x ∈ s then f ⟨x, h⟩ else 0
  have hF (x : s) : F x.val = f x := dif_pos x.property
  have hCtrl j (hj : j ≤ n) :
      (∀ x ∈ (s : Set Ambient), ‖x‖ ≤ (j : ℝ) + 1 → ‖F x‖ ≤ B j) ∧
        LipschitzOnWith (L j) F ((s : Set Ambient) ∩ closedBall 0 ((j : ℝ) + 1)) := by
    refine ⟨fun x hx hxn ↦ ?_, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
    · rw [hF (⟨x, hx⟩ : s)]
      exact (hf j hj).1 ⟨x, hx⟩ hxn
    · rw [hF (⟨x, hx.1⟩ : s), hF (⟨y, hy.1⟩ : s)]
      exact (hf j hj).2 ⟨x, hx.1⟩ ⟨y, hy.1⟩
        (mem_closedBall_zero_iff.mp hx.2) (mem_closedBall_zero_iff.mp hy.2)
  obtain ⟨g, hfg, hg⟩ := extend n (s : Set Ambient) F s.finite_toSet hCtrl
  refine ⟨g, ⟨?_, ?_⟩, fun x ↦ (hfg x.property).trans (hF x)⟩
  · intro r hr x hx
    exact ((hg r hr).1 x hx).trans (exists_nat_gt (M r)).choose_spec.le
  · intro r hr m _ x y hx hy hd
    have hD : tol (D r m) < tol m / (C₀ r + 1) :=
      (exists_nat_one_div_lt (div_pos (positiveTol m) (hdenom r))).choose_spec
    have hp : dist x y * (C₀ r + 1) ≤ tol m :=
      (le_div_iff₀ (hdenom r)).mp (hd.trans hD.le)
    have hle : C₀ r ≤ C₀ r + 1 := by linarith
    exact ((hg r hr).2 x y hx hy).trans ((mul_le_mul_of_nonneg_right hle dist_nonneg).trans
      (by simpa only [mul_comm (C₀ r + 1)] using hp))

end

end OMA.P_mo_500979_R1_H4_R1_H1_R1_H1_R1_H4

theorem OMA.solution : OMA.R_mo_500979_R1_H4_R1_H1_R1_H1_R1.H4 :=
  OMA.P_mo_500979_R1_H4_R1_H1_R1_H1_R1_H4.extendTable
