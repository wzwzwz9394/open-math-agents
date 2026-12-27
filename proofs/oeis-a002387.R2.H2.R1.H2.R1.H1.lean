-- Source: https://oeis.org/A002387
-- Credit: @Pixelstorm44

import OMAReductions.R_oeis_a002387_R2_H2_R1_H2_R1

/-!
Proof of `oeis-a002387.R2.H2.R1.H2.R1.H1`: for every `100 < n ≤ 300` and `675211 < k`, the strip
`(k + 1/2)^2 ≤ exp (2 * (n - γ)) < k^2 + k + 1/3` is empty.

We certify `γ = Real.eulerMascheroniConstant` to 145 decimal digits via midpoint
Euler-Maclaurin at `N = 512, K = 34` (using explicit binomial expansions of `(1 ± u)^(-2j)`
and elementary MVT bounds for `log ((1 + u) / (1 - u))`), enclose `exp 1` and `exp (1 - γ)`
via `Real.exp_bound` in `10^145`-scaled integer arithmetic, and verify for all `101 ≤ n ≤ 300`
that `exp (n - γ)` lies strictly away from `[K + 1/2, K + 1/2 + 1/1000]` (`min gap > 0.0027`).
-/

namespace OeisA002387R2H2H2

open Real Filter Topology

private def S : ℕ := 10 ^ 145

private lemma S_pos : 0 < S := by unfold S; positivity

private lemma S_posR : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr S_pos

private def cPairs : List (ℤ × ℕ) := [
  (1, 24),
  (-7, 960),
  (31, 8064),
  (-127, 30720),
  (511, 67584),
  (-1414477, 67092480),
  (8191, 98304),
  (-118518239, 267386880),
  (5749691557, 1882718208),
  (-91546277357, 3460300800),
  (162912981133, 578813952),
  (-1982765468311237, 549621596160),
  (22076500342261, 402653184),
  (-455371239541065869, 467077693440),
  (925118910976041358111, 46134391209984),
  (-16555640865486520478399, 35046933135360),
  (1302480594081611886641, 103079215104),
  (-904185845619475242495834469891, 2373943186025349120),
  (21194489326041221593005331, 1649267441664),
  (-143531742398845896012634103722237, 297527846476185600),
  (3342730069684120811652882591487741, 166800311980130304),
  (-22256729848336009246732182756923251, 24277216741294080),
  (912424254048568138351970895723328417, 19843985858101248),
  (-789453341324662409540561918158225679892869, 313518088059397079040),
  (11147697225254007513111810575214137741411, 74309393851613184),
  (-138774216525269492267278889184261960029330207, 14321446815038177280),
  (262559530727861921881866927518259047914603716781, 388138230285298827264),
  (-12761363511497245973575744337905525496252437981349, 250760427251989217280),
  (419840407831094306834595297832289933826084178563079, 102033553157705957376),
  (-700534210387317657846086373720757772905116340448339145899117, 1964119265799083261322854400),
  (914942546207257218347013581951612877187089501496318471, 27670116110564327424),
  (-984906992974082131403639312749965639328493302299366470382719, 301050863282939882373120),
  (4939031951109733965140066606930832835066903671403675776709554121, 14326922039263555196289024),
  (-683815428157937271065504753388761438699875983320779224773534231, 17708874310761169551360)
]

private def cRat (j : ℕ) : ℚ :=
  let p := cPairs.getD j (0, 1)
  (p.1 : ℚ) / (p.2 : ℚ)

/-! ### Part 1: Elementary Taylor bounds for `log ((1 + u) / (1 - u))` -/

private lemma geom_sum_sq (M : ℕ) (t : ℝ) (ht : t ^ 2 ≠ 1) :
    ∑ r ∈ Finset.range M, t ^ (2 * r) = (1 - t ^ (2 * M)) / (1 - t ^ 2) := by
  have h1 : 1 - t ^ 2 ≠ 0 := sub_ne_zero.mpr ht.symm
  rw [eq_div_iff h1]
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, add_mul, ih, show 2 * (M + 1) = 2 * M + 2 by omega, pow_add]
    ring

private lemma log_ratio_bounds (M : ℕ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    2 * (∑ r ∈ Finset.range M, u ^ (2 * r + 1) / (2 * r + 1 : ℝ)) ≤
      Real.log ((1 + u) / (1 - u)) ∧
    Real.log ((1 + u) / (1 - u)) ≤
      2 * (∑ r ∈ Finset.range M, u ^ (2 * r + 1) / (2 * r + 1 : ℝ)) +
        2 * u ^ (2 * M + 1) / ((2 * M + 1 : ℝ) * (1 - u ^ 2)) := by
  let f : ℝ → ℝ := fun t =>
    Real.log ((1 + t) / (1 - t)) - 2 * ∑ r ∈ Finset.range M, t ^ (2 * r + 1) / (2 * r + 1 : ℝ)
  have hf0 : f 0 = 0 := by simp [f]
  have hf_deriv : ∀ t ∈ Set.Icc (0 : ℝ) u, HasDerivAt f (2 * t ^ (2 * M) / (1 - t ^ 2)) t := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t < 1 := lt_of_le_of_lt ht.2 hu1
    have hp : 0 < 1 + t := by linarith
    have hm : 0 < 1 - t := by linarith
    have hsq_ne : t ^ 2 ≠ 1 := by nlinarith
    have h1 : HasDerivAt (fun x => Real.log ((1 + x) / (1 - x))) (2 / (1 - t ^ 2)) t := by
      have ha : HasDerivAt (fun x : ℝ => 1 + x) 1 t := (hasDerivAt_id' t).const_add 1
      have hb : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
        have h := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)
        exact h.congr_deriv (by ring)
      have hdiv := ha.div hb hm.ne'
      have hlog := hdiv.log (div_pos hp hm).ne'
      refine hlog.congr_deriv ?_
      dsimp only [Pi.div_apply]
      field_simp [hp.ne', hm.ne']
      ring
    have h2 : HasDerivAt (fun x => ∑ r ∈ Finset.range M, x ^ (2 * r + 1) / (2 * r + 1 : ℝ))
        (∑ r ∈ Finset.range M, t ^ (2 * r)) t := by
      have hterm : ∀ r ∈ Finset.range M,
          HasDerivAt (fun x : ℝ => x ^ (2 * r + 1) / (2 * r + 1 : ℝ)) (t ^ (2 * r)) t := by
        intro r _
        have hp' := (hasDerivAt_pow (2 * r + 1) t).div_const (2 * r + 1 : ℝ)
        have hne : (2 * r + 1 : ℝ) ≠ 0 := by positivity
        refine hp'.congr_deriv ?_
        simp only [Nat.add_sub_cancel]
        push_cast
        field_simp [hne]
      exact HasDerivAt.fun_sum hterm
    have hsub := h1.sub (h2.const_mul 2)
    refine hsub.congr_deriv ?_
    rw [geom_sum_sq M t hsq_ne]
    have h1t2 : 1 - t ^ 2 ≠ 0 := by nlinarith
    field_simp [h1t2]
    ring
  have hf_cont : ContinuousOn f (Set.Icc 0 u) :=
    fun t ht => (hf_deriv t ht).continuousAt.continuousWithinAt
  constructor
  · have hmono : MonotoneOn f (Set.Icc 0 u) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u) hf_cont
      · intro t ht
        exact (hf_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have hmem := interior_subset ht
        rw [(hf_deriv t hmem).deriv]
        have ht0 : 0 ≤ t := hmem.1
        have ht1 : t < 1 := lt_of_le_of_lt hmem.2 hu1
        have hden : 0 < 1 - t ^ 2 := by nlinarith
        positivity
    have hle : f 0 ≤ f u := hmono (Set.left_mem_Icc.mpr hu0) (Set.right_mem_Icc.mpr hu0) hu0
    rw [hf0] at hle
    dsimp only [f] at hle
    linarith
  · let C : ℝ := 2 / ((2 * M + 1 : ℝ) * (1 - u ^ 2))
    let g : ℝ → ℝ := fun t => f t - C * t ^ (2 * M + 1)
    have hg0 : g 0 = 0 := by simp [g, hf0]
    have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) u,
        HasDerivAt g (2 * t ^ (2 * M) / (1 - t ^ 2) - 2 * t ^ (2 * M) / (1 - u ^ 2)) t := by
      intro t ht
      have hfd := hf_deriv t ht
      have hgd : HasDerivAt (fun x => C * x ^ (2 * M + 1)) (2 * t ^ (2 * M) / (1 - u ^ 2)) t := by
        have hp' := (hasDerivAt_pow (2 * M + 1) t).const_mul C
        refine hp'.congr_deriv ?_
        have hne1 : (2 * M + 1 : ℝ) ≠ 0 := by positivity
        have hne2 : 1 - u ^ 2 ≠ 0 := by nlinarith
        simp only [Nat.add_sub_cancel, C]
        push_cast
        field_simp [hne1, hne2]
      exact hfd.sub hgd
    have hg_cont : ContinuousOn g (Set.Icc 0 u) :=
      fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt
    have hanti : AntitoneOn g (Set.Icc 0 u) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 u) hg_cont
      · intro t ht
        exact (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have hmem := interior_subset ht
        rw [(hg_deriv t hmem).deriv]
        have ht0 : 0 ≤ t := hmem.1
        have h1 : 0 < 1 - u ^ 2 := by nlinarith
        have h2 : 1 - u ^ 2 ≤ 1 - t ^ 2 := by nlinarith [hmem.2]
        have h3 : 0 ≤ 2 * t ^ (2 * M) := by positivity
        have h4 : 2 * t ^ (2 * M) / (1 - t ^ 2) ≤ 2 * t ^ (2 * M) / (1 - u ^ 2) :=
          div_le_div_of_nonneg_left h3 h1 h2
        linarith
    have hle : g u ≤ g 0 := hanti (Set.left_mem_Icc.mpr hu0) (Set.right_mem_Icc.mpr hu0) hu0
    rw [hg0] at hle
    dsimp only [g, f, C] at hle
    have hmul : 2 / ((2 * M + 1 : ℝ) * (1 - u ^ 2)) * u ^ (2 * M + 1) =
        2 * u ^ (2 * M + 1) / ((2 * M + 1 : ℝ) * (1 - u ^ 2)) := by ring
    linarith

/-! ### Part 2: Exact binomial expansion of `(1 - u)⁻¹^m` and `(1 + u)⁻¹^m` -/

private def binomSum (m L : ℕ) (u : ℝ) : ℝ :=
  ∑ i ∈ Finset.range L, ((Nat.choose (m - 1 + i) i : ℕ) : ℝ) * u ^ i

private def binomRem (m L : ℕ) (u : ℝ) : ℝ :=
  ∑ k ∈ Finset.range m, ((Nat.choose (k + L - 1) (L - 1) : ℕ) : ℝ) * (1 - u) ^ k

private lemma one_sub_mul_binomSum (m L : ℕ) (hm : 1 ≤ m) (hL : 1 ≤ L) (u : ℝ) :
    (1 - u) * binomSum (m + 1) L u =
      binomSum m L u - ((Nat.choose (m + L - 1) (L - 1) : ℕ) : ℝ) * u ^ L := by
  induction L with
  | zero => omega
  | succ L ih =>
    cases L with
    | zero =>
      simp [binomSum]
    | succ L =>
      have hL1 : 1 ≤ L + 1 := by omega
      have ih' := ih hL1
      simp only [binomSum, Finset.sum_range_succ] at ih' ⊢
      have hch : Nat.choose (m + (L + 1)) (L + 1) =
          Nat.choose (m - 1 + (L + 1)) (L + 1) + Nat.choose (m + L) L := by
        have h1 : m + (L + 1) = (m - 1 + (L + 1)) + 1 := by omega
        have h2 : m - 1 + (L + 1) = m + L := by omega
        rw [h1, Nat.choose_succ_succ, h2, add_comm]
      have hchR : ((Nat.choose (m + (L + 1)) (L + 1) : ℕ) : ℝ) =
          ((Nat.choose (m - 1 + (L + 1)) (L + 1) : ℕ) : ℝ) + ((Nat.choose (m + L) L : ℕ) : ℝ) := by
        exact_mod_cast hch
      have he1 : m + 1 - 1 + (L + 1) = m + (L + 1) := by omega
      have he2 : m + (L + 1) - 1 = m + L := by omega
      have he3 : m + (L + 1 + 1) - 1 = m + (L + 1) := by omega
      rw [he1, he3]
      rw [he2] at ih'
      simp only [Nat.add_sub_cancel] at ih' ⊢
      rw [mul_add, ih', hchR, pow_succ]
      ring

private lemma binom_identity (m L : ℕ) (hm : 1 ≤ m) (hL : 1 ≤ L) (u : ℝ) :
    (1 - u) ^ m * binomSum m L u = 1 - u ^ L * binomRem m L u := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      clear hL ih hm
      simp only [pow_one, binomSum, binomRem, Finset.range_one, Finset.sum_singleton,
        Nat.sub_self, zero_add, Nat.choose_self, Nat.cast_one, one_mul, pow_zero, mul_one]
      induction L with
      | zero => simp
      | succ L ihL => rw [Finset.sum_range_succ, mul_add, ihL, pow_succ]; ring
    | succ m =>
      have hm1 : 1 ≤ m + 1 := by omega
      have ih' := ih hm1
      rw [pow_succ, mul_assoc, one_sub_mul_binomSum (m + 1) L hm1 hL u, mul_sub, ih']
      simp only [binomRem, Finset.sum_range_succ]
      ring

private lemma hockey_stick (m L : ℕ) (hL : 1 ≤ L) :
    ∑ k ∈ Finset.range m, Nat.choose (k + L - 1) (L - 1) = Nat.choose (m + L - 1) L := by
  cases L with
  | zero => omega
  | succ L =>
    simp only [Nat.add_sub_cancel]
    induction m with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, zero_add]
      exact (Nat.choose_eq_zero_of_lt (by omega)).symm
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      have h1 : m + 1 + (L + 1) - 1 = (m + L) + 1 := by omega
      have h2 : m + (L + 1) - 1 = m + L := by omega
      rw [h1, h2, Nat.choose_succ_succ]
      ring

private lemma binomSum_odd_diff (m T : ℕ) (hm : 1 ≤ m) (u : ℝ) :
    binomSum m (2 * T + 1) (-u) - binomSum m (2 * T + 1) u =
      -2 * ∑ s ∈ Finset.range T,
        ((Nat.choose (m + 2 * s) (m - 1) : ℕ) : ℝ) * u ^ (2 * s + 1) := by
  induction T with
  | zero => simp [binomSum]
  | succ T ih =>
    simp only [binomSum] at ih ⊢
    have hsplit : ∀ f : ℕ → ℝ,
        ∑ i ∈ Finset.range (2 * (T + 1) + 1), f i =
          (∑ i ∈ Finset.range (2 * T + 1), f i) + f (2 * T + 1) + f (2 * T + 2) := by
      intro f
      rw [show 2 * (T + 1) + 1 = (2 * T + 1) + 2 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ]
    rw [hsplit, hsplit]
    conv_rhs => rw [Finset.sum_range_succ]
    have heven : (-u) ^ (2 * T + 2) = u ^ (2 * T + 2) := by
      rw [show 2 * T + 2 = 2 * (T + 1) by omega, pow_mul, neg_sq, ← pow_mul]
    have hodd : (-u) ^ (2 * T + 1) = -u ^ (2 * T + 1) := by
      rw [pow_succ, show 2 * T = 2 * T by rfl, pow_mul, neg_sq, ← pow_mul]; ring
    have hch : Nat.choose (m - 1 + (2 * T + 1)) (2 * T + 1) = Nat.choose (m + 2 * T) (m - 1) := by
      rw [show m - 1 + (2 * T + 1) = m + 2 * T by omega]
      have hsym := Nat.choose_symm_add (a := m - 1) (b := 2 * T + 1)
      rw [show m - 1 + (2 * T + 1) = m + 2 * T by omega] at hsym
      exact hsym.symm
    rw [heven, hodd, hch]
    linarith

private lemma inv_pow_diff_bound (m T : ℕ) (hm : 1 ≤ m) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    |((1 + u)⁻¹ ^ m - (1 - u)⁻¹ ^ m) +
      2 * ∑ s ∈ Finset.range T, ((Nat.choose (m + 2 * s) (m - 1) : ℕ) : ℝ) * u ^ (2 * s + 1)| ≤
      2 * ((Nat.choose (m + 2 * T) (2 * T + 1) : ℕ) : ℝ) * u ^ (2 * T + 1) / (1 - u) ^ m := by
  set L := 2 * T + 1
  have hL : 1 ≤ L := by omega
  have h1m : 0 < 1 - u := by linarith
  have h1p : 0 < 1 + u := by linarith
  have hid1 := binom_identity m L hm hL u
  have hid2 := binom_identity m L hm hL (-u)
  have hneg : 1 - (-u) = 1 + u := by ring
  rw [hneg] at hid2
  have hdiff1 : (1 - u)⁻¹ ^ m - binomSum m L u = u ^ L * binomRem m L u / (1 - u) ^ m := by
    have hpos : (1 - u) ^ m ≠ 0 := (pow_pos h1m m).ne'
    rw [inv_pow, eq_div_iff hpos, sub_mul, inv_mul_cancel₀ hpos, mul_comm (binomSum m L u), hid1]
    ring
  have hdiff2 : (1 + u)⁻¹ ^ m - binomSum m L (-u) = (-u) ^ L * binomRem m L (-u) / (1 + u) ^ m := by
    have hpos : (1 + u) ^ m ≠ 0 := (pow_pos h1p m).ne'
    rw [inv_pow, eq_div_iff hpos, sub_mul, inv_mul_cancel₀ hpos, mul_comm (binomSum m L (-u)), hid2]
    ring
  have hrem1 : |binomRem m L u| ≤ ((Nat.choose (m + L - 1) L : ℕ) : ℝ) := by
    rw [abs_of_nonneg]
    · calc binomRem m L u
          ≤ ∑ k ∈ Finset.range m, ((Nat.choose (k + L - 1) (L - 1) : ℕ) : ℝ) := by
            apply Finset.sum_le_sum
            intro k _
            have hpow : (1 - u) ^ k ≤ 1 := pow_le_one₀ h1m.le (by linarith)
            have hnn : (0 : ℝ) ≤ ((Nat.choose (k + L - 1) (L - 1) : ℕ) : ℝ) := Nat.cast_nonneg _
            nlinarith
        _ = ((∑ k ∈ Finset.range m, Nat.choose (k + L - 1) (L - 1) : ℕ) : ℝ) := by
            push_cast; rfl
        _ = ((Nat.choose (m + L - 1) L : ℕ) : ℝ) := by rw [hockey_stick m L hL]
    · apply Finset.sum_nonneg
      intro k _
      exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg h1m.le k)
  have hrem2 : |binomRem m L (-u)| / (1 + u) ^ m ≤ ((Nat.choose (m + L - 1) L : ℕ) : ℝ) := by
    have hpos : 0 < (1 + u) ^ m := pow_pos h1p m
    rw [div_le_iff₀ hpos, abs_of_nonneg]
    · calc binomRem m L (-u)
          = ∑ k ∈ Finset.range m, ((Nat.choose (k + L - 1) (L - 1) : ℕ) : ℝ) * (1 + u) ^ k := by
            simp only [binomRem, hneg]
        _ ≤ ∑ k ∈ Finset.range m, ((Nat.choose (k + L - 1) (L - 1) : ℕ) : ℝ) * (1 + u) ^ m := by
            apply Finset.sum_le_sum
            intro k hk
            have hklt : k ≤ m := (Finset.mem_range.mp hk).le
            have hpow : (1 + u) ^ k ≤ (1 + u) ^ m := pow_le_pow_right₀ (by linarith) hklt
            exact mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
        _ = ((∑ k ∈ Finset.range m, Nat.choose (k + L - 1) (L - 1) : ℕ) : ℝ) * (1 + u) ^ m := by
            rw [← Finset.sum_mul]; push_cast; rfl
        _ = ((Nat.choose (m + L - 1) L : ℕ) : ℝ) * (1 + u) ^ m := by rw [hockey_stick m L hL]
    · apply Finset.sum_nonneg
      intro k _
      simp only [hneg]
      exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg h1p.le k)
  have hcomb : ((1 + u)⁻¹ ^ m - (1 - u)⁻¹ ^ m) +
      2 * ∑ s ∈ Finset.range T, ((Nat.choose (m + 2 * s) (m - 1) : ℕ) : ℝ) * u ^ (2 * s + 1) =
      ((1 + u)⁻¹ ^ m - binomSum m L (-u)) - ((1 - u)⁻¹ ^ m - binomSum m L u) := by
    have hodd := binomSum_odd_diff m T hm u
    dsimp only [L]
    linarith
  rw [hcomb, hdiff1, hdiff2]
  have hch_eq : m + L - 1 = m + 2 * T := by omega
  have hb1 : |u ^ L * binomRem m L u / (1 - u) ^ m| ≤
      ((Nat.choose (m + 2 * T) L : ℕ) : ℝ) * u ^ L / (1 - u) ^ m := by
    rw [abs_div, abs_mul, abs_of_nonneg (pow_nonneg hu0 L), abs_of_pos (pow_pos h1m m)]
    rw [← hch_eq]
    have := mul_le_mul_of_nonneg_left hrem1 (pow_nonneg hu0 L)
    rw [mul_comm (u ^ L) ((Nat.choose (m + L - 1) L : ℕ) : ℝ)] at this
    exact div_le_div_of_nonneg_right this (pow_pos h1m m).le
  have hb2 : |(-u) ^ L * binomRem m L (-u) / (1 + u) ^ m| ≤
      ((Nat.choose (m + 2 * T) L : ℕ) : ℝ) * u ^ L / (1 - u) ^ m := by
    rw [abs_div, abs_mul, abs_pow, abs_neg, abs_of_nonneg hu0, abs_of_pos (pow_pos h1p m),
      mul_div_assoc]
    have hstep1 : u ^ L * (|binomRem m L (-u)| / (1 + u) ^ m) ≤
        ((Nat.choose (m + 2 * T) L : ℕ) : ℝ) * u ^ L := by
      rw [← hch_eq, mul_comm _ (u ^ L)]
      exact mul_le_mul_of_nonneg_left hrem2 (pow_nonneg hu0 L)
    have hle1 : (1 - u) ^ m ≤ 1 := pow_le_one₀ h1m.le (by linarith)
    have hnn : 0 ≤ ((Nat.choose (m + 2 * T) L : ℕ) : ℝ) * u ^ L :=
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hu0 L)
    have hstep2 : ((Nat.choose (m + 2 * T) L : ℕ) : ℝ) * u ^ L ≤
        ((Nat.choose (m + 2 * T) L : ℕ) : ℝ) * u ^ L / (1 - u) ^ m := by
      rw [le_div_iff₀ (pow_pos h1m m)]
      nlinarith
    exact hstep1.trans hstep2
  have htri := abs_sub ((-u) ^ L * binomRem m L (-u) / (1 + u) ^ m)
    (u ^ L * binomRem m L u / (1 - u) ^ m)
  have h2 : 2 * ((Nat.choose (m + 2 * T) L : ℕ) : ℝ) * u ^ L / (1 - u) ^ m =
      ((Nat.choose (m + 2 * T) L : ℕ) : ℝ) * u ^ L / (1 - u) ^ m +
      ((Nat.choose (m + 2 * T) L : ℕ) : ℝ) * u ^ L / (1 - u) ^ m := by ring
  linarith

/-! ### Part 3: Midpoint Euler-Maclaurin cancellation and tail bound at `N = 512, K = 34` -/

private def emCancelCheck : Bool :=
  (List.range 34).all fun i =>
    let r := i + 1
    let lhs : ℚ := (2 : ℚ) / (2 * r + 1 : ℚ)
    let rhs : ℚ := (List.range r).foldl (fun acc j =>
      acc + cRat j * (2 ^ (2 * j + 3) : ℚ) * (Nat.choose (2 * r) (2 * j + 1) : ℚ)) 0
    lhs == rhs

private lemma emCancelCheck_true : emCancelCheck = true := by decide +kernel

private def cTotQ : ℚ :=
  (4 : ℚ) / 71 + (List.range 34).foldl (fun acc j =>
    acc + |cRat j| * (2 ^ (2 * j + 2) : ℚ) * 4 * (Nat.choose 70 (2 * (34 - j) + 1) : ℚ)) 0

private lemma cTot_tail_le :
    cTotQ / (140 * (1024 ^ 70 : ℚ)) ≤ (1 : ℚ) / (S : ℚ) := by decide +kernel

private lemma foldl_add_eq_sum {α : Type*} [AddCommMonoid α] (f : ℕ → α) :
    ∀ n (init : α), (List.range n).foldl (fun acc j => acc + f j) init =
      init + ∑ j ∈ Finset.range n, f j := by
  intro n
  induction n with
  | zero => intro init; simp
  | succ n ih =>
    intro init
    rw [List.range_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil,
      Finset.sum_range_succ, add_assoc]

private lemma cTotQ_eq_sum :
    cTotQ = (4 : ℚ) / 71 + ∑ j ∈ Finset.range 34,
      |cRat j| * (2 ^ (2 * j + 2) : ℚ) * 4 * (Nat.choose 70 (2 * (34 - j) + 1) : ℚ) :=
  congrArg ((4 : ℚ) / 71 + ·)
    ((foldl_add_eq_sum (fun j => |cRat j| * (2 ^ (2 * j + 2) : ℚ) * 4 *
      (Nat.choose 70 (2 * (34 - j) + 1) : ℚ)) 34 0).trans (zero_add _))

private lemma em_cancel (r : ℕ) (hr1 : 1 ≤ r) (hr34 : r ≤ 34) :
    (2 : ℝ) / (2 * r + 1 : ℝ) =
      ∑ j ∈ Finset.range r, (cRat j : ℝ) * (2 : ℝ) ^ (2 * j + 3) *
        ((Nat.choose (2 * r) (2 * j + 1) : ℕ) : ℝ) := by
  have hmem : r - 1 ∈ List.range 34 := List.mem_range.mpr (by omega)
  have hchk := (List.all_eq_true.mp emCancelCheck_true) (r - 1) hmem
  dsimp only at hchk
  have hreq : r - 1 + 1 = r := by omega
  rw [hreq, beq_iff_eq] at hchk
  rw [foldl_add_eq_sum, zero_add] at hchk
  have hR := congrArg (fun q : ℚ => (q : ℝ)) hchk
  push_cast at hR
  exact hR

private noncomputable def S_EM (n : ℕ) : ℝ :=
  (harmonic n : ℝ) - Real.log ((n : ℝ) + 1 / 2) -
    ∑ j ∈ Finset.range 34, (cRat j : ℝ) / ((n : ℝ) + 1 / 2) ^ (2 * j + 2)

private lemma tendsto_S_EM : Tendsto S_EM atTop (𝓝 Real.eulerMascheroniConstant) := by
  have h1 : Tendsto (fun n : ℕ => (harmonic n : ℝ) - Real.log n) atTop
      (𝓝 Real.eulerMascheroniConstant) := Real.tendsto_harmonic_sub_log
  have hlog : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1 / 2) - Real.log n) atTop (𝓝 0) := by
    have hrat : Tendsto (fun n : ℕ => (1 : ℝ) + (1 / 2 : ℝ) * ((n : ℝ)⁻¹)) atTop (𝓝 (1 + 1 / 2 * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop))
    simp only [mul_zero, add_zero] at hrat
    have hlog1 : Tendsto (fun n : ℕ => Real.log (1 + (1 / 2 : ℝ) * (n : ℝ)⁻¹)) atTop (𝓝 (Real.log 1)) :=
      (Real.continuousAt_log one_ne_zero).tendsto.comp hrat
    rw [Real.log_one] at hlog1
    refine hlog1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hpos : (0 : ℝ) < (n : ℝ) + 1 / 2 := by linarith
    rw [← Real.log_div hpos.ne' hnR.ne']
    congr 1
    field_simp [hnR.ne']
  have hsum : Tendsto (fun n : ℕ => ∑ j ∈ Finset.range 34, (cRat j : ℝ) / ((n : ℝ) + 1 / 2) ^ (2 * j + 2))
      atTop (𝓝 0) := by
    have hzero : (0 : ℝ) = ∑ _j ∈ Finset.range 34, (0 : ℝ) := by simp
    rw [hzero]
    apply tendsto_finsetSum
    intro j _
    have hbase : Tendsto (fun n : ℕ => ((n : ℝ) + 1 / 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hpow : Tendsto (fun n : ℕ => (((n : ℝ) + 1 / 2)⁻¹) ^ (2 * j + 2)) atTop (𝓝 (0 ^ (2 * j + 2))) :=
      hbase.pow (2 * j + 2)
    rw [zero_pow (by omega)] at hpow
    have hmul := tendsto_const_nhds (x := (cRat j : ℝ)).mul hpow
    rw [mul_zero] at hmul
    refine hmul.congr fun n => ?_
    rw [inv_pow, ← div_eq_mul_inv]
  have hcomb := (h1.sub hlog).sub hsum
  simp only [sub_zero] at hcomb
  refine hcomb.congr fun n => ?_
  dsimp only [S_EM]
  ring

private lemma cTotQ_cast_eq :
    (cTotQ : ℝ) = (4 : ℝ) / 71 +
      ∑ j ∈ Finset.range 34, |(cRat j : ℝ)| * (2 : ℝ) ^ (2 * j + 2) * 4 *
        ((Nat.choose 70 (2 * (34 - j) + 1) : ℕ) : ℝ) := by
  have hR := congrArg (fun q : ℚ => (q : ℝ)) cTotQ_eq_sum
  simpa only [Rat.cast_add, Rat.cast_div, Rat.cast_sum, Rat.cast_mul, Rat.cast_abs,
    Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat] using hR

private lemma step_S_EM_poly_cancel (u : ℝ) :
    2 * u - 2 * (∑ r ∈ Finset.range 35, u ^ (2 * r + 1) / (2 * r + 1 : ℝ)) +
      ∑ j ∈ Finset.range 34, (cRat j : ℝ) * (2 * u) ^ (2 * j + 2) *
        (2 * ∑ s ∈ Finset.range (34 - j),
          ((Nat.choose (2 * j + 2 + 2 * s) (2 * j + 1) : ℕ) : ℝ) * u ^ (2 * s + 1)) = 0 := by
  have hlog_split :
      2 * u - 2 * (∑ r ∈ Finset.range 35, u ^ (2 * r + 1) / (2 * r + 1 : ℝ)) =
      - ∑ i ∈ Finset.range 34, (2 / (2 * (i + 1) + 1 : ℝ)) * u ^ (2 * (i + 1) + 1) := by
    rw [Finset.sum_range_succ']
    simp only [zero_add, pow_one, Nat.cast_zero, mul_zero, div_one]
    rw [mul_add, Finset.mul_sum]
    have : ∀ i ∈ Finset.range 34,
        2 * (u ^ (2 * (i + 1) + 1) / (2 * ↑(i + 1) + 1 : ℝ)) =
        (2 / (2 * (i + 1) + 1 : ℝ)) * u ^ (2 * (i + 1) + 1) := by
      intro i _; push_cast; ring
    rw [Finset.sum_congr rfl this]
    ring
  have hdouble :
      ∑ j ∈ Finset.range 34, (cRat j : ℝ) * (2 * u) ^ (2 * j + 2) *
        (2 * ∑ s ∈ Finset.range (34 - j),
          ((Nat.choose (2 * j + 2 + 2 * s) (2 * j + 1) : ℕ) : ℝ) * u ^ (2 * s + 1)) =
      ∑ i ∈ Finset.range 34,
        (∑ j ∈ Finset.range (i + 1), (cRat j : ℝ) * (2 : ℝ) ^ (2 * j + 3) *
          ((Nat.choose (2 * (i + 1)) (2 * j + 1) : ℕ) : ℝ)) * u ^ (2 * (i + 1) + 1) := by
    have hlhs :
        ∑ j ∈ Finset.range 34, (cRat j : ℝ) * (2 * u) ^ (2 * j + 2) *
          (2 * ∑ s ∈ Finset.range (34 - j),
            ((Nat.choose (2 * j + 2 + 2 * s) (2 * j + 1) : ℕ) : ℝ) * u ^ (2 * s + 1)) =
        ∑ j ∈ Finset.range 34, ∑ i ∈ Finset.Ico j 34,
          (cRat j : ℝ) * (2 : ℝ) ^ (2 * j + 3) *
            ((Nat.choose (2 * (i + 1)) (2 * j + 1) : ℕ) : ℝ) * u ^ (2 * (i + 1) + 1) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hj34 : j < 34 := Finset.mem_range.mp hj
      rw [mul_left_comm, ← mul_assoc, Finset.mul_sum]
      refine Finset.sum_bij (fun s _ => j + s) ?_ ?_ ?_ ?_
      · intro s hs; rw [Finset.mem_range] at hs; rw [Finset.mem_Ico]; omega
      · intro s1 _ s2 _ h; omega
      · intro i hi; rw [Finset.mem_Ico] at hi; exact ⟨i - j, Finset.mem_range.mpr (by omega), by omega⟩
      · intro s hs
        rw [Finset.mem_range] at hs
        have hch : 2 * j + 2 + 2 * s = 2 * (j + s + 1) := by omega
        have hexp : 2 * j + 2 + (2 * s + 1) = 2 * (j + s + 1) + 1 := by omega
        rw [hch, mul_pow, show (2 : ℝ) ^ (2 * j + 3) = 2 * (2 : ℝ) ^ (2 * j + 2) by
          rw [pow_succ, mul_comm]]
        rw [← hexp, pow_add]
        ring
    rw [hlhs]
    have hswap :
        ∑ j ∈ Finset.range 34, ∑ i ∈ Finset.Ico j 34,
          (cRat j : ℝ) * (2 : ℝ) ^ (2 * j + 3) *
            ((Nat.choose (2 * (i + 1)) (2 * j + 1) : ℕ) : ℝ) * u ^ (2 * (i + 1) + 1) =
        ∑ i ∈ Finset.range 34, ∑ j ∈ Finset.range (i + 1),
          (cRat j : ℝ) * (2 : ℝ) ^ (2 * j + 3) *
            ((Nat.choose (2 * (i + 1)) (2 * j + 1) : ℕ) : ℝ) * u ^ (2 * (i + 1) + 1) := by
      have h1 : ∀ j ∈ Finset.range 34,
          ∑ i ∈ Finset.Ico j 34,
            (cRat j : ℝ) * (2 : ℝ) ^ (2 * j + 3) *
              ((Nat.choose (2 * (i + 1)) (2 * j + 1) : ℕ) : ℝ) * u ^ (2 * (i + 1) + 1) =
          ∑ i ∈ Finset.range 34, if j ≤ i then
            (cRat j : ℝ) * (2 : ℝ) ^ (2 * j + 3) *
              ((Nat.choose (2 * (i + 1)) (2 * j + 1) : ℕ) : ℝ) * u ^ (2 * (i + 1) + 1) else 0 := by
        intro j _
        rw [← Finset.sum_filter]
        congr 1; ext i; simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]; exact and_comm
      have h2 : ∀ i ∈ Finset.range 34,
          ∑ j ∈ Finset.range (i + 1),
            (cRat j : ℝ) * (2 : ℝ) ^ (2 * j + 3) *
              ((Nat.choose (2 * (i + 1)) (2 * j + 1) : ℕ) : ℝ) * u ^ (2 * (i + 1) + 1) =
          ∑ j ∈ Finset.range 34, if j ≤ i then
            (cRat j : ℝ) * (2 : ℝ) ^ (2 * j + 3) *
              ((Nat.choose (2 * (i + 1)) (2 * j + 1) : ℕ) : ℝ) * u ^ (2 * (i + 1) + 1) else 0 := by
        intro i hi
        have hi34 : i < 34 := Finset.mem_range.mp hi
        rw [← Finset.sum_filter]
        congr 1; ext j; simp [Finset.mem_range]; omega
      rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.sum_congr rfl (fun i hi => (h2 i hi).symm)]
    rw [hswap]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_mul]
  rw [hlog_split, hdouble]
  have hterm_eq : ∀ i ∈ Finset.range 34,
      (∑ j ∈ Finset.range (i + 1), (cRat j : ℝ) * (2 : ℝ) ^ (2 * j + 3) *
        ((Nat.choose (2 * (i + 1)) (2 * j + 1) : ℕ) : ℝ)) * u ^ (2 * (i + 1) + 1) =
      (2 / (2 * (i + 1) + 1 : ℝ)) * u ^ (2 * (i + 1) + 1) := by
    intro i hi
    have hi34 : i < 34 := Finset.mem_range.mp hi
    have hcan := em_cancel (i + 1) (by omega) (by omega)
    push_cast at hcan ⊢
    rw [← hcan]
  rw [Finset.sum_congr rfl hterm_eq, neg_add_cancel]

private lemma step_S_EM_bound (k : ℕ) (hk : 512 ≤ k) :
    |S_EM (k + 1) - S_EM k| ≤ (cTotQ : ℝ) * (1 / (2 * (k : ℝ) + 2)) ^ 71 := by
  set u : ℝ := 1 / (2 * (k : ℝ) + 2)
  have hkR : (512 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hu0 : 0 < u := by positivity
  have hu_le : u ≤ 1 / 1026 := by
    dsimp only [u]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hu1 : u < 1 := by linarith
  have h1mu2 : (1 : ℝ) / 2 ≤ 1 - u ^ 2 := by nlinarith
  have hstep_eq : S_EM (k + 1) - S_EM k =
      2 * u - Real.log ((1 + u) / (1 - u)) -
        ∑ j ∈ Finset.range 34, (cRat j : ℝ) * (2 * u) ^ (2 * j + 2) *
          ((1 + u)⁻¹ ^ (2 * j + 2) - (1 - u)⁻¹ ^ (2 * j + 2)) := by
    dsimp only [S_EM]
    rw [harmonic_succ]
    push_cast
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by linarith
    have hk12 : (0 : ℝ) < (k : ℝ) + 1 / 2 := by linarith
    have hk32 : (0 : ℝ) < (k : ℝ) + 3 / 2 := by linarith
    have hinv_eq : ((k : ℝ) + 1)⁻¹ = 2 * u := by
      dsimp only [u]; field_simp [hk1.ne']
    have hlog_eq : Real.log ((k : ℝ) + 1 + 1 / 2) - Real.log ((k : ℝ) + 1 / 2) =
        Real.log ((1 + u) / (1 - u)) := by
      rw [← Real.log_div (by linarith) hk12.ne']
      congr 1
      rw [div_eq_div_iff hk12.ne' (by linarith : 1 - u ≠ 0)]
      dsimp only [u]
      field_simp [(by linarith : 2 * (k : ℝ) + 2 ≠ 0)]
      ring
    have hsum_eq :
        (∑ j ∈ Finset.range 34, (cRat j : ℝ) / ((k : ℝ) + 1 + 1 / 2) ^ (2 * j + 2)) -
        (∑ j ∈ Finset.range 34, (cRat j : ℝ) / ((k : ℝ) + 1 / 2) ^ (2 * j + 2)) =
        ∑ j ∈ Finset.range 34, (cRat j : ℝ) * (2 * u) ^ (2 * j + 2) *
          ((1 + u)⁻¹ ^ (2 * j + 2) - (1 - u)⁻¹ ^ (2 * j + 2)) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      have ha : ((k : ℝ) + 1 + 1 / 2)⁻¹ = (2 * u) * (1 + u)⁻¹ := by
        rw [← div_eq_mul_inv, eq_div_iff (by linarith : 1 + u ≠ 0)]
        dsimp only [u]
        field_simp [(by linarith : 2 * (k : ℝ) + 2 ≠ 0), (by linarith : (k : ℝ) + 1 + 1 / 2 ≠ 0)]
      have hb : ((k : ℝ) + 1 / 2)⁻¹ = (2 * u) * (1 - u)⁻¹ := by
        rw [← div_eq_mul_inv, eq_div_iff (by linarith : 1 - u ≠ 0)]
        dsimp only [u]
        field_simp [(by linarith : 2 * (k : ℝ) + 2 ≠ 0), hk12.ne']
        ring
      rw [div_eq_mul_inv (cRat j : ℝ), div_eq_mul_inv (cRat j : ℝ), ← inv_pow, ← inv_pow, ha, hb, mul_pow, mul_pow]
      ring
    rw [one_div, hinv_eq]
    linarith [hlog_eq, hsum_eq]
  rw [hstep_eq]
  -- Decompose log and each binomial term into polynomial part (which cancels identically!) + remainder
  have hlog_b := log_ratio_bounds 35 hu0.le hu1
  set Rlog : ℝ := Real.log ((1 + u) / (1 - u)) -
    2 * ∑ r ∈ Finset.range 35, u ^ (2 * r + 1) / (2 * r + 1 : ℝ)
  have hRlog_abs : |Rlog| ≤ ((4 : ℝ) / 71) * u ^ 71 := by
    have h0 : 0 ≤ Rlog := by dsimp only [Rlog]; linarith [hlog_b.1]
    rw [abs_of_nonneg h0]
    have hupper : Rlog ≤ 2 * u ^ 71 / (71 * (1 - u ^ 2)) := by
      dsimp only [Rlog]
      have h2 := hlog_b.2
      norm_num at h2
      linarith
    have hden : (71 : ℝ) / 2 ≤ 71 * (1 - u ^ 2) := by linarith
    have hpos : (0 : ℝ) < 71 / 2 := by norm_num
    have hstep : 2 * u ^ 71 / (71 * (1 - u ^ 2)) ≤ 2 * u ^ 71 / (71 / 2) :=
      div_le_div_of_nonneg_left (by positivity) hpos hden
    linarith
  set Pj : ℕ → ℝ := fun j =>
    2 * ∑ s ∈ Finset.range (34 - j),
      ((Nat.choose (2 * j + 2 + 2 * s) (2 * j + 1) : ℕ) : ℝ) * u ^ (2 * s + 1)
  set Ej : ℕ → ℝ := fun j =>
    ((1 + u)⁻¹ ^ (2 * j + 2) - (1 - u)⁻¹ ^ (2 * j + 2)) + Pj j
  have hpoly_zero :
      2 * u - 2 * (∑ r ∈ Finset.range 35, u ^ (2 * r + 1) / (2 * r + 1 : ℝ)) +
        ∑ j ∈ Finset.range 34, (cRat j : ℝ) * (2 * u) ^ (2 * j + 2) * Pj j = 0 :=
    step_S_EM_poly_cancel u
  have hrewrite :
      2 * u - Real.log ((1 + u) / (1 - u)) -
        ∑ j ∈ Finset.range 34, (cRat j : ℝ) * (2 * u) ^ (2 * j + 2) *
          ((1 + u)⁻¹ ^ (2 * j + 2) - (1 - u)⁻¹ ^ (2 * j + 2)) =
      -Rlog - ∑ j ∈ Finset.range 34, (cRat j : ℝ) * (2 * u) ^ (2 * j + 2) * Ej j := by
    have hEsum :
        ∑ j ∈ Finset.range 34, (cRat j : ℝ) * (2 * u) ^ (2 * j + 2) * Ej j =
        (∑ j ∈ Finset.range 34, (cRat j : ℝ) * (2 * u) ^ (2 * j + 2) *
          ((1 + u)⁻¹ ^ (2 * j + 2) - (1 - u)⁻¹ ^ (2 * j + 2))) +
        (∑ j ∈ Finset.range 34, (cRat j : ℝ) * (2 * u) ^ (2 * j + 2) * Pj j) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _; dsimp only [Ej]; ring
    dsimp only [Rlog]
    linarith [hpoly_zero, hEsum]
  rw [hrewrite]
  have h1mu_pow : ∀ j ∈ Finset.range 34, (1 : ℝ) / 2 ≤ (1 - u) ^ (2 * j + 2) := by
    intro j hj
    have hj34 : j < 34 := Finset.mem_range.mp hj
    have hbern := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -u) (2 * j + 2)
    have h2j : ((2 * j + 2 : ℕ) : ℝ) ≤ 68 := by exact_mod_cast (show 2 * j + 2 ≤ 68 by omega)
    have hstep : 1 - ((2 * j + 2 : ℕ) : ℝ) * u ≥ 1 / 2 := by nlinarith
    have hneg_eq : 1 + -u = 1 - u := by ring
    rw [hneg_eq] at hbern
    linarith
  have hsum_bound :
      |∑ j ∈ Finset.range 34, (cRat j : ℝ) * (2 * u) ^ (2 * j + 2) * Ej j| ≤
      (∑ j ∈ Finset.range 34,
        |(cRat j : ℝ)| * (2 : ℝ) ^ (2 * j + 2) * 4 *
          ((Nat.choose 70 (2 * (34 - j) + 1) : ℕ) : ℝ)) * u ^ 71 := by
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    have hj34 : j < 34 := Finset.mem_range.mp hj
    have hEj := inv_pow_diff_bound (2 * j + 2) (34 - j) (by omega) hu0.le hu1
    have hch70 : 2 * j + 2 + 2 * (34 - j) = 70 := by omega
    rw [hch70] at hEj
    have hden_ge : (1 : ℝ) / 2 ≤ (1 - u) ^ (2 * j + 2) := h1mu_pow j hj
    have hEj2 : |Ej j| ≤ 4 * ((Nat.choose 70 (2 * (34 - j) + 1) : ℕ) : ℝ) * u ^ (2 * (34 - j) + 1) := by
      have hnum_nn : 0 ≤ 2 * ((Nat.choose 70 (2 * (34 - j) + 1) : ℕ) : ℝ) * u ^ (2 * (34 - j) + 1) :=
        mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (pow_nonneg hu0.le _)
      have hdiv : 2 * ((Nat.choose 70 (2 * (34 - j) + 1) : ℕ) : ℝ) * u ^ (2 * (34 - j) + 1) /
          (1 - u) ^ (2 * j + 2) ≤
          2 * ((Nat.choose 70 (2 * (34 - j) + 1) : ℕ) : ℝ) * u ^ (2 * (34 - j) + 1) / (1 / 2) :=
        div_le_div_of_nonneg_left hnum_nn (by norm_num) hden_ge
      have hsimp : 2 * ((Nat.choose 70 (2 * (34 - j) + 1) : ℕ) : ℝ) * u ^ (2 * (34 - j) + 1) / (1 / 2) =
          4 * ((Nat.choose 70 (2 * (34 - j) + 1) : ℕ) : ℝ) * u ^ (2 * (34 - j) + 1) := by ring
      exact hEj.trans (hdiv.trans hsimp.le)
    rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (by positivity : (0 : ℝ) ≤ 2 * u) _)]
    have hmul_le := mul_le_mul_of_nonneg_left hEj2
      (mul_nonneg (abs_nonneg (cRat j : ℝ)) (pow_nonneg (by positivity : (0 : ℝ) ≤ 2 * u) (2 * j + 2)))
    refine hmul_le.trans (le_of_eq ?_)
    have hexp71 : 2 * j + 2 + (2 * (34 - j) + 1) = 71 := by omega
    rw [mul_pow, ← hexp71, pow_add]
    ring
  rw [cTotQ_cast_eq, add_mul]
  have htri := abs_sub (-Rlog) (∑ j ∈ Finset.range 34, (cRat j : ℝ) * (2 * u) ^ (2 * j + 2) * Ej j)
  rw [abs_neg] at htri
  linarith

private lemma inv_pow_telescope (k : ℕ) (hk : 1 ≤ k) :
    (1 / (2 * (k : ℝ) + 2)) ^ 71 ≤
      ((1 / (2 * (k : ℝ))) ^ 70 - (1 / (2 * (k : ℝ) + 2)) ^ 70) / 140 := by
  have ha : (0 : ℝ) < 2 * (k : ℝ) := by positivity
  have hb : 2 * (k : ℝ) < 2 * (k : ℝ) + 2 := by linarith
  let f : ℝ → ℝ := fun x => -(x⁻¹ ^ 70)
  have hfd : ∀ x ∈ Set.Icc (2 * (k : ℝ)) (2 * (k : ℝ) + 2),
      HasDerivAt f (70 * x⁻¹ ^ 71) x := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le ha hx.1
    have h1 := (hasDerivAt_inv hx0.ne').pow 70
    have h2 := h1.neg
    refine h2.congr_deriv ?_
    have hsq : (x ^ 2)⁻¹ = x⁻¹ ^ 2 := (inv_pow x 2).symm
    rw [hsq]
    norm_num
    ring
  obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope f hb
    (fun x hx => (hfd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hfd x (Set.Ioo_subset_Icc_self hx)).differentiableAt.differentiableWithinAt)
  rw [(hfd ξ (Set.Ioo_subset_Icc_self hξ)).deriv] at hslope
  have hξpos : 0 < ξ := lt_trans ha hξ.1
  have hinv_le : (2 * (k : ℝ) + 2)⁻¹ ≤ ξ⁻¹ := inv_anti₀ hξpos hξ.2.le
  have hpow_le : (2 * (k : ℝ) + 2)⁻¹ ^ 71 ≤ ξ⁻¹ ^ 71 :=
    pow_le_pow_left₀ (by positivity) hinv_le 71
  have hdiff : f (2 * (k : ℝ) + 2) - f (2 * (k : ℝ)) =
      (1 / (2 * (k : ℝ))) ^ 70 - (1 / (2 * (k : ℝ) + 2)) ^ 70 := by
    simp only [f, one_div]; ring
  have hsub2 : (2 * (k : ℝ) + 2) - 2 * (k : ℝ) = 2 := by ring
  rw [hdiff, hsub2] at hslope
  simp only [one_div]
  linarith

private lemma gamma_EM_err : |Real.eulerMascheroniConstant - S_EM 512| ≤ (1 : ℝ) / (S : ℝ) := by
  have hfin : ∀ M : ℕ, |S_EM (512 + M) - S_EM 512| ≤ (1 : ℝ) / (S : ℝ) := by
    intro M
    have htele : S_EM (512 + M) - S_EM 512 =
        ∑ i ∈ Finset.range M, (S_EM (512 + i + 1) - S_EM (512 + i)) := by
      induction M with
      | zero => simp
      | succ M ih =>
        rw [Finset.sum_range_succ, ← ih, show 512 + (M + 1) = 512 + M + 1 by omega]
        ring
    rw [htele]
    have hsum1 : |∑ i ∈ Finset.range M, (S_EM (512 + i + 1) - S_EM (512 + i))| ≤
        (cTotQ : ℝ) * ∑ i ∈ Finset.range M, (1 / (2 * ((512 + i : ℕ) : ℝ) + 2)) ^ 71 := by
      rw [Finset.mul_sum]
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ => step_S_EM_bound (512 + i) (by omega))
    have hsum2 : ∑ i ∈ Finset.range M, (1 / (2 * ((512 + i : ℕ) : ℝ) + 2)) ^ 71 ≤
        ((1 / (1024 : ℝ)) ^ 70) / 140 := by
      have hle : ∑ i ∈ Finset.range M, (1 / (2 * ((512 + i : ℕ) : ℝ) + 2)) ^ 71 ≤
          ∑ i ∈ Finset.range M,
            (((1 / (2 * ((512 + i : ℕ) : ℝ))) ^ 70 - (1 / (2 * ((512 + i : ℕ) : ℝ) + 2)) ^ 70) / 140) :=
        Finset.sum_le_sum fun i _ => inv_pow_telescope (512 + i) (by omega)
      have htel2 : ∀ N : ℕ,
          ∑ i ∈ Finset.range N,
            (((1 / (2 * ((512 + i : ℕ) : ℝ))) ^ 70 - (1 / (2 * ((512 + i : ℕ) : ℝ) + 2)) ^ 70) / 140) =
          ((1 / (1024 : ℝ)) ^ 70 - (1 / (2 * ((512 + N : ℕ) : ℝ))) ^ 70) / 140 := by
        intro N
        induction N with
        | zero => simp; norm_num
        | succ N ihN =>
          rw [Finset.sum_range_succ, ihN]
          push_cast
          have h1 : 2 * ((512 : ℝ) + N) + 2 = 2 * ((512 : ℝ) + (N + 1)) := by ring
          rw [h1]
          ring
      rw [htel2 M] at hle
      have hpos : (0 : ℝ) ≤ (1 / (2 * ((512 + M : ℕ) : ℝ))) ^ 70 := by positivity
      linarith
    have hcTot_nn : (0 : ℝ) ≤ (cTotQ : ℝ) := by
      have hq : (0 : ℚ) ≤ cTotQ := by decide +kernel
      have hR := (Rat.cast_le (K := ℝ)).mpr hq
      simpa only [Rat.cast_zero] using hR
    have hbound1 : (cTotQ : ℝ) * ((1 / (1024 : ℝ)) ^ 70 / 140) ≤ (1 : ℝ) / (S : ℝ) := by
      have hq : (cTotQ : ℝ) / (140 * (1024 : ℝ) ^ 70) ≤ (1 : ℝ) / (S : ℝ) := by
        have hR := (Rat.cast_le (K := ℝ)).mpr cTot_tail_le
        push_cast at hR
        exact hR
      have heq : (cTotQ : ℝ) * ((1 / (1024 : ℝ)) ^ 70 / 140) =
          (cTotQ : ℝ) / (140 * (1024 : ℝ) ^ 70) := by
        rw [one_div_pow]; ring
      rwa [heq]
    exact hsum1.trans ((mul_le_mul_of_nonneg_left hsum2 hcTot_nn).trans hbound1)
  have hadd : Tendsto (fun M : ℕ => 512 + M) atTop atTop := by
    simpa [Nat.add_comm] using tendsto_add_atTop_nat 512
  have htend : Tendsto (fun M : ℕ => |S_EM (512 + M) - S_EM 512|) atTop
      (𝓝 |Real.eulerMascheroniConstant - S_EM 512|) :=
    ((tendsto_S_EM.comp hadd).sub tendsto_const_nhds).abs
  exact le_of_tendsto htend (Eventually.of_forall hfin)

/-! ### Part 4: 145-digit scaled integer enclosures for `log`, `H_512`, `γ`, `exp 1`, `exp (n - γ)` -/

private lemma nat_div_le_div (a b : ℕ) (hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr hb)]
  exact_mod_cast Nat.div_mul_le_self a b

private lemma div_le_nat_div_add_one (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ ((a / b + 1 : ℕ) : ℝ) := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hb)]
  have h1 : a < (a / b + 1) * b := by
    have := Nat.div_add_mod a b
    have := Nat.mod_lt a hb
    nlinarith
  exact_mod_cast h1.le

private def logRatioSumLo (q : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | m + 1, r, qpow =>
    let t := (2 * S) / ((2 * r + 1) * qpow)
    t + logRatioSumLo q m (r + 1) (qpow * (q * q))

private def logRatioSumHi (q : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | m + 1, r, qpow =>
    let t := (2 * S) / ((2 * r + 1) * qpow) + 1
    t + logRatioSumHi q m (r + 1) (qpow * (q * q))

private def logRatioLo (q M : ℕ) : ℕ := logRatioSumLo q M 0 q

private def logRatioHi (q M : ℕ) : ℕ :=
  logRatioSumHi q M 0 q + (2 * S) / ((2 * M + 1) * q ^ (2 * M - 1) * (q * q - 1)) + 1

private lemma logRatioSum_bounds (q : ℕ) (hq : 2 ≤ q) :
    ∀ M r,
      ((logRatioSumLo q M r (q ^ (2 * r + 1)) : ℕ) : ℝ) / (S : ℝ) ≤
        2 * ∑ i ∈ Finset.range M, ((1 / (q : ℝ)) ^ (2 * (r + i) + 1) / (2 * ((r + i : ℕ) : ℝ) + 1)) ∧
      2 * ∑ i ∈ Finset.range M, ((1 / (q : ℝ)) ^ (2 * (r + i) + 1) / (2 * ((r + i : ℕ) : ℝ) + 1)) ≤
        ((logRatioSumHi q M r (q ^ (2 * r + 1)) : ℕ) : ℝ) / (S : ℝ) := by
  intro M
  induction M with
  | zero => intro r; simp [logRatioSumLo, logRatioSumHi]
  | succ M ih =>
    intro r
    have hqpow : q ^ (2 * r + 1) * (q * q) = q ^ (2 * (r + 1) + 1) := by
      have he : 2 * (r + 1) + 1 = 2 * r + 3 := by omega
      rw [he]; ring
    have ih' := ih (r + 1)
    have hSpos : (0 : ℝ) < (S : ℝ) := S_posR
    have hden_pos : 0 < (2 * r + 1) * q ^ (2 * r + 1) := by positivity
    have hterm_eq :
        2 * ((1 / (q : ℝ)) ^ (2 * r + 1) / (2 * (r : ℝ) + 1)) =
        ((2 * S : ℕ) : ℝ) / (((2 * r + 1) * q ^ (2 * r + 1) : ℕ) : ℝ) / (S : ℝ) := by
      push_cast
      rw [one_div_pow]
      field_simp [hSpos.ne', (by positivity : (q : ℝ) ^ (2 * r + 1) ≠ 0),
        (by positivity : (2 * (r : ℝ) + 1) ≠ 0)]
    have hsum_split :
        2 * ∑ i ∈ Finset.range (M + 1), ((1 / (q : ℝ)) ^ (2 * (r + i) + 1) / (2 * ((r + i : ℕ) : ℝ) + 1)) =
        2 * ((1 / (q : ℝ)) ^ (2 * r + 1) / (2 * (r : ℝ) + 1)) +
        2 * ∑ i ∈ Finset.range M, ((1 / (q : ℝ)) ^ (2 * (r + 1 + i) + 1) / (2 * ((r + 1 + i : ℕ) : ℝ) + 1)) := by
      rw [Finset.sum_range_succ', mul_add, add_comm]
      refine congrArg₂ (· + ·) (by simp) (congrArg (2 * ·) (Finset.sum_congr rfl fun i _ => ?_))
      have hi : r + (i + 1) = r + 1 + i := by omega
      rw [hi]
    rw [hsum_split]
    constructor
    · conv_lhs => simp only [logRatioSumLo, hqpow, Nat.cast_add, add_div]
      have h1 : (((2 * S) / ((2 * r + 1) * q ^ (2 * r + 1)) : ℕ) : ℝ) / (S : ℝ) ≤
          2 * ((1 / (q : ℝ)) ^ (2 * r + 1) / (2 * (r : ℝ) + 1)) := by
        rw [hterm_eq]
        exact div_le_div_of_nonneg_right (nat_div_le_div _ _ hden_pos) hSpos.le
      exact add_le_add h1 ih'.1
    · conv_rhs => simp only [logRatioSumHi, hqpow, Nat.cast_add, Nat.cast_one, add_div]
      have h1 : 2 * ((1 / (q : ℝ)) ^ (2 * r + 1) / (2 * (r : ℝ) + 1)) ≤
          ((((2 * S) / ((2 * r + 1) * q ^ (2 * r + 1)) + 1 : ℕ) : ℝ)) / (S : ℝ) := by
        rw [hterm_eq]
        exact div_le_div_of_nonneg_right (div_le_nat_div_add_one _ _ hden_pos) hSpos.le
      have hcast : ((((2 * S) / ((2 * r + 1) * q ^ (2 * r + 1)) + 1 : ℕ) : ℝ)) / (S : ℝ) =
          (((2 * S) / ((2 * r + 1) * q ^ (2 * r + 1)) : ℕ) : ℝ) / (S : ℝ) + 1 / (S : ℝ) := by
        rw [Nat.cast_add, Nat.cast_one, add_div]
      rw [hcast] at h1
      exact add_le_add h1 ih'.2

private lemma logRatio_enclosure (q M : ℕ) (hq : 2 ≤ q) (hM : 1 ≤ M) :
    ((logRatioLo q M : ℕ) : ℝ) / (S : ℝ) ≤ Real.log (((q : ℝ) + 1) / ((q : ℝ) - 1)) ∧
    Real.log (((q : ℝ) + 1) / ((q : ℝ) - 1)) ≤ ((logRatioHi q M : ℕ) : ℝ) / (S : ℝ) := by
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hu0 : (0 : ℝ) ≤ 1 / (q : ℝ) := by positivity
  have hu1 : (1 : ℝ) / (q : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hrat : (1 + 1 / (q : ℝ)) / (1 - 1 / (q : ℝ)) = ((q : ℝ) + 1) / ((q : ℝ) - 1) := by
    field_simp [(by linarith : (q : ℝ) ≠ 0), (by linarith : (q : ℝ) - 1 ≠ 0)]
  have hlb := log_ratio_bounds M hu0 hu1
  rw [hrat] at hlb
  have hsb := logRatioSum_bounds q hq M 0
  simp only [Nat.mul_zero, zero_add, pow_one] at hsb
  constructor
  · exact hsb.1.trans hlb.1
  · have hSpos : (0 : ℝ) < (S : ℝ) := S_posR
    have hrem_den_pos : 0 < (2 * M + 1) * q ^ (2 * M - 1) * (q * q - 1) := by
      have hqq : 0 < q * q - 1 := Nat.sub_pos_of_lt (by nlinarith)
      positivity
    have hrem_eq :
        2 * (1 / (q : ℝ)) ^ (2 * M + 1) / ((2 * M + 1 : ℝ) * (1 - (1 / (q : ℝ)) ^ 2)) =
        ((2 * S : ℕ) : ℝ) / (((2 * M + 1) * q ^ (2 * M - 1) * (q * q - 1) : ℕ) : ℝ) / (S : ℝ) := by
      have hq2m : (q : ℝ) ^ (2 * M + 1) = (q : ℝ) ^ (2 * M - 1) * (q : ℝ) ^ 2 := by
        rw [← pow_add, show 2 * M - 1 + 2 = 2 * M + 1 by omega]
      have hsub_cast : ((q * q - 1 : ℕ) : ℝ) = (q : ℝ) ^ 2 - 1 := by
        rw [Nat.cast_sub (by nlinarith : 1 ≤ q * q), Nat.cast_mul, sq, Nat.cast_one]
      push_cast [hsub_cast]
      rw [one_div_pow, one_div_pow, hq2m]
      have hne1 : (q : ℝ) ^ (2 * M - 1) ≠ 0 := by positivity
      have hne2 : (q : ℝ) ^ 2 ≠ 0 := by positivity
      have hne3 : (q : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
      have hne4 : (2 * (M : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hSpos.ne', hne1, hne2, hne3, hne4]
    have hrem_le :
        2 * (1 / (q : ℝ)) ^ (2 * M + 1) / ((2 * M + 1 : ℝ) * (1 - (1 / (q : ℝ)) ^ 2)) ≤
        (((2 * S) / ((2 * M + 1) * q ^ (2 * M - 1) * (q * q - 1)) + 1 : ℕ) : ℝ) / (S : ℝ) := by
      rw [hrem_eq]
      exact div_le_div_of_nonneg_right (div_le_nat_div_add_one _ _ hrem_den_pos) hSpos.le
    have hhi : ((logRatioHi q M : ℕ) : ℝ) / (S : ℝ) =
        ((logRatioSumHi q M 0 q : ℕ) : ℝ) / (S : ℝ) +
        (((2 * S) / ((2 * M + 1) * q ^ (2 * M - 1) * (q * q - 1)) + 1 : ℕ) : ℝ) / (S : ℝ) := by
      unfold logRatioHi
      push_cast; ring
    rw [hhi]
    exact hlb.2.trans (add_le_add hsb.2 hrem_le)

/-! ### Harmonic `H_512` and Euler-Maclaurin correction sum at `N = 512` -/

private def harmLo : ℕ → ℕ
  | 0 => 0
  | n + 1 => harmLo n + S / (n + 1)

private def harmHi : ℕ → ℕ
  | 0 => 0
  | n + 1 => harmHi n + (S / (n + 1) + 1)

private lemma harm_enclosure (n : ℕ) :
    ((harmLo n : ℕ) : ℝ) / (S : ℝ) ≤ (harmonic n : ℝ) ∧
    (harmonic n : ℝ) ≤ ((harmHi n : ℕ) : ℝ) / (S : ℝ) := by
  have hSpos : (0 : ℝ) < (S : ℝ) := S_posR
  induction n with
  | zero => simp [harmLo, harmHi]
  | succ n ih =>
    rw [harmonic_succ]
    push_cast
    have hn1 : 0 < n + 1 := Nat.succ_pos n
    have heq : (1 : ℝ) / ((n : ℝ) + 1) = (S : ℝ) / ((n + 1 : ℕ) : ℝ) / (S : ℝ) := by
      push_cast; field_simp [hSpos.ne', (by positivity : (n : ℝ) + 1 ≠ 0)]
    constructor
    · simp only [harmLo, Nat.cast_add, add_div]
      have h1 : ((S / (n + 1) : ℕ) : ℝ) / (S : ℝ) ≤ ((n : ℝ) + 1)⁻¹ := by
        rw [← one_div, heq]; exact div_le_div_of_nonneg_right (nat_div_le_div S (n + 1) hn1) hSpos.le
      linarith [ih.1, h1]
    · simp only [harmHi, Nat.cast_add, Nat.cast_one, add_div]
      have h1 : ((n : ℝ) + 1)⁻¹ ≤ (((S / (n + 1) + 1 : ℕ) : ℝ)) / (S : ℝ) := by
        rw [← one_div, heq]; exact div_le_div_of_nonneg_right (div_le_nat_div_add_one S (n + 1) hn1) hSpos.le
      have hcast : (((S / (n + 1) + 1 : ℕ) : ℝ)) / (S : ℝ) =
          ((S / (n + 1) : ℕ) : ℝ) / (S : ℝ) + 1 / (S : ℝ) := by
        rw [Nat.cast_add, Nat.cast_one, add_div]
      rw [hcast] at h1
      linarith [ih.2, h1]

private def corrTermLo (j : ℕ) : ℤ :=
  let p := cPairs.getD j (0, 1)
  let den := p.2 * 1025 ^ (2 * j + 2)
  let scale := 4 ^ (j + 1) * S
  if 0 ≤ p.1 then ((p.1.toNat * scale) / den : ℕ)
  else -(((p.1.natAbs * scale) / den + 1 : ℕ) : ℤ)

private def corrTermHi (j : ℕ) : ℤ :=
  let p := cPairs.getD j (0, 1)
  let den := p.2 * 1025 ^ (2 * j + 2)
  let scale := 4 ^ (j + 1) * S
  if 0 ≤ p.1 then (((p.1.toNat * scale) / den + 1 : ℕ) : ℤ)
  else -(((p.1.natAbs * scale) / den : ℕ) : ℤ)

private def corrSumLo : ℕ → ℤ
  | 0 => 0
  | n + 1 => corrSumLo n + corrTermLo n

private def corrSumHi : ℕ → ℤ
  | 0 => 0
  | n + 1 => corrSumHi n + corrTermHi n

private lemma cPairs_den_pos : ∀ j < 34, 0 < (cPairs.getD j (0, 1)).2 := by
  have h : (List.range 34).all (fun j => 0 < (cPairs.getD j (0, 1)).2) = true := by decide
  intro j hj
  have := (List.all_eq_true.mp h) j (List.mem_range.mpr hj)
  exact decide_eq_true_eq.mp this

private lemma corrTerm_enclosure (j : ℕ) (hj : j < 34) :
    ((corrTermLo j : ℤ) : ℝ) / (S : ℝ) ≤ (cRat j : ℝ) / ((512 : ℝ) + 1 / 2) ^ (2 * j + 2) ∧
    (cRat j : ℝ) / ((512 : ℝ) + 1 / 2) ^ (2 * j + 2) ≤ ((corrTermHi j : ℤ) : ℝ) / (S : ℝ) := by
  set p := cPairs.getD j (0, 1)
  have hp2 : 0 < p.2 := cPairs_den_pos j hj
  have hden_pos : 0 < p.2 * 1025 ^ (2 * j + 2) := by positivity
  have hSpos : (0 : ℝ) < (S : ℝ) := S_posR
  have hpow4 : ((4 ^ (j + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (2 * j + 2) := by
    push_cast
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, show 2 * (j + 1) = 2 * j + 2 by omega]
  have hval : (cRat j : ℝ) / ((512 : ℝ) + 1 / 2) ^ (2 * j + 2) =
      (p.1 : ℝ) * ((4 ^ (j + 1) * S : ℕ) : ℝ) / ((p.2 * 1025 ^ (2 * j + 2) : ℕ) : ℝ) / (S : ℝ) := by
    have hcRat_eq : (cRat j : ℝ) = (p.1 : ℝ) / (p.2 : ℝ) := by
      dsimp only [cRat, p]
      rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
    rw [hcRat_eq]
    have h512 : (512 : ℝ) + 1 / 2 = 1025 / 2 := by norm_num
    rw [h512, div_pow]
    push_cast [hpow4]
    field_simp [hSpos.ne', (Nat.cast_pos.mpr hp2).ne',
      (by positivity : (1025 : ℝ) ^ (2 * j + 2) ≠ 0), (by positivity : (2 : ℝ) ^ (2 * j + 2) ≠ 0)]
  rw [hval]
  unfold corrTermLo corrTermHi
  change (if 0 ≤ p.1 then _ else _ : ℤ) / (S : ℝ) ≤ _ ∧ _ ≤ (if 0 ≤ p.1 then _ else _ : ℤ) / (S : ℝ)
  split_ifs with hnn
  · have hp1 : (p.1 : ℝ) = (p.1.toNat : ℝ) := by
      exact_mod_cast (Int.toNat_of_nonneg hnn).symm
    rw [hp1, ← Nat.cast_mul]
    constructor
    · exact div_le_div_of_nonneg_right (by exact_mod_cast nat_div_le_div _ _ hden_pos) hSpos.le
    · exact div_le_div_of_nonneg_right (by exact_mod_cast div_le_nat_div_add_one _ _ hden_pos) hSpos.le
  · have hp1 : (p.1 : ℝ) = -(p.1.natAbs : ℝ) := by
      have hneg : p.1 ≤ 0 := by omega
      have hZ : (p.1.natAbs : ℤ) = -p.1 := Int.ofNat_natAbs_of_nonpos hneg
      have hR : (p.1.natAbs : ℝ) = -(p.1 : ℝ) := by
        simpa only [Int.cast_natCast, Int.cast_neg] using congrArg (fun z : ℤ => (z : ℝ)) hZ
      linarith
    rw [hp1, neg_mul, neg_div, neg_div]
    have hmul_cast : (p.1.natAbs : ℝ) * ((4 ^ (j + 1) * S : ℕ) : ℝ) =
        ((p.1.natAbs * (4 ^ (j + 1) * S) : ℕ) : ℝ) := by push_cast; rfl
    rw [hmul_cast]
    constructor
    · simp only [Int.cast_neg, Int.cast_natCast, neg_div]
      exact neg_le_neg (div_le_div_of_nonneg_right (div_le_nat_div_add_one _ _ hden_pos) hSpos.le)
    · simp only [Int.cast_neg, Int.cast_natCast, neg_div]
      exact neg_le_neg (div_le_div_of_nonneg_right (nat_div_le_div _ _ hden_pos) hSpos.le)

private lemma corrSum_enclosure :
    ((corrSumLo 34 : ℤ) : ℝ) / (S : ℝ) ≤
      ∑ j ∈ Finset.range 34, (cRat j : ℝ) / ((512 : ℝ) + 1 / 2) ^ (2 * j + 2) ∧
    ∑ j ∈ Finset.range 34, (cRat j : ℝ) / ((512 : ℝ) + 1 / 2) ^ (2 * j + 2) ≤
      ((corrSumHi 34 : ℤ) : ℝ) / (S : ℝ) := by
  have hgen : ∀ n ≤ 34,
      ((corrSumLo n : ℤ) : ℝ) / (S : ℝ) ≤
        ∑ j ∈ Finset.range n, (cRat j : ℝ) / ((512 : ℝ) + 1 / 2) ^ (2 * j + 2) ∧
      ∑ j ∈ Finset.range n, (cRat j : ℝ) / ((512 : ℝ) + 1 / 2) ^ (2 * j + 2) ≤
        ((corrSumHi n : ℤ) : ℝ) / (S : ℝ) := by
    intro n
    induction n with
    | zero => intro _; simp [corrSumLo, corrSumHi]
    | succ n ih =>
      intro hn
      have ih' := ih (by omega)
      have ht := corrTerm_enclosure n (by omega)
      simp only [corrSumLo, corrSumHi, Finset.sum_range_succ, Int.cast_add, add_div]
      constructor <;> linarith [ih'.1, ih'.2, ht.1, ht.2]
  exact hgen 34 (le_refl 34)

/-! ### Putting `γ`, `exp 1`, and `exp (1 - γ)` together in pure integer arithmetic -/

private def log2Lo : ℤ := 7 * logRatioLo 19 60 - 2 * logRatioHi 49 45 + 3 * logRatioLo 161 35
private def log2Hi : ℤ := 7 * logRatioHi 19 60 - 2 * logRatioLo 49 45 + 3 * logRatioHi 161 35

private def log5125Lo : ℤ := 9 * log2Lo + logRatioLo 2049 25
private def log5125Hi : ℤ := 9 * log2Hi + logRatioHi 2049 25

private def gamLo : ℤ := (harmLo 512 : ℤ) - log5125Hi - corrSumHi 34 - 1
private def gamHi : ℤ := (harmHi 512 : ℤ) - log5125Lo - corrSumLo 34 + 1

private lemma log2_machin :
    Real.log 2 = 7 * Real.log (10 / 9) - 2 * Real.log (25 / 24) + 3 * Real.log (81 / 80) := by
  have h1 : (2 : ℝ) = (10 / 9 : ℝ) ^ 7 * ((25 / 24 : ℝ) ^ 2)⁻¹ * (81 / 80 : ℝ) ^ 3 := by norm_num
  conv_lhs => rw [h1]
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_inv, Real.log_pow, Real.log_pow, Real.log_pow]
  ring

private lemma log5125_enclosure :
    ((log5125Lo : ℤ) : ℝ) / (S : ℝ) ≤ Real.log ((512 : ℝ) + 1 / 2) ∧
    Real.log ((512 : ℝ) + 1 / 2) ≤ ((log5125Hi : ℤ) : ℝ) / (S : ℝ) := by
  have h19 := logRatio_enclosure 19 60 (by decide) (by decide)
  have h49 := logRatio_enclosure 49 45 (by decide) (by decide)
  have h161 := logRatio_enclosure 161 35 (by decide) (by decide)
  have h2049 := logRatio_enclosure 2049 25 (by decide) (by decide)
  have hr19 : ((19 : ℝ) + 1) / ((19 : ℝ) - 1) = 10 / 9 := by norm_num
  have hr49 : ((49 : ℝ) + 1) / ((49 : ℝ) - 1) = 25 / 24 := by norm_num
  have hr161 : ((161 : ℝ) + 1) / ((161 : ℝ) - 1) = 81 / 80 := by norm_num
  have hr2049 : ((2049 : ℝ) + 1) / ((2049 : ℝ) - 1) = 1025 / 1024 := by norm_num
  simp only [Nat.cast_ofNat] at h19 h49 h161 h2049
  rw [hr19] at h19; rw [hr49] at h49; rw [hr161] at h161; rw [hr2049] at h2049
  have hlog2_lo : ((log2Lo : ℤ) : ℝ) / (S : ℝ) ≤ Real.log 2 := by
    rw [log2_machin]; unfold log2Lo; push_cast
    simp only [add_div, sub_div, mul_div_assoc]
    linarith [h19.1, h49.2, h161.1]
  have hlog2_hi : Real.log 2 ≤ ((log2Hi : ℤ) : ℝ) / (S : ℝ) := by
    rw [log2_machin]; unfold log2Hi; push_cast
    simp only [add_div, sub_div, mul_div_assoc]
    linarith [h19.2, h49.1, h161.2]
  have h5125 : Real.log ((512 : ℝ) + 1 / 2) = 9 * Real.log 2 + Real.log (1025 / 1024) := by
    have heq : (512 : ℝ) + 1 / 2 = 2 ^ 9 * (1025 / 1024) := by norm_num
    rw [heq, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    norm_num
  rw [h5125]
  unfold log5125Lo log5125Hi
  push_cast
  simp only [add_div, mul_div_assoc]
  constructor <;> linarith [hlog2_lo, hlog2_hi, h2049.1, h2049.2]

private lemma gamma_enclosure :
    ((gamLo : ℤ) : ℝ) / (S : ℝ) ≤ Real.eulerMascheroniConstant ∧
    Real.eulerMascheroniConstant ≤ ((gamHi : ℤ) : ℝ) / (S : ℝ) := by
  have hH := harm_enclosure 512
  have hL := log5125_enclosure
  have hC := corrSum_enclosure
  have hE := abs_sub_le_iff.mp gamma_EM_err
  unfold S_EM at hE
  simp only [Nat.cast_ofNat] at hE
  unfold gamLo gamHi
  push_cast
  simp only [add_div, sub_div]
  constructor <;> linarith [hH.1, hH.2, hL.1, hL.2, hC.1, hC.2, hE.1, hE.2]

private def expOneLoop : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, _ => (0, 0)
  | m + 1, k, fact =>
    let t := S / fact
    let res := expOneLoop m (k + 1) (fact * (k + 1))
    (t + res.1, (t + 1) + res.2)

private def eLo : ℕ := (expOneLoop 96 0 1).1
private def eHi : ℕ := (expOneLoop 96 0 1).2 + 1

private lemma expOneLoop_bounds :
    ∀ m k,
      (((expOneLoop m k k.factorial).1 : ℕ) : ℝ) / (S : ℝ) ≤
        ∑ i ∈ Finset.range m, (1 : ℝ) / ((k + i).factorial : ℝ) ∧
      ∑ i ∈ Finset.range m, (1 : ℝ) / ((k + i).factorial : ℝ) ≤
        (((expOneLoop m k k.factorial).2 : ℕ) : ℝ) / (S : ℝ) := by
  have hSpos : (0 : ℝ) < (S : ℝ) := S_posR
  intro m
  induction m with
  | zero => intro k; simp [expOneLoop]
  | succ m ih =>
    intro k
    have hfac : k.factorial * (k + 1) = (k + 1).factorial := by
      rw [Nat.factorial_succ, mul_comm]
    have ih' := ih (k + 1)
    have hfk_pos : 0 < k.factorial := Nat.factorial_pos k
    have hterm_eq : (1 : ℝ) / (k.factorial : ℝ) = (S : ℝ) / (k.factorial : ℝ) / (S : ℝ) := by
      field_simp [hSpos.ne', (Nat.cast_pos.mpr hfk_pos).ne']
    have hsplit : ∑ i ∈ Finset.range (m + 1), (1 : ℝ) / ((k + i).factorial : ℝ) =
        (1 : ℝ) / (k.factorial : ℝ) + ∑ i ∈ Finset.range m, (1 : ℝ) / ((k + 1 + i).factorial : ℝ) := by
      rw [Finset.sum_range_succ', add_comm]
      exact congrArg ((1 : ℝ) / (k.factorial : ℝ) + ·)
        (Finset.sum_congr rfl fun i _ => by simp only [Nat.add_assoc, Nat.add_comm 1])
    rw [hsplit]
    simp only [expOneLoop, hfac, Nat.cast_add, Nat.cast_one, add_div]
    constructor
    · have h1 : ((S / k.factorial : ℕ) : ℝ) / (S : ℝ) ≤ (1 : ℝ) / (k.factorial : ℝ) := by
        rw [hterm_eq]; exact div_le_div_of_nonneg_right (nat_div_le_div S k.factorial hfk_pos) hSpos.le
      linarith [h1, ih'.1]
    · have h1 : (1 : ℝ) / (k.factorial : ℝ) ≤ (((S / k.factorial + 1 : ℕ) : ℝ)) / (S : ℝ) := by
        rw [hterm_eq]; exact div_le_div_of_nonneg_right (div_le_nat_div_add_one S k.factorial hfk_pos) hSpos.le
      have hcast : (((S / k.factorial + 1 : ℕ) : ℝ)) / (S : ℝ) =
          ((S / k.factorial : ℕ) : ℝ) / (S : ℝ) + 1 / (S : ℝ) := by
        rw [Nat.cast_add, Nat.cast_one, add_div]
      rw [hcast] at h1
      linarith [h1, ih'.2]

private lemma exp_one_enclosure :
    ((eLo : ℕ) : ℝ) / (S : ℝ) ≤ Real.exp 1 ∧ Real.exp 1 ≤ ((eHi : ℕ) : ℝ) / (S : ℝ) := by
  have hloop := expOneLoop_bounds 96 0
  simp only [Nat.factorial_zero, zero_add] at hloop
  have hsum_eq : ∑ i ∈ Finset.range 96, (1 : ℝ) ^ i / (i.factorial : ℝ) =
      ∑ i ∈ Finset.range 96, (1 : ℝ) / (i.factorial : ℝ) := by
    apply Finset.sum_congr rfl; intro i _; simp
  constructor
  · have hlow := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 96
    rw [hsum_eq] at hlow
    exact hloop.1.trans hlow
  · have hb := Real.exp_bound (x := (1 : ℝ)) (n := 96) (by norm_num) (by decide)
    have hrem : (1 : ℝ) ^ 96 * ((Nat.succ 96 : ℝ) / ((Nat.factorial 96 : ℝ) * 96)) ≤ (1 : ℝ) / (S : ℝ) := by
      have hnat : 97 * S ≤ Nat.factorial 96 * 96 := by decide +kernel
      have hR : (97 : ℝ) * (S : ℝ) ≤ (Nat.factorial 96 : ℝ) * 96 := by
        simpa only [Nat.cast_mul, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr hnat
      have hpos : (0 : ℝ) < (Nat.factorial 96 : ℝ) * 96 :=
        mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos 96)) (by norm_num)
      have hSpos : (0 : ℝ) < (S : ℝ) := S_posR
      rw [one_pow, one_mul, div_le_div_iff₀ hpos hSpos]
      simpa using hR
    have hup := (abs_sub_le_iff.mp hb).1
    rw [hsum_eq] at hup
    unfold eHi
    push_cast
    rw [add_div]
    linarith [hup, hloop.2, hrem]

private def expPosLoop (xLo xHi : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, _, _, _ => (0, 0)
  | m + 1, k, fact, pLo, pHi =>
    let tLo := pLo / fact
    let tHi := pHi / fact + 1
    let res := expPosLoop xLo xHi m (k + 1) (fact * (k + 1)) ((pLo * xLo) / S) ((pHi * xHi) / S + 1)
    (tLo + res.1, tHi + res.2)

private lemma expPosLoop_bounds (xLo xHi : ℕ) {x : ℝ}
    (hxlo : (xLo : ℝ) / (S : ℝ) ≤ x) (hxhi : x ≤ (xHi : ℝ) / (S : ℝ)) :
    ∀ (m k pLo pHi : ℕ),
      (pLo : ℝ) / (S : ℝ) ≤ x ^ k → x ^ k ≤ (pHi : ℝ) / (S : ℝ) →
      (((expPosLoop xLo xHi m k k.factorial pLo pHi).1 : ℕ) : ℝ) / (S : ℝ) ≤
        ∑ i ∈ Finset.range m, x ^ (k + i) / ((k + i).factorial : ℝ) ∧
      ∑ i ∈ Finset.range m, x ^ (k + i) / ((k + i).factorial : ℝ) ≤
        (((expPosLoop xLo xHi m k k.factorial pLo pHi).2 : ℕ) : ℝ) / (S : ℝ) := by
  have hSpos : (0 : ℝ) < (S : ℝ) := S_posR
  have hx0 : 0 ≤ x := (by positivity : (0 : ℝ) ≤ (xLo : ℝ) / (S : ℝ)).trans hxlo
  intro m
  induction m with
  | zero => intro k pLo pHi _ _; simp [expPosLoop]
  | succ m ih =>
    intro k pLo pHi hplo hphi
    have hfac : k.factorial * (k + 1) = (k + 1).factorial := by
      rw [Nat.factorial_succ, mul_comm]
    have hnext_lo : (((pLo * xLo) / S : ℕ) : ℝ) / (S : ℝ) ≤ x ^ (k + 1) := by
      have h1 : (((pLo * xLo) / S : ℕ) : ℝ) / (S : ℝ) ≤ ((pLo * xLo : ℕ) : ℝ) / (S : ℝ) / (S : ℝ) :=
        div_le_div_of_nonneg_right (nat_div_le_div (pLo * xLo) S S_pos) hSpos.le
      have h2 : ((pLo * xLo : ℕ) : ℝ) / (S : ℝ) / (S : ℝ) = ((pLo : ℝ) / (S : ℝ)) * ((xLo : ℝ) / (S : ℝ)) := by
        push_cast; ring
      rw [h2] at h1
      rw [pow_succ]
      exact h1.trans (mul_le_mul hplo hxlo (by positivity) (pow_nonneg hx0 k))
    have hnext_hi : x ^ (k + 1) ≤ ((((pHi * xHi) / S + 1 : ℕ) : ℝ)) / (S : ℝ) := by
      have h1 : ((pHi * xHi : ℕ) : ℝ) / (S : ℝ) / (S : ℝ) ≤ ((((pHi * xHi) / S + 1 : ℕ) : ℝ)) / (S : ℝ) :=
        div_le_div_of_nonneg_right (div_le_nat_div_add_one (pHi * xHi) S S_pos) hSpos.le
      have h2 : ((pHi * xHi : ℕ) : ℝ) / (S : ℝ) / (S : ℝ) = ((pHi : ℝ) / (S : ℝ)) * ((xHi : ℝ) / (S : ℝ)) := by
        push_cast; ring
      rw [h2] at h1
      rw [pow_succ]
      exact (mul_le_mul hphi hxhi hx0 (by positivity)).trans h1
    have ih' := ih (k + 1) ((pLo * xLo) / S) ((pHi * xHi) / S + 1) hnext_lo hnext_hi
    have hfk_pos : 0 < k.factorial := Nat.factorial_pos k
    have hsplit : ∑ i ∈ Finset.range (m + 1), x ^ (k + i) / ((k + i).factorial : ℝ) =
        x ^ k / (k.factorial : ℝ) + ∑ i ∈ Finset.range m, x ^ (k + 1 + i) / ((k + 1 + i).factorial : ℝ) := by
      rw [Finset.sum_range_succ', add_comm]
      exact congrArg (x ^ k / (k.factorial : ℝ) + ·)
        (Finset.sum_congr rfl fun i _ => by simp only [Nat.add_assoc, Nat.add_comm 1])
    rw [hsplit]
    simp only [expPosLoop, hfac, Nat.cast_add, Nat.cast_one, add_div]
    constructor
    · have h1 : ((pLo / k.factorial : ℕ) : ℝ) / (S : ℝ) ≤ x ^ k / (k.factorial : ℝ) := by
        have ha := div_le_div_of_nonneg_right (nat_div_le_div pLo k.factorial hfk_pos) hSpos.le
        have hb : (pLo : ℝ) / (k.factorial : ℝ) / (S : ℝ) = ((pLo : ℝ) / (S : ℝ)) / (k.factorial : ℝ) := by ring
        rw [hb] at ha
        exact ha.trans (div_le_div_of_nonneg_right hplo (by positivity))
      linarith [h1, ih'.1]
    · have h1 : x ^ k / (k.factorial : ℝ) ≤ (((pHi / k.factorial + 1 : ℕ) : ℝ)) / (S : ℝ) := by
        have ha := div_le_div_of_nonneg_right (div_le_nat_div_add_one pHi k.factorial hfk_pos) hSpos.le
        have hb : (pHi : ℝ) / (k.factorial : ℝ) / (S : ℝ) = ((pHi : ℝ) / (S : ℝ)) / (k.factorial : ℝ) := by ring
        rw [hb] at ha
        exact (div_le_div_of_nonneg_right hphi (by positivity)).trans ha
      have hcast : (((pHi / k.factorial + 1 : ℕ) : ℝ)) / (S : ℝ) =
          ((pHi / k.factorial : ℕ) : ℝ) / (S : ℝ) + 1 / (S : ℝ) := by
        rw [Nat.cast_add, Nat.cast_one, add_div]
      rw [hcast] at h1
      linarith [h1, ih'.2]

private def x1gLo : ℕ := ((S : ℤ) - gamHi).toNat
private def x1gHi : ℕ := ((S : ℤ) - gamLo).toNat

private lemma x1g_ok : 0 ≤ (S : ℤ) - gamHi ∧ 0 ≤ (S : ℤ) - gamLo ∧ (S : ℤ) - gamLo ≤ (S : ℤ) := by
  decide +kernel

private def e1gLo : ℕ := (expPosLoop x1gLo x1gHi 110 0 1 S S).1
private def e1gHi : ℕ := (expPosLoop x1gLo x1gHi 110 0 1 S S).2 + 1

private lemma exp_one_sub_gamma_enclosure :
    ((e1gLo : ℕ) : ℝ) / (S : ℝ) ≤ Real.exp (1 - Real.eulerMascheroniConstant) ∧
    Real.exp (1 - Real.eulerMascheroniConstant) ≤ ((e1gHi : ℕ) : ℝ) / (S : ℝ) := by
  have hSpos : (0 : ℝ) < (S : ℝ) := S_posR
  have hg := gamma_enclosure
  have hxlo : (x1gLo : ℝ) / (S : ℝ) ≤ 1 - Real.eulerMascheroniConstant := by
    unfold x1gLo
    have hto : ((((S : ℤ) - gamHi).toNat : ℕ) : ℝ) = (S : ℝ) - (gamHi : ℝ) := by
      have hR := congrArg (fun z : ℤ => (z : ℝ)) (Int.toNat_of_nonneg x1g_ok.1)
      simpa only [Int.cast_natCast, Int.cast_sub] using hR
    rw [hto, sub_div, div_self hSpos.ne']
    linarith [hg.2]
  have hxhi : 1 - Real.eulerMascheroniConstant ≤ (x1gHi : ℝ) / (S : ℝ) := by
    unfold x1gHi
    have hto : ((((S : ℤ) - gamLo).toNat : ℕ) : ℝ) = (S : ℝ) - (gamLo : ℝ) := by
      have hR := congrArg (fun z : ℤ => (z : ℝ)) (Int.toNat_of_nonneg x1g_ok.2.1)
      simpa only [Int.cast_natCast, Int.cast_sub] using hR
    rw [hto, sub_div, div_self hSpos.ne']
    linarith [hg.1]
  have hx0 : 0 ≤ 1 - Real.eulerMascheroniConstant :=
    (div_nonneg (Nat.cast_nonneg x1gLo) (Nat.cast_nonneg S)).trans hxlo
  have hx1 : 1 - Real.eulerMascheroniConstant ≤ 1 := by
    have hle : (x1gHi : ℝ) ≤ (S : ℝ) := by
      unfold x1gHi
      have hleZ : (((S : ℤ) - gamLo).toNat : ℤ) ≤ (S : ℤ) := by
        rw [Int.toNat_of_nonneg x1g_ok.2.1]; exact x1g_ok.2.2
      have hleR := (Int.cast_le (R := ℝ)).mpr hleZ
      simpa only [Int.cast_natCast] using hleR
    have : (x1gHi : ℝ) / (S : ℝ) ≤ 1 := (div_le_one hSpos).mpr hle
    exact hxhi.trans this
  have hloop := expPosLoop_bounds x1gLo x1gHi hxlo hxhi 110 0 S S
    (by rw [pow_zero, div_self hSpos.ne']) (by rw [pow_zero, div_self hSpos.ne'])
  simp only [Nat.factorial_zero, zero_add] at hloop
  constructor
  · exact hloop.1.trans (Real.sum_le_exp_of_nonneg hx0 110)
  · have hb := Real.exp_bound (x := 1 - Real.eulerMascheroniConstant) (n := 110)
      (by rw [abs_of_nonneg hx0]; exact hx1) (by decide)
    have hrem : |1 - Real.eulerMascheroniConstant| ^ 110 * ((Nat.succ 110 : ℝ) / ((Nat.factorial 110 : ℝ) * 110)) ≤
        (1 : ℝ) / (S : ℝ) := by
      have hpow1 : |1 - Real.eulerMascheroniConstant| ^ 110 ≤ 1 := by
        rw [abs_of_nonneg hx0]; exact pow_le_one₀ hx0 hx1
      have hnat : 111 * S ≤ Nat.factorial 110 * 110 := by decide +kernel
      have hR : (111 : ℝ) * (S : ℝ) ≤ (Nat.factorial 110 : ℝ) * 110 := by
        simpa only [Nat.cast_mul, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr hnat
      have hpos : (0 : ℝ) < (Nat.factorial 110 : ℝ) * 110 :=
        mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos 110)) (by norm_num)
      have h2 : (Nat.succ 110 : ℝ) / ((Nat.factorial 110 : ℝ) * 110) ≤ (1 : ℝ) / (S : ℝ) := by
        rw [div_le_div_iff₀ hpos hSpos]; simpa using hR
      calc |1 - Real.eulerMascheroniConstant| ^ 110 * ((Nat.succ 110 : ℝ) / ((Nat.factorial 110 : ℝ) * 110))
          ≤ 1 * ((Nat.succ 110 : ℝ) / ((Nat.factorial 110 : ℝ) * 110)) :=
            mul_le_mul_of_nonneg_right hpow1 (div_nonneg (Nat.cast_nonneg _) hpos.le)
        _ = (Nat.succ 110 : ℝ) / ((Nat.factorial 110 : ℝ) * 110) := one_mul _
        _ ≤ (1 : ℝ) / (S : ℝ) := h2
    have hup := (abs_sub_le_iff.mp hb).1
    unfold e1gHi
    push_cast
    rw [add_div]
    linarith [hup, hloop.2, hrem]

/-! ### Part 5: Iterated `exp (n - γ)` check for all `101 ≤ n ≤ 300` -/

private def stepExp (lo hi : ℕ) : ℕ × ℕ :=
  ((lo * eLo) / S, (hi * eHi) / S + 1)

private def expBounds : ℕ → ℕ × ℕ
  | 0 => (e1gLo, e1gHi)
  | m + 1 =>
    let p := expBounds m
    stepExp p.1 p.2

private lemma expBounds_enclosure (m : ℕ) :
    ((expBounds m).1 : ℝ) / (S : ℝ) ≤ Real.exp (((m + 1 : ℕ) : ℝ) - Real.eulerMascheroniConstant) ∧
    Real.exp (((m + 1 : ℕ) : ℝ) - Real.eulerMascheroniConstant) ≤ ((expBounds m).2 : ℝ) / (S : ℝ) := by
  have hSpos : (0 : ℝ) < (S : ℝ) := S_posR
  induction m with
  | zero =>
    change ((e1gLo : ℕ) : ℝ) / (S : ℝ) ≤ Real.exp (((0 + 1 : ℕ) : ℝ) - Real.eulerMascheroniConstant) ∧
      Real.exp (((0 + 1 : ℕ) : ℝ) - Real.eulerMascheroniConstant) ≤ ((e1gHi : ℕ) : ℝ) / (S : ℝ)
    simp only [Nat.zero_add, Nat.cast_one]
    exact exp_one_sub_gamma_enclosure
  | succ m ih =>
    have he := exp_one_enclosure
    have hexp : Real.exp (((m + 1 + 1 : ℕ) : ℝ) - Real.eulerMascheroniConstant) =
        Real.exp (((m + 1 : ℕ) : ℝ) - Real.eulerMascheroniConstant) * Real.exp 1 := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    rw [hexp]
    simp only [expBounds, stepExp]
    set lo := (expBounds m).1
    set hi := (expBounds m).2
    constructor
    · have h1 : (((lo * eLo) / S : ℕ) : ℝ) / (S : ℝ) ≤ ((lo : ℝ) / (S : ℝ)) * ((eLo : ℝ) / (S : ℝ)) := by
        have := div_le_div_of_nonneg_right (nat_div_le_div (lo * eLo) S S_pos) hSpos.le
        have heq : ((lo * eLo : ℕ) : ℝ) / (S : ℝ) / (S : ℝ) = ((lo : ℝ) / (S : ℝ)) * ((eLo : ℝ) / (S : ℝ)) := by
          push_cast; ring
        rwa [heq] at this
      exact h1.trans (mul_le_mul ih.1 he.1 (by positivity) (Real.exp_pos _).le)
    · have h1 : ((hi : ℝ) / (S : ℝ)) * ((eHi : ℝ) / (S : ℝ)) ≤ (((hi * eHi) / S + 1 : ℕ) : ℝ) / (S : ℝ) := by
        have := div_le_div_of_nonneg_right (div_le_nat_div_add_one (hi * eHi) S S_pos) hSpos.le
        have heq : ((hi * eHi : ℕ) : ℝ) / (S : ℝ) / (S : ℝ) = ((hi : ℝ) / (S : ℝ)) * ((eHi : ℝ) / (S : ℝ)) := by
          push_cast; ring
        rwa [heq] at this
      exact (mul_le_mul ih.2 he.2 (Real.exp_pos _).le (by positivity)).trans h1

private def checkStrip (lo hi : ℕ) : Bool :=
  let K := lo / S
  (2 * hi < (2 * K + 1) * S) ||
  ((2 * K + 1) * S + S / 500 < 2 * lo && hi < (K + 1) * S)

private def checkFrom : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | rem + 1, n, lo, hi =>
    let ok := if 101 ≤ n then checkStrip lo hi else true
    let nxt := stepExp lo hi
    ok && checkFrom rem (n + 1) nxt.1 nxt.2

private lemma allExpStripEmpty : checkFrom 300 1 e1gLo e1gHi = true := by decide +kernel

private lemma checkFrom_sound :
    ∀ rem m,
      checkFrom rem (m + 1) (expBounds m).1 (expBounds m).2 = true →
      ∀ j, j < rem → 101 ≤ m + j + 1 →
        checkStrip (expBounds (m + j)).1 (expBounds (m + j)).2 = true := by
  intro rem
  induction rem with
  | zero => intro _ _ j hj; omega
  | succ rem ih =>
    intro m h j hj h101
    unfold checkFrom at h
    dsimp only at h
    simp only [Bool.and_eq_true] at h
    cases j with
    | zero =>
      have hge : 101 ≤ m + 1 := by omega
      have h1 := h.1
      simp only [hge, ↓reduceIte] at h1
      simpa using h1
    | succ j =>
      have h2 := h.2
      change checkFrom rem ((m + 1) + 1) (expBounds (m + 1)).1 (expBounds (m + 1)).2 = true at h2
      have hres := ih (m + 1) h2 j (by omega) (by omega)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hres

private lemma no_strip_in_range (n k : ℕ) (hn100 : 100 < n) (hn300 : n ≤ 300) (hk : 675211 < k)
    (hlo : ((k : ℝ) + 1 / 2) ^ 2 ≤ Real.exp (2 * ((n : ℝ) - Real.eulerMascheroniConstant)))
    (hhi : Real.exp (2 * ((n : ℝ) - Real.eulerMascheroniConstant)) < (k : ℝ) ^ 2 + k + 1 / 3) :
    False := by
  have hchk := checkFrom_sound 300 0 allExpStripEmpty (n - 1) (by omega) (by omega)
  simp only [zero_add] at hchk
  have henc := expBounds_enclosure (n - 1)
  have hne : n - 1 + 1 = n := by omega
  rw [hne] at henc
  set x : ℝ := Real.exp ((n : ℝ) - Real.eulerMascheroniConstant)
  have hxpos : 0 < x := Real.exp_pos _
  have hxsq : x ^ 2 = Real.exp (2 * ((n : ℝ) - Real.eulerMascheroniConstant)) := by
    dsimp only [x]; rw [← Real.exp_nat_mul]; push_cast; rfl
  rw [← hxsq] at hlo hhi
  have hkR : (675211 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hkx_lo : (k : ℝ) + 1 / 2 ≤ x := by nlinarith
  have hkx_hi : x < (k : ℝ) + 1 / 2 + 1 / 1000 := by
    have hsq_lt : x ^ 2 < ((k : ℝ) + 1 / 2 + 1 / 1000) ^ 2 := by nlinarith
    nlinarith
  set lo := (expBounds (n - 1)).1
  set hi := (expBounds (n - 1)).2
  set K := lo / S
  have hSpos : (0 : ℝ) < (S : ℝ) := S_posR
  have hK_le_x : (K : ℝ) ≤ x := by
    have h1 : (K : ℝ) ≤ (lo : ℝ) / (S : ℝ) := nat_div_le_div lo S S_pos
    exact h1.trans henc.1
  unfold checkStrip at hchk
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with hcase1 | ⟨hcase2a, hcase2b⟩
  · have hx_lt : x < (K : ℝ) + 1 / 2 := by
      have h1 : 2 * (hi : ℝ) < (2 * (K : ℝ) + 1) * (S : ℝ) := by exact_mod_cast hcase1
      have h2 : (hi : ℝ) / (S : ℝ) < (K : ℝ) + 1 / 2 := by
        rw [div_lt_iff₀ hSpos]
        have hring : (2 * (K : ℝ) + 1) * (S : ℝ) = 2 * (((K : ℝ) + 1 / 2) * (S : ℝ)) := by ring
        rw [hring] at h1
        linarith
      exact lt_of_le_of_lt henc.2 h2
    have hk_lt_K : ¬ k < K := by
      intro hlt
      have : (k : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast hlt
      linarith
    have hK_lt_k : ¬ K < k := by
      intro hlt
      have : (K : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
      linarith
    have heq : k = K := by omega
    subst heq
    linarith
  · have hS500 : (S : ℝ) / 500 = ((S / 500 : ℕ) : ℝ) := by
      have hdvd : 500 ∣ S := by decide +kernel
      exact_mod_cast (Nat.cast_div hdvd (by norm_num : (500 : ℝ) ≠ 0)).symm
    have hx_gt : (K : ℝ) + 1 / 2 + 1 / 1000 < x := by
      have h1 : (2 * (K : ℝ) + 1) * (S : ℝ) + ((S / 500 : ℕ) : ℝ) < 2 * (lo : ℝ) := by
        exact_mod_cast hcase2a
      rw [← hS500] at h1
      have h2 : (K : ℝ) + 1 / 2 + 1 / 1000 < (lo : ℝ) / (S : ℝ) := by
        rw [lt_div_iff₀ hSpos]
        have hring : (2 * (K : ℝ) + 1) * (S : ℝ) + (S : ℝ) / 500 =
            2 * (((K : ℝ) + 1 / 2 + 1 / 1000) * (S : ℝ)) := by ring
        rw [hring] at h1
        linarith
      exact lt_of_lt_of_le h2 henc.1
    have hx_lt : x < (K : ℝ) + 1 := by
      have h1 : (hi : ℝ) < ((K : ℝ) + 1) * (S : ℝ) := by exact_mod_cast hcase2b
      have h2 : (hi : ℝ) / (S : ℝ) < (K : ℝ) + 1 := by
        rw [div_lt_iff₀ hSpos]; linarith
      exact lt_of_le_of_lt henc.2 h2
    have hk_lt_K : ¬ k < K := by
      intro hlt
      have : (k : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast hlt
      linarith
    have hK_lt_k : ¬ K < k := by
      intro hlt
      have : (K : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
      linarith
    have heq : k = K := by omega
    subst heq
    linarith

end OeisA002387R2H2H2

theorem OMA.solution : OMA.R_oeis_a002387_R2_H2_R1_H2_R1.H1 := by
  intro n k hn300 hn100 hk hlo hhi
  have hkR : (675211 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hpos1 : (0 : ℝ) < 27 * ((k : ℝ) + 1) ^ 2 := by positivity
  have hfrac1 : (1 : ℝ) / (27 * ((k : ℝ) + 1) ^ 2) ≤ 1 / 12 := by
    rw [div_le_div_iff₀ hpos1 (by norm_num)]; nlinarith
  have hpos2 : (0 : ℝ) < 1 / (54 * ((k : ℝ) + 1) ^ 2) := by positivity
  exact False.elim (OeisA002387R2H2H2.no_strip_in_range n k hn100 hn300 hk (by linarith) (by linarith))
