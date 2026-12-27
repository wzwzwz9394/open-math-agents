import OMAReductions.R_oeis_a296179_R1_H2_R1
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith

namespace A296179Angles

open OMA.S_oeis_a296179

theorem alpha_pos {k : ℕ} (hk : 1 ≤ k) : 0 < alpha k := by
  have hkR : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  exact Real.arctan_pos.mpr (div_pos zero_lt_one (Real.sqrt_pos.2 hkR))

/-- The angular increments decrease strictly on the positive indices. -/
theorem alpha_lt {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) : alpha j < alpha i := by
  have hiR : 0 < (i : ℝ) := by exact_mod_cast (show 0 < i by omega)
  have hijR : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
  exact Real.arctan_strictMono <|
    one_div_lt_one_div_of_lt (Real.sqrt_pos.2 hiR) (Real.sqrt_lt_sqrt hiR.le hijR)

theorem phi_step {k : ℕ} (hk : 1 ≤ k) : phi (k + 1) = phi k + alpha k := by
  have he : k - 1 + 1 = k := Nat.sub_add_cancel hk
  unfold phi
  rw [Nat.add_sub_cancel]
  simpa only [he] using
    Finset.sum_Icc_succ_top (a := 1) (b := k - 1) (by omega) alpha

private theorem strictMonoOn_positive_of_step {f : ℕ → ℝ}
    (hs : ∀ k : ℕ, 1 ≤ k → f k < f (k + 1)) : StrictMonoOn f (Set.Ici (1 : ℕ)) := by
  have h : StrictMono (fun k : ℕ => f (k + 1)) :=
    strictMono_nat_of_lt_succ fun k => hs (k + 1) (by omega)
  intro i hi j hj hij
  change 1 ≤ i at hi
  change 1 ≤ j at hj
  simpa only [Nat.sub_add_cancel hi, Nat.sub_add_cancel hj] using
    h (show i - 1 < j - 1 by omega)

/-- The outer angle increases strictly from index one onward. -/
theorem phi_strictMonoOn : StrictMonoOn phi (Set.Ici (1 : ℕ)) := by
  apply strictMonoOn_positive_of_step
  intro k hk
  rw [phi_step hk]
  exact lt_add_of_pos_right _ (alpha_pos hk)

private theorem arctan_double_le {x : ℝ} (hx : 0 ≤ x) (h₁ : x < 1) :
    Real.arctan (2 * x) ≤ 2 * Real.arctan x := by
  rw [Real.two_mul_arctan (by linarith) h₁]
  apply Real.arctan_mono
  have hp : 0 < 1 - x ^ 2 := by nlinarith
  apply (le_div_iff₀ hp).2
  have hd : 1 - x ^ 2 ≤ 1 := by nlinarith
  calc
    2 * x * (1 - x ^ 2) ≤ 2 * x * 1 := mul_le_mul_of_nonneg_left hd (by positivity)
    _ = 2 * x := by ring

/-- An increment is smaller than the sum of the next two increments. -/
theorem alpha_lt_next_two {k : ℕ} (hk : 1 ≤ k) :
    alpha k < alpha (k + 1) + alpha (k + 2) := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  let x := (1 : ℝ) / Real.sqrt (k + 2 : ℕ)
  have hkp : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.2 (by linarith)
  have hk₂p : 0 < Real.sqrt (k + 2 : ℕ) := by positivity
  have hkup : Real.sqrt (k + 2 : ℕ) < 2 * Real.sqrt (k : ℝ) := by
    apply (Real.sqrt_lt' (by positivity)).2
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    push_cast
    linarith
  have hx0 : 0 ≤ x := (div_pos zero_lt_one hk₂p).le
  have hx1 : x < 1 := by
    apply (div_lt_iff₀ hk₂p).2
    rw [one_mul, ← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by exact_mod_cast (show 1 < k + 2 by omega))
  have hr : (1 : ℝ) / Real.sqrt (k : ℝ) < 2 * x := by
    dsimp [x]
    rw [mul_one_div]
    exact (div_lt_div_iff₀ hkp hk₂p).2 (by simpa only [one_mul] using hkup)
  have hnext : alpha (k + 2) ≤ alpha (k + 1) := (alpha_lt (by omega) (by omega)).le
  calc
    alpha k < Real.arctan (2 * x) := Real.arctan_strictMono hr
    _ ≤ 2 * alpha (k + 2) := arctan_double_le hx0 hx1
    _ ≤ alpha (k + 1) + alpha (k + 2) := by linarith

/-- The reflected angle lies strictly between the next two outer angles. -/
theorem phiHat_between {k : ℕ} (hk : 1 ≤ k) :
    phi (k + 2) < phiHat k ∧ phiHat k < phi (k + 3) := by
  have e0 := phi_step hk
  have e1 : phi (k + 2) = phi (k + 1) + alpha (k + 1) := phi_step (by omega)
  have e2 : phi (k + 3) = phi (k + 2) + alpha (k + 2) := phi_step (by omega)
  have h1 : alpha (k + 1) < alpha k := alpha_lt hk (by omega)
  have h2 := alpha_lt_next_two hk
  unfold phiHat
  constructor <;> linarith

/-- The inner angle advances by less than half a turn at each positive index. -/
theorem phiHat_step_bounds {k : ℕ} (hk : 1 ≤ k) :
    phiHat k < phiHat (k + 1) ∧ phiHat (k + 1) < phiHat k + Real.pi := by
  have ep : phi (k + 2) = phi (k + 1) + alpha (k + 1) :=
    phi_step (show 1 ≤ k + 1 by omega)
  have e0 := phi_step hk
  have hsum := alpha_lt_next_two hk
  have hdec : alpha (k + 2) < alpha (k + 1) :=
    alpha_lt (show 1 ≤ k + 1 by omega) (by omega)
  have hmax : alpha (k + 1) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have hpos := alpha_pos hk
  unfold phiHat
  constructor <;> linarith

theorem phiHat_strictMonoOn : StrictMonoOn phiHat (Set.Ici (1 : ℕ)) :=
  strictMonoOn_positive_of_step fun _ hk => (phiHat_step_bounds hk).1

private theorem half_le_arctan {x : ℝ} (hx : 0 ≤ x) (hx₁ : x ≤ 1) :
    x / 2 ≤ Real.arctan x := by
  have hn : 0 ≤ Real.arctan x := Real.arctan_nonneg.mpr hx
  have hs : Real.sqrt (1 + x ^ 2) ≤ 2 := (Real.sqrt_le_left (by norm_num)).2 (by nlinarith)
  calc
    x / 2 ≤ x / Real.sqrt (1 + x ^ 2) :=
      div_le_div_of_nonneg_left hx (by positivity) hs
    _ = Real.sin (Real.arctan x) := (Real.sin_arctan x).symm
    _ ≤ Real.arctan x := Real.sin_le hn

/-- The outer angle at the end of the first `m^2` increments is at least `m/2`. -/
theorem phi_square_lower {m : ℕ} (hm : 1 ≤ m) : (m : ℝ) / 2 ≤ phi (m ^ 2 + 1) := by
  have hmR₁ : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmR : 0 < (m : ℝ) := by linarith
  let c : ℝ := ((1 : ℝ) / m) / 2
  have hc : c ≤ alpha (m ^ 2) := by
    unfold alpha
    rw [Nat.cast_pow, Real.sqrt_sq hmR.le]
    exact half_le_arctan (by positivity) ((div_le_iff₀ hmR).2 (by simpa using hmR₁))
  calc
    (m : ℝ) / 2 = ∑ _j ∈ Finset.Icc 1 (m ^ 2), c := by
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
      dsimp [c]
      push_cast
      field_simp
    _ ≤ phi (m ^ 2 + 1) := by
      unfold phi
      rw [Nat.add_sub_cancel]
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨hi₀, hi₁⟩ := Finset.mem_Icc.mp hi
      rcases lt_or_eq_of_le hi₁ with hlt | rfl
      · exact hc.trans (alpha_lt hi₀ hlt).le
      · exact hc

/-- Positive outer indices eventually exceed any specified real angle. -/
theorem phi_unbounded (t : ℝ) : ∃ k : ℕ, 1 ≤ k ∧ t < phi k := by
  obtain ⟨m, hm⟩ := exists_nat_gt (max (2 * t) 0)
  have hmR : 0 < (m : ℝ) := (le_max_right _ _).trans_lt hm
  have hmN : 1 ≤ m := by
    have : 0 < m := by exact_mod_cast hmR
    omega
  have ht : 2 * t < (m : ℝ) := (le_max_left _ _).trans_lt hm
  exact ⟨m ^ 2 + 1, by omega, (show t < (m : ℝ) / 2 by linarith).trans_le (phi_square_lower hmN)⟩

end A296179Angles

namespace OMA.A296179

open OMA.S_oeis_a296179

private theorem crossing_phi_succ (k : ℕ) (hk : 1 ≤ k) :
    phi (k+1) = phi k + alpha k := by
  have hset : Finset.Icc 1 k = insert k (Finset.Icc 1 (k-1)) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : k ∉ Finset.Icc 1 (k-1) := by
    simp only [Finset.mem_Icc]
    omega
  unfold phi
  rw [Nat.add_sub_cancel, hset, Finset.sum_insert hnot, add_comm]

private theorem crossing_alpha_lt (k : ℕ) : alpha k < Real.pi/2 :=
  Real.arctan_lt_pi_div_two _

private theorem crossing_first : phiHat 1 < 2 * Real.pi := by
  have hzero : phi 1 = 0 := by simp [phi]
  have hs := crossing_phi_succ 1 (by decide)
  have ha := crossing_alpha_lt 1
  unfold phiHat
  linarith [Real.pi_pos]

/-- If the inner angles lie strictly between the indicated consecutive outer angles,
the corresponding sheet boundary can differ by only two or three indices. -/
theorem bp_eq_b_add_two_or_three
    (hcofinal : ∀ t : ℝ, ∃ k : ℕ, 1 ≤ k ∧ t < phi k)
    (hmono : ∀ ⦃k l : ℕ⦄, 1 ≤ k → k ≤ l → phi k ≤ phi l)
    (hsandwich : ∀ k : ℕ, 1 ≤ k → phi (k+2) < phiHat k ∧ phiHat k < phi (k+3))
    (n : ℕ) (hn : 1 ≤ n) : bp n = b n + 2 ∨ bp n = b n + 3 := by
  let T : ℝ := 2 * Real.pi * n
  let U : Set ℕ := {k | 0 < k ∧ T ≤ phiHat k}
  let I : Set ℕ := {k | 0 < k ∧ ⌊phiHat k / (2 * Real.pi)⌋ = (n : ℤ)}
  let W : Set ℕ := {k | 0 < k ∧ T < phi (k+1)}
  have hper : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  have hbase : 2 * Real.pi ≤ T := by
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    simpa [T] using mul_le_mul_of_nonneg_left hnR hper.le
  have hU : U.Nonempty := by
    obtain ⟨k,hk,hkT⟩ := hcofinal T
    have hnext := hmono hk (show k ≤ k+2 by omega)
    exact ⟨k,hk,(hkT.trans_le hnext).le.trans (hsandwich k hk).1.le⟩
  let k := sInf U
  have hkU : k ∈ U := Nat.sInf_mem hU
  have hkpos : 0 < k := hkU.1
  have hkT : T ≤ phiHat k := hkU.2
  have hk : 1 < k := by
    by_contra! hle
    have he : k = 1 := by omega
    exact crossing_first.not_ge (hbase.trans (he ▸ hkT))
  have hprev : phiHat (k-1) < T := by
    by_contra! he
    have hm : k-1 ∈ U := ⟨by omega, he⟩
    have hle : k ≤ k-1 := Nat.sInf_le hm
    omega
  have hleft : phi (k+1) < T := by
    have hj := (hsandwich (k-1) (by omega)).1
    rw [show k-1+2=k+1 by omega] at hj
    exact hj.trans hprev
  have hright : T < phi (k+3) := hkT.trans_lt (hsandwich k (by omega)).2
  have hmax : phiHat k < T + 2 * Real.pi := by
    have hA := crossing_phi_succ (k+1) (by omega)
    have hB := crossing_phi_succ (k+2) (by omega)
    change phi (k+2) = phi (k+1) + alpha (k+1) at hA
    change phi (k+3) = phi (k+2) + alpha (k+2) at hB
    linarith [hleft, (hsandwich k (by omega)).2, crossing_alpha_lt (k+1),
      crossing_alpha_lt (k+2), Real.pi_pos]
  have hfloor : ⌊phiHat k / (2 * Real.pi)⌋ = (n : ℤ) := by
    apply Int.floor_eq_iff.mpr
    rw [Int.cast_natCast]
    constructor
    · apply (le_div_iff₀ hper).mpr
      simpa only [T, mul_comm] using hkT
    · apply (div_lt_iff₀ hper).mpr
      rw [add_mul, one_mul, mul_comm (n : ℝ)]
      exact hmax
  have hKI : k ∈ I := ⟨hkpos,hfloor⟩
  have hIncl : I ⊆ U := by
    intro j hj
    refine ⟨hj.1, ?_⟩
    have hfloor := (Int.floor_eq_iff.mp hj.2).1
    rw [Int.cast_natCast] at hfloor
    simpa only [T, mul_comm] using (le_div_iff₀ hper).mp hfloor
  have hI : sInf I = k :=
    le_antisymm (Nat.sInf_le hKI) (Nat.sInf_le (hIncl (Nat.sInf_mem ⟨k,hKI⟩)))
  have hb : b n = k-1 := congrArg (· - 1) hI
  have hW : k+2 ∈ W := ⟨by omega,hright⟩
  have hmW : sInf W ∈ W := Nat.sInf_mem ⟨k+2,hW⟩
  have hW_upper : sInf W ≤ k+2 := Nat.sInf_le hW
  have hW_lower : k < sInf W := by
    by_contra! hle
    have hPhi := hmono (show 1 ≤ sInf W + 1 by omega) (Nat.add_le_add_right hle 1)
    exact hleft.not_ge (hmW.2.le.trans hPhi)
  have hbp : bp n = sInf W := by
    cases n with
    | zero => omega
    | succ n => simp [bp, W, T, Nat.cast_succ]
  omega

end OMA.A296179

namespace OMA.A296179

open OMA.S_oeis_a296179

theorem sheet_count_band (offset : ∀ n : ℕ, 1 ≤ n → bp n = b n+2 ∨ bp n = b n+3)
    (n : ℕ) (hn : 2 ≤ n) : a n ≤ aOuter n+1 ∧ aOuter n ≤ a n+1 := by
  have hprev := offset (n-1) (by omega)
  have hnow := offset n (by omega)
  unfold a aOuter
  omega

end OMA.A296179

open OMA.S_oeis_a296179

theorem OMA.solution : OMA.R_oeis_a296179_R1_H2_R1.H1 := by
  have mono : ∀ ⦃k l : ℕ⦄, 1 ≤ k → k ≤ l → phi k ≤ phi l := by
    intro k l hk hkl
    rcases lt_or_eq_of_le hkl with hlt | hl
    · exact (A296179Angles.phi_strictMonoOn hk (hk.trans hkl) hlt).le
    · subst l
      exact le_rfl
  have offset := OMA.A296179.bp_eq_b_add_two_or_three A296179Angles.phi_unbounded
    mono (fun _ hk => A296179Angles.phiHat_between hk)
  exact ⟨offset, OMA.A296179.sheet_count_band offset⟩
