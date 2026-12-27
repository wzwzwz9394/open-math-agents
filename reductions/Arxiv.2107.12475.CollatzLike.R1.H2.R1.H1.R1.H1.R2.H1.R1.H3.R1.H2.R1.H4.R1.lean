import OMAReductions.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R1_H1_R2_H1_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Extend the bounded interval and the two shifted families. The unbounded
remainder checks the lowest 512 digits and retains the other parent restrictions.
-/

namespace OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R1_H1_R2_H1_R1_H3_R1_H2_R1_H4_R1

open OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R1_H1_R2_H1_R1 (digitTwo)

private def classes : List ℕ := [
  2, 8, 186, 332, 992, 1260, 1644, 1878, 2454, 2456, 3336, 3464,
  3482, 5246, 6560, 6830, 6876, 7362, 7686, 8034, 8120, 8664, 8682, 8966,
  39368, 39390, 39492, 39606, 40826, 41042, 41064, 41066, 41298, 41372, 41568, 42270,
  42302, 42614, 43112, 43404, 43904, 44732, 44930, 45810, 45926, 46070, 46086, 46190,
  46196, 46712, 47430, 47886, 78756, 78758, 78804, 78972, 78974, 79506, 79724, 79776,
  79778, 79922, 80192, 80214, 80376, 80378, 80432, 80576, 80664, 80934, 81312, 81636,
  82298, 82478, 82808, 83270, 83978, 83988, 84620, 85038, 85058, 85236, 85308, 85556,
  85608, 85824, 85868, 86102, 86418, 86420, 86910, 87414, 87866, 118100, 118106, 118430,
  118572, 118826, 119090, 119144, 119358, 119576, 120282, 120548, 120584, 120678, 121562, 121580,
  121898, 122174, 122204, 122474]

private def stableUnit : ℕ := 24017992092242029141583469623257476250620510847838477538771699341911904958955733160066300124

private def quadratic (s v w : ℕ) : ℕ :=
  if s = 2 then
    609351618462866137993606445585064867237271889375207477239 * w +
    3 ^ (v + 1) * 961580236976229999880452953485759711994578827108184605146 * w ^ 2
  else
    1261287283420377412914036097742445668824412741718405308875 * w +
    3 ^ (v + 1) * 442784969388058838300874819762050216782873598636877111710 * w ^ 2

/-- The next full interval has a low digit witness in each listed class. -/
def H1 : Prop :=
  ∀ n : ℕ, 63034217010 ≤ n → n ≤ 83954923415 → n % 1062882 ∈ classes →
    ∃ i < 64, 2 ^ n / 3 ^ i % 3 = 2

/-- An enlarged interval of free parts, for the two shifts. -/
def H2 : Prop :=
  ∀ s v w : ℕ, (s = 2 ∨ s = 8) → 9 ≤ v → 1594000 < w → w ≤ 3200000 →
    (∀ i < 160, 2 ^ (s + 2 * (3 ^ v * w)) / 3 ^ i % 3 ≠ 2) →
    (∀ i < min (v + 1) 192, (2 ^ s * stableUnit * w) / 3 ^ i % 3 ≠ 2) →
    (∀ i < min (2 * v + 1) 120, quadratic s v w / 3 ^ i % 3 ≠ 2) → False

/-- The remaining exponents have both free parts above the enlarged bound. -/
def H3 : Prop :=
  ∀ n : ℕ, 83954923415 < n → n % 1062882 ∈ classes →
    let v2 := padicValNat 3 ((n - 2) / 2)
    let w2 := (n - 2) / 2 / 3 ^ v2
    let v8 := padicValNat 3 ((n - 8) / 2)
    let w8 := (n - 8) / 2 / 3 ^ v8
    3200000 < w2 →
    3200000 < w8 →
    (∀ i < 512, 2 ^ n / 3 ^ i % 3 ≠ 2) →
    (1 ≤ v2 → ∀ i < min (2 * v2 + 1) 120,
      (609351618462866137993606445585064867237271889375207477239 * w2 +
       3 ^ (v2 + 1) * 961580236976229999880452953485759711994578827108184605146 * w2 ^ 2) / 3 ^ i % 3 ≠ 2) →
    (5 ≤ v8 → ∀ i < min (2 * v8 + 1) 120,
      (1261287283420377412914036097742445668824412741718405308875 * w8 +
       3 ^ (v8 + 1) * 442784969388058838300874819762050216782873598636877111710 * w8 ^ 2) / 3 ^ i % 3 ≠ 2) →
    (∀ i < 72, (2 ^ n / 3 ^ (Nat.log 3 (2 ^ n) - 71)) / 3 ^ i % 3 ≠ 2) →
    (∀ i < 32, 2 ^ n / 3 ^ (Nat.log 3 (2 ^ n) / 2 + i) % 3 ≠ 2) →
    (1 ≤ v2 → ∀ i < min (v2 + 1) 192, (2 ^ 2 * stableUnit * w2) / 3 ^ i % 3 ≠ 2) →
    (5 ≤ v8 → ∀ i < min (v8 + 1) 192, (2 ^ 8 * stableUnit * w8) / 3 ^ i % 3 ≠ 2) →
    (∀ i < 64, 2 ^ n / 3 ^ (Nat.log 3 (2 ^ n) / 4 + i) % 3 ≠ 2) →
    (∀ i < 64, 2 ^ n / 3 ^ (3 * Nat.log 3 (2 ^ n) / 4 + i) % 3 ≠ 2) →
    2 * (2 ^ n % 3 ^ (Nat.log 3 (2 ^ n) - 35)) < 3 ^ (Nat.log 3 (2 ^ n) - 35) →
    2 ∈ Nat.digits 3 (2 ^ n)

private theorem classes_even {r : ℕ} (hr : r ∈ classes) : r % 2 = 0 := by
  rw [← List.take_append_drop 56 classes, List.mem_append] at hr
  rcases hr with hr | hr
  · have h : (classes.take 56).all (fun c => c % 2 == 0) = true := by decide +kernel
    exact beq_iff_eq.mp (List.all_eq_true.mp h _ hr)
  · have h : (classes.drop 56).all (fun c => c % 2 == 0) = true := by decide +kernel
    exact beq_iff_eq.mp (List.all_eq_true.mp h _ hr)

private theorem decomposed {s n : ℕ} (hs : s ≤ n) (hse : s % 2 = 0) (hne : n % 2 = 0) :
    let v := padicValNat 3 ((n - s) / 2)
    let w := (n - s) / 2 / 3 ^ v
    s + 2 * (3 ^ v * w) = n := by
  dsimp only
  rw [Nat.mul_div_cancel' pow_padicValNat_dvd]
  omega

theorem main : H1 → H2 → H3 → OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R1_H1_R2_H1_R1_H3_R1_H2_R1.H4 := by
  intro hBound hFamily hRest n hlo hclass
  change n % 1062882 ∈ classes at hclass
  dsimp only
  intro hw2 hw8 hlow hquad2 hquad8 htop hmiddle hstable2 hstable8 hquarter hthreequarter hgap
  by_cases hhi : n ≤ 83954923415
  · obtain ⟨i, hi, hd⟩ := hBound n (by omega) hhi hclass
    exact (hlow i (by omega) hd).elim
  have heven : n % 2 = 0 := by
    have hr := classes_even hclass
    omega
  have shifted (s : ℕ) (hs : s ≤ 8) (hse : s % 2 = 0) :
      let v := padicValNat 3 ((n - s) / 2)
      let w := (n - s) / 2 / 3 ^ v
      1594000 < w → w ≤ 3200000 →
      (5 ≤ v → ∀ i < min (v + 1) 192, (2 ^ s * stableUnit * w) / 3 ^ i % 3 ≠ 2) →
      (5 ≤ v → ∀ i < min (2 * v + 1) 120, quadratic s v w / 3 ^ i % 3 ≠ 2) →
      (s = 2 ∨ s = 8) → False := by
    dsimp only
    intro hwlo hwhi hstable hquad hshift
    have heq := decomposed (s := s) (n := n) (by omega) hse heven
    dsimp only at heq
    have hv : 9 ≤ padicValNat 3 ((n - s) / 2) := by
      by_contra! hsv
      have hpow : 3 ^ padicValNat 3 ((n - s) / 2) ≤ 3 ^ 8 :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have hmul := Nat.mul_le_mul hpow hwhi
      have hn : n ≤ 8 + 2 * (3 ^ 8 * 3200000) := by omega
      norm_num at hn
      omega
    exact hFamily s _ _ hshift hv hwlo hwhi (by rw [heq]; exact hlow) (hstable (by omega)) (hquad (by omega))
  by_cases hsmall2 : (n - 2) / 2 / 3 ^ padicValNat 3 ((n - 2) / 2) ≤ 3200000
  · apply False.elim
    apply shifted 2 (by decide) (by decide) hw2 hsmall2 _ _ (Or.inl rfl)
    · intro hv
      exact hstable2 (by omega)
    · intro hv
      simpa [quadratic] using hquad2 (by omega)
  by_cases hsmall8 : (n - 8) / 2 / 3 ^ padicValNat 3 ((n - 8) / 2) ≤ 3200000
  · apply False.elim
    apply shifted 8 (by decide) (by decide) hw8 hsmall8 hstable8 _ (Or.inr rfl)
    intro hv
    simpa only [quadratic, if_neg (by decide : (8 : ℕ) ≠ 2)] using hquad8 hv
  by_contra hnone
  apply hnone
  exact hRest n (by omega) hclass (Nat.lt_of_not_ge hsmall2) (Nat.lt_of_not_ge hsmall8)
    (fun i _ hd => hnone (digitTwo hd)) hquad2 hquad8 htop hmiddle hstable2 hstable8
    hquarter hthreequarter hgap

end OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R1_H1_R2_H1_R1_H3_R1_H2_R1_H4_R1
