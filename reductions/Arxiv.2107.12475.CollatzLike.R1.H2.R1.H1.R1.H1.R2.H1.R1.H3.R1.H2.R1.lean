import OMAReductions.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R1_H1_R2_H1_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
The two bounded intervals cover all listed classes through 63034217009.
Above that cutoff, use the stable coefficient of the linear term around
exponents 2 and 8, a longer low window, and two quarter-position windows.
-/

namespace OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R1_H1_R2_H1_R1_H3_R1_H2_R1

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

/-- Bounded exponents have a witness among their first 64 ternary digits. -/
def H1 : Prop :=
  ∀ n : ℕ, 21192804198 ≤ n → n ≤ 42113510603 → n % 1062882 ∈ classes →
    ∃ i < 64, 2 ^ n / 3 ^ i % 3 = 2

/-- The next full interval of length two times three to the twenty-first power. -/
def H2 : Prop :=
  ∀ n : ℕ, 42113510604 ≤ n → n ≤ 63034217009 → n % 1062882 ∈ classes →
    ∃ i < 64, 2 ^ n / 3 ^ i % 3 = 2

/-- Digits in the linear range above a shifted valuation depend on a stable unit. -/
def H3 : Prop :=
  ∀ s v w i : ℕ, 2 ^ s < 3 ^ (v + 1) → i < min (v + 1) 192 →
    (2 ^ s * stableUnit * w) / 3 ^ i % 3 = 2 →
    2 ∈ Nat.digits 3 (2 ^ (s + 2 * (3 ^ v * w)))

/-- Above the cutoff, apply the longer windows and the stable-unit exclusions. -/
def H4 : Prop :=
  ∀ n : ℕ, 63034217009 < n → n % 1062882 ∈ classes →
    let v2 := padicValNat 3 ((n - 2) / 2)
    let w2 := (n - 2) / 2 / 3 ^ v2
    let v8 := padicValNat 3 ((n - 8) / 2)
    let w8 := (n - 8) / 2 / 3 ^ v8
    1594000 < w2 →
    1594000 < w8 →
    (∀ i < 160, 2 ^ n / 3 ^ i % 3 ≠ 2) →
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

section Helpers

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

end Helpers

theorem main : H1 → H2 → H3 → H4 → OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R1_H1_R2_H1_R1_H3_R1.H2 := by
  intro first second stable remaining n hlo hclasses
  dsimp only
  intro hw2 hw8 hlow hv2 hv8 htop hmiddle hgap
  by_cases h_first : n ≤ 42113510603
  · obtain ⟨i, hi, hd⟩ := first n hlo h_first hclasses
    exact (hlow i (by omega) hd).elim
  by_cases h_second : n ≤ 63034217009
  · obtain ⟨i, hi, hd⟩ := second n (by omega) h_second hclasses
    exact (hlow i (by omega) hd).elim
  · by_contra hnone
    have hmiss (i : ℕ) : 2 ^ n / 3 ^ i % 3 ≠ 2 := fun hd => hnone (digitTwo hd)
    have hr := classes_even hclasses
    have heven : n % 2 = 0 := by omega
    have shifted (s : ℕ) (hs : s ≤ 8) (hse : s % 2 = 0) :
        let v := padicValNat 3 ((n - s) / 2)
        let w := (n - s) / 2 / 3 ^ v
        2 ^ s < 3 ^ (v + 1) →
        ∀ i < min (v + 1) 192, (2 ^ s * stableUnit * w) / 3 ^ i % 3 ≠ 2 := by
      dsimp only
      intro hsmall i hi hd
      apply hnone
      rw [← decomposed (s := s) (n := n) (by omega) hse heven]
      exact stable s _ _ i hsmall hi hd
    have powBound {a k v : ℕ} (ha : a < 3 ^ k) (hv : k ≤ v + 1) : a < 3 ^ (v + 1) :=
      ha.trans_le (Nat.pow_le_pow_right (by decide) hv)
    exact hnone (remaining n (by omega) hclasses hw2 hw8
      (fun i _ => hmiss i) hv2 hv8 htop hmiddle
      (fun hv => shifted 2 (by decide) (by decide) (powBound (k := 2) (by decide) (by omega)))
      (fun hv => shifted 8 (by decide) (by decide) (powBound (k := 6) (by decide) (by omega)))
      (fun i _ => hmiss _) (fun i _ => hmiss _) hgap)

end OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R1_H1_R2_H1_R1_H3_R1_H2_R1
