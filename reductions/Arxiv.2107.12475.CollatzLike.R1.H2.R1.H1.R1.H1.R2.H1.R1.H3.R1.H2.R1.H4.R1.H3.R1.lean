import OMAReductions.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R1_H1_R2_H1_R1_H3_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Split the unbounded remainder at two more half intervals of length `3 ^ 21`.

* `H1`, `H2`: every exponent in `(83954923415, 94415276618]` and in
  `(94415276618, 104875629821]` of a listed class has a digit `2` among its lowest
  `64` ternary digits (a finite computation, checked by exhaustive search).
* `H3`: the exponents above `104875629821`, with all parent restrictions and a low
  window of `1024` digits in place of `512`.
-/

namespace OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R1_H1_R2_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1

open OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R1_H1_R2_H1_R1 (digitTwo)

/-- The listed residue classes modulo `1062882` (same list as the parent). -/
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

/-- The stable unit of the parent reduction. -/
private def stableUnit : ℕ := 24017992092242029141583469623257476250620510847838477538771699341911904958955733160066300124

/-- First half interval: a low digit witness in each listed class. -/
def H1 : Prop :=
  ∀ n : ℕ, 83954923415 < n → n ≤ 94415276618 → n % 1062882 ∈ classes →
    ∃ i < 64, 2 ^ n / 3 ^ i % 3 = 2

/-- Second half interval: a low digit witness in each listed class. -/
def H2 : Prop :=
  ∀ n : ℕ, 94415276618 < n → n ≤ 104875629821 → n % 1062882 ∈ classes →
    ∃ i < 64, 2 ^ n / 3 ^ i % 3 = 2

/-- The remaining exponents, with a low window of `1024` digits. -/
def H3 : Prop :=
  ∀ n : ℕ, 104875629821 < n → n % 1062882 ∈ classes →
    let v2 := padicValNat 3 ((n - 2) / 2)
    let w2 := (n - 2) / 2 / 3 ^ v2
    let v8 := padicValNat 3 ((n - 8) / 2)
    let w8 := (n - 8) / 2 / 3 ^ v8
    3200000 < w2 →
    3200000 < w8 →
    (∀ i < 1024, 2 ^ n / 3 ^ i % 3 ≠ 2) →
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

theorem main : H1 → H2 → H3 → OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R1_H1_R2_H1_R1_H3_R1_H2_R1_H4_R1.H3 := by
  intro hA hB hRest n hlo hclass0
  have hclass : n % 1062882 ∈ classes := hclass0
  dsimp only
  intro hw2 hw8 hlow hquad2 hquad8 htop hmiddle hstable2 hstable8 hquarter hthreequarter hgap
  by_cases h1 : n ≤ 94415276618
  · obtain ⟨i, hi, hd⟩ := hA n hlo h1 hclass
    exact (hlow i (by omega) hd).elim
  by_cases h2 : n ≤ 104875629821
  · obtain ⟨i, hi, hd⟩ := hB n (by omega) h2 hclass
    exact (hlow i (by omega) hd).elim
  by_contra hnone
  exact hnone (hRest n (by omega) hclass hw2 hw8 (fun i _ hd => hnone (digitTwo hd))
    hquad2 hquad8 htop hmiddle hstable2 hstable8 hquarter hthreequarter hgap)

end OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R1_H1_R2_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1
