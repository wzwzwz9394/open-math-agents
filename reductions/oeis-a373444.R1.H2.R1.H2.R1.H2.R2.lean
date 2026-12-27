import OMAReductions.R_oeis_a373444_R1_H2_R1_H2_R1

/-!
Reduction oeis-a373444.R1.H2.R1.H2.R1.H2.R2 of step oeis-a373444.R1.H2.R1.H2.R1.H2.
Splits the remaining condition `n % 3 ≠ 1` into its two true residue classes `n % 3 = 0`
and `n % 3 = 2`, proving distinct structural facts in each branch:
* `polygonal_mod_three`: every heptagonal number `polygonal k` satisfies `polygonal k % 3 = 0 ↔ k % 3 = 0`
  and `polygonal k % 3 = 0 ∨ polygonal k % 3 = 1`.
* H1 (`n % 3 = 0`, hence `n % 9 = 3 ∨ n % 9 = 6`): proves `scale_three_practical`
  (`IsPractical (2^a * 5^b * 3)` for `a ≥ 2`), `smooth_three_witness` (via `pracMul`),
  and the even-multiple-of-3 permutation lemma `root_six`
  (`∀ a b r, ∃ t < 2^a * 5^b, r ≡ polygonal (6 * t) [MOD 2^a * 5^b]`), adding the stronger
  `2^a * 5^b * 3` non-coverage constraint for every `k` with `polygonal k < n`.
* H2 (`n % 3 = 2`, hence `n % 9 = 2 ∨ n % 9 = 5 ∨ n % 9 = 8`): proves that for every `k` with
  `polygonal k ≤ n`, `¬ 3 ∣ n - polygonal k` (no representation `n - polygonal k` can be divisible by 3).
-/

namespace OMA.R_oeis_a373444_R1_H2_R1_H2_R1_H2_R2

open OMA.S_oeis_a373444 OMA.R_oeis_a373444_R1_H2_R1 OMA.R_oeis_a373444_R1_H2_R1_H2_R1

private lemma polygonal_mod_three_cases (k : ℕ) :
    (k % 3 = 0 → polygonal k % 3 = 0) ∧ (k % 3 ≠ 0 → polygonal k % 3 = 1) := by
  have hk : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  have h2 : 2 * polygonal k = k * (5 * k - 3) := by
    unfold polygonal
    have heven : 2 ∣ k * (5 * k - 3) := by
      by_cases h : k = 0
      · simp [h]
      · rcases Nat.even_or_odd k with he | ho
        · obtain ⟨t, ht⟩ := he; exact ⟨t * (5 * k - 3), by rw [ht]; ring⟩
        · obtain ⟨t, ht⟩ := ho
          have : 5 * k - 3 = 2 * (5 * t + 1) := by omega
          exact ⟨k * (5 * t + 1), by rw [this]; ring⟩
    exact Nat.mul_div_cancel' heven
  have hmul : 2 * (polygonal k % 3) % 3 = (k * (5 * k - 3)) % 3 := by
    have := congrArg (· % 3) h2
    omega
  constructor
  · intro h0
    have hq : k = 3 * (k / 3) := by omega
    have : (k * (5 * k - 3)) % 3 = 0 := by rw [hq]; simp [Nat.mul_mod]
    omega
  · intro hne
    rcases hk with h0 | h1 | h2k
    · exact absurd h0 hne
    · have hq : k = 3 * (k / 3) + 1 := by omega
      have hsub : 5 * k - 3 = 3 * (5 * (k / 3)) + 2 := by omega
      have : (k * (5 * k - 3)) % 3 = 2 := by
        rw [hsub, hq]
        simp [Nat.mul_mod, Nat.add_mod]
      omega
    · have hq : k = 3 * (k / 3) + 2 := by omega
      have hsub : 5 * k - 3 = 3 * (5 * (k / 3) + 2) + 1 := by omega
      have : (k * (5 * k - 3)) % 3 = 2 := by
        rw [hsub, hq]
        simp [Nat.mul_mod, Nat.add_mod]
      omega

private lemma sixIndex (t : ℕ) : polygonal (6 * t) = 9 * t * (10 * t - 1) := by
  unfold polygonal
  have : 5 * (6 * t) - 3 = 3 * (10 * t - 1) := by omega
  rw [this]
  have heq : 6 * t * (3 * (10 * t - 1)) = 2 * (9 * t * (10 * t - 1)) := by ring
  rw [heq, Nat.mul_div_cancel_left _ (by decide)]

private lemma sixIndex_add (t : ℕ) : polygonal (6 * t) + 9 * t = 90 * t * t := by
  rw [sixIndex]
  by_cases h : t = 0
  · simp [h]
  · have e := congrArg (fun z => 9 * t * z) (Nat.sub_add_cancel (by omega : 1 ≤ 10 * t))
    nlinarith only [e]

private lemma root_six (a b r : ℕ) :
    ∃ t < 2 ^ a * 5 ^ b, r ≡ polygonal (6 * t) [MOD 2 ^ a * 5 ^ b] := by
  let m := 2 ^ a * 5 ^ b
  have hm : 0 < m := by dsimp [m]; positivity
  let F (x : Fin m) : Fin m := ⟨polygonal (6 * x.val) % m, Nat.mod_lt _ hm⟩
  have hinj : Function.Injective F := by
    intro x y h
    have he : polygonal (6 * x.val) ≡ polygonal (6 * y.val) [MOD m] := congrArg Fin.val h
    by_cases hz : x.val + y.val = 0
    · apply Fin.ext; omega
    let c := 10 * (x.val + y.val) - 1
    have ec : c + 1 = 10 * (x.val + y.val) := Nat.sub_add_cancel (by omega)
    have c2 : Nat.Coprime 2 c :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by omega)
    have c5 : Nat.Coprime 5 c :=
      (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).2 (by omega)
    have cc : Nat.Coprime m c := (c2.pow_left a).mul_left (c5.pow_left b)
    have c9 : Nat.Coprime m 9 := by
      have h29 : Nat.Coprime 2 9 := by decide
      have h59 : Nat.Coprime 5 9 := by decide
      exact (h29.pow_left a).mul_left (h59.pow_left b)
    have c9c : Nat.Coprime m (9 * c) := c9.mul_right cc
    have hx : (9 * c) * x.val = polygonal (6 * x.val) + 90 * x.val * y.val := by
      nlinarith only [congrArg (fun z => 9 * z * x.val) ec, sixIndex_add x.val]
    have hy : (9 * c) * y.val = polygonal (6 * y.val) + 90 * x.val * y.val := by
      nlinarith only [congrArg (fun z => 9 * z * y.val) ec, sixIndex_add y.val]
    have hxy : (9 * c) * x.val ≡ (9 * c) * y.val [MOD m] := by
      rw [hx, hy]; exact he.add_right _
    apply Fin.ext
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] using
      Nat.ModEq.cancel_left_of_coprime c9c hxy
  obtain ⟨t, ht⟩ := (Finite.surjective_of_injective hinj) ⟨r % m, Nat.mod_lt _ hm⟩
  exact ⟨t.val, t.isLt, (congrArg Fin.val ht).symm⟩

private lemma scale_three_practical (a b : ℕ) (ha : 2 ≤ a) :
    IsPractical (2 ^ a * 5 ^ b * 3) := by
  have hp : IsPractical (2 ^ a * 5 ^ b) := scale_practical a b ha
  have h4 : 4 ≤ 2 ^ a := Nat.pow_le_pow_right (n := 2) (by decide) ha
  have hm : 4 ≤ 2 ^ a * 5 ^ b := h4.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have hs : 2 ^ a * 5 ^ b ≤ ∑ d ∈ (2 ^ a * 5 ^ b).divisors, d := Finset.single_le_sum
    (f := fun d : ℕ => d) (fun d _ => Nat.zero_le d) (Nat.mem_divisors.mpr ⟨dvd_rfl, hp.1.ne'⟩)
  exact pracMul hp (by decide) (by omega)

private lemma smooth_three_witness (n a b k : ℕ) (ha : 2 ≤ a) (hk : polygonal k < n)
    (hd : (2 ^ a * 5 ^ b * 3) ∣ n - polygonal k)
    (hs : n - polygonal k ≤ (2 ^ a * 5 ^ b * 3) * ((∑ d ∈ (2 ^ a * 5 ^ b * 3).divisors, d) + 1)) :
    IsRepresentable n := by
  set q := 2 ^ a * 5 ^ b * 3
  have hq : IsPractical q := scale_three_practical a b ha
  obtain ⟨r, hr⟩ := hd
  have hr_pos : 0 < r := by
    by_contra h0
    have : r = 0 := by omega
    rw [this, mul_zero] at hr
    omega
  have hr_le : r ≤ (∑ d ∈ q.divisors, d) + 1 :=
    Nat.le_of_mul_le_mul_left (by rwa [← hr]) hq.1
  exact ⟨q * r, k, pracMul hq hr_pos hr_le, by omega⟩

/-- Multiple-of-3 branch: adds n % 9 ∈ {3, 6}, the 2^a*5^b*3 non-coverage constraint, and root_six. -/
def H1 : Prop :=
  ∀ n : ℕ, 10 ^ 8 ≤ n → ¬ 9 ∣ n → n % 49 ≠ 1 → n % 3 = 0 → (n % 9 = 3 ∨ n % 9 = 6) →
    (∀ d : ℕ, 7 ≤ d → 10 * d ^ 4 ≤ n → ¬ d ^ 2 ∣ 40 * n + 9) →
    (∀ a b k : ℕ, 2 ≤ a → polygonal k < n →
      (2 ^ a * 5 ^ b) ∣ n - polygonal k →
      (2 ^ a * 5 ^ b) * ((∑ d ∈ (2 ^ a * 5 ^ b).divisors, d) + 1) < n - polygonal k) →
    (∀ a b k : ℕ, 2 ≤ a → polygonal k < n →
      (2 ^ a * 5 ^ b * 3) ∣ n - polygonal k →
      (2 ^ a * 5 ^ b * 3) * ((∑ d ∈ (2 ^ a * 5 ^ b * 3).divisors, d) + 1) < n - polygonal k) →
    (∀ a b : ℕ, ∃ t < 2 ^ a * 5 ^ b, n ≡ polygonal (6 * t) [MOD 2 ^ a * 5 ^ b] ∧
      3 ∣ polygonal (6 * t)) →
    IsRepresentable n

/-- Remainder-2-mod-3 branch: adds n % 9 ∈ {2, 5, 8} and proves 3 never divides n - polygonal k. -/
def H2 : Prop :=
  ∀ n : ℕ, 10 ^ 8 ≤ n → ¬ 9 ∣ n → n % 49 ≠ 1 → n % 3 = 2 →
    (n % 9 = 2 ∨ n % 9 = 5 ∨ n % 9 = 8) →
    (∀ k : ℕ, polygonal k ≤ n → ¬ 3 ∣ n - polygonal k) →
    (∀ d : ℕ, 7 ≤ d → 10 * d ^ 4 ≤ n → ¬ d ^ 2 ∣ 40 * n + 9) →
    (∀ a b k : ℕ, 2 ≤ a → polygonal k < n →
      (2 ^ a * 5 ^ b) ∣ n - polygonal k →
      (2 ^ a * 5 ^ b) * ((∑ d ∈ (2 ^ a * 5 ^ b).divisors, d) + 1) < n - polygonal k) →
    IsRepresentable n

theorem main : H1 → H2 → OMA.R_oeis_a373444_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn h9 h49 hne1 hsq hcov
  have hmod3 : n % 3 = 0 ∨ n % 3 = 2 := by omega
  rcases hmod3 with h0 | h2m
  · by_contra hbad
    have hn9 : n % 9 = 3 ∨ n % 9 = 6 := by omega
    have hcov3 : ∀ a b k : ℕ, 2 ≤ a → polygonal k < n →
        (2 ^ a * 5 ^ b * 3) ∣ n - polygonal k →
        (2 ^ a * 5 ^ b * 3) * ((∑ d ∈ (2 ^ a * 5 ^ b * 3).divisors, d) + 1) < n - polygonal k := by
      intro a b k ha hk hd
      exact lt_of_not_ge (fun hle => hbad (smooth_three_witness n a b k ha hk hd hle))
    have hroots : ∀ a b : ℕ, ∃ t < 2 ^ a * 5 ^ b, n ≡ polygonal (6 * t) [MOD 2 ^ a * 5 ^ b] ∧
        3 ∣ polygonal (6 * t) := by
      intro a b
      obtain ⟨t, ht, hmod⟩ := root_six a b n
      have h3p : 3 ∣ polygonal (6 * t) := by
        have := (polygonal_mod_three_cases (6 * t)).1 (by omega)
        exact Nat.dvd_of_mod_eq_zero this
      exact ⟨t, ht, hmod, h3p⟩
    exact hbad (h1 n hn h9 h49 h0 hn9 hsq hcov hcov3 hroots)
  · have hn9 : n % 9 = 2 ∨ n % 9 = 5 ∨ n % 9 = 8 := by omega
    have hndvd3 : ∀ k : ℕ, polygonal k ≤ n → ¬ 3 ∣ n - polygonal k := by
      intro k hk hd
      have hpc := polygonal_mod_three_cases k
      by_cases hk3 : k % 3 = 0
      · have hp0 := hpc.1 hk3
        omega
      · have hp1 := hpc.2 hk3
        omega
    exact h2 n hn h9 h49 h2m hn9 hndvd3 hsq hcov

end OMA.R_oeis_a373444_R1_H2_R1_H2_R1_H2_R2
