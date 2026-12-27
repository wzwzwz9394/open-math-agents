import OMAReductions.R_Erdos1052_erdos_1052_R43_H2_R1

/-! Separation via bounded chain heads and normalized exponent excess. -/

namespace OMA.R_Erdos1052_erdos_1052_R43_H2_R1_H2_R1

open Finset

/-- Uniform separation for supports with at most C chain heads. -/
def H1 : Prop :=
  ∀ C : ℕ, ∃ L : ℕ, ∀ (P : Finset ℕ) (e : ℕ → ℕ),
    (∀ p ∈ P, Nat.Prime p ∧ p ≠ 2 ∧ 0 < e p) →
    (P.filter fun p => (1 + p) / 2 ∉ P).card ≤ C →
    (∏ p ∈ P, (1 + p ^ e p)) < 2 * (∏ p ∈ P, p ^ e p) →
    (L + 1) * (∏ p ∈ P, (1 + p ^ e p)) < L * (2 * (∏ p ∈ P, p ^ e p))

/-- Counting prime factors with multiplicity bounds the number of heads. -/
def H2 : Prop :=
  ∀ (P : Finset ℕ) (e : ℕ → ℕ) (b : ℕ),
    (∀ p ∈ P, Nat.Prime p ∧ p ≠ 2 ∧ 0 < e p) →
    (∏ p ∈ P, (1 + p ^ e p)) ∣ 2 ^ b * (∏ p ∈ P, p ^ e p) →
    3 * P.card + (P.filter fun p => (1 + p) / 2 ∉ P).card ≤
      b + 2 * (∑ p ∈ P, e p) + 1

/-- For large normalized obstructions, bound the surplus twos plus
twice the total excess of the exponents over one. -/
def H3 : Prop :=
  ∃ C N : ℕ, ∀ (P : Finset ℕ) (e : ℕ → ℕ) (k j u d : ℕ),
    (∀ p ∈ P, Nat.Prime p ∧ p ≠ 2 ∧ 0 < e p) →
    N ≤ k → P.card = k + 1 → Odd u → 0 < d → d ≤ 2 ^ j →
    (∏ p ∈ P, (1 + p ^ e p)) = 2 * u * (2 ^ k * 2 ^ j) →
    (∏ p ∈ P, p ^ e p) = u * (2 ^ k * 2 ^ j + d) →
    j + 2 * (∑ p ∈ P, e p) ≤ 2 * P.card + C

lemma normalize_gap {k S M : ℕ} (hs : 0 < S) (hpar : 2 ^ (k + 1) ∣ S)
    (hb' : ∃ b : ℕ, S ∣ 2 ^ b * M) (hlt : S < 2 * M)
    (hbad : 2 ^ (k + 1) * (2 * M - S) ≤ 2 * S) :
    ∃ j u d : ℕ, Odd u ∧ 0 < d ∧ d ≤ 2 ^ j ∧
      S = 2 * u * (2 ^ k * 2 ^ j) ∧ M = u * (2 ^ k * 2 ^ j + d) := by
    obtain ⟨b, hb⟩ := hb'
    obtain ⟨c, hc⟩ := hpar
    have hc0 : c ≠ 0 := by
      intro he
      rw [he, mul_zero] at hc
      omega
    obtain ⟨j, u, hu, hcu⟩ := Nat.exists_eq_two_pow_mul_odd hc0
    have hS : S = 2 * u * (2 ^ k * 2 ^ j) := by
      rw [hc, hcu, pow_succ]
      ring
    have hus : u ∣ S := ⟨2 * (2 ^ k * 2 ^ j), by rw [hS]; ring⟩
    have hcop : u.Coprime (2 ^ b) := Nat.Coprime.pow_right b hu.coprime_two_right
    obtain ⟨w, hw⟩ := hcop.dvd_of_dvd_mul_left (hus.trans hb)
    have hwgt : 2 ^ k * 2 ^ j < w := by
      apply lt_of_not_ge
      intro hle
      apply hlt.not_ge
      rw [hS, hw, ← mul_assoc]
      exact Nat.mul_le_mul_left _ hle
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hwgt.le
    have hM : M = u * (2 ^ k * 2 ^ j + d) := by rw [hw, hd]
    have heq : 2 * M = S + 2 * u * d := by
      rw [hS, hM]
      ring
    have hD : 2 * M - S = 2 * u * d := by omega
    refine ⟨j, u, d, hu, by omega, ?_, hS, hM⟩
    have hu0 : 0 < u := hu.pos
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 2 ^ (k + 1) * (2 * u) by positivity)
    calc
      _ = 2 ^ (k + 1) * (2 * M - S) := by rw [hD, mul_assoc]
      _ ≤ 2 * S := hbad
      _ = _ := by rw [hS, pow_succ]; ring

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R43_H2_R1.H2 := by
  intro sep count excess
  obtain ⟨C, N, bound⟩ := excess
  obtain ⟨L, gap⟩ := sep (C + 1)
  refine ⟨max (N + 1) (2 * L), ?_⟩
  intro P e hp hcard hdiv hlt
  obtain ⟨hn, hl⟩ := max_le_iff.mp hcard
  let S := ∏ p ∈ P, (1 + p ^ e p)
  let M := ∏ p ∈ P, p ^ e p
  change S < 2 * M at hlt
  change 2 * S < 2 ^ P.card * (2 * M - S)
  apply lt_of_not_ge
  intro bad
  obtain ⟨k, hk⟩ : ∃ k : ℕ, P.card = k + 1 := ⟨P.card - 1, by omega⟩
  have par := OMA.R_Erdos1052_erdos_1052_R43_H2_R1.parity P e hp
  rw [hk] at par bad
  have hs : 0 < S := prod_pos fun _ _ => by omega
  obtain ⟨j, u, d, hu, hd, hsmall, hS, hM⟩ := normalize_gap (M := M) hs par hdiv hlt bad
  have he := bound P e k j u d hp (by omega) hk hu hd hsmall hS hM
  have dvd : S ∣ 2 ^ (k + 1 + j) * M := by
    refine ⟨2 ^ k * 2 ^ j + d, ?_⟩
    rw [hS, hM, pow_add, pow_succ]
    ring
  have hc := count P e (k + 1 + j) hp dvd
  have ht : (L + 1) * S < L * (2 * M) := gap P e hp (by omega) hlt
  have eq := congrArg (fun z => L * z) (Nat.sub_add_cancel hlt.le)
  have near : 2 * S < 2 * L * (2 * M - S) := by nlinarith only [ht, eq]
  have hg : ∀ i : ℕ, i < 2 ^ i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ]; omega
  rw [← hk] at bad
  exact near.not_ge ((Nat.mul_le_mul_right _ (hl.trans (hg P.card).le)).trans bad)

end OMA.R_Erdos1052_erdos_1052_R43_H2_R1_H2_R1
