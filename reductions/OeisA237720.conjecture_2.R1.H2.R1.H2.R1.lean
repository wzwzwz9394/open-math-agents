import OMAReductions.R_OeisA237720_conjecture_2_R1_H2_R1
import Mathlib

/-!
Choose the last prime q with q² ≤ n - 3. If g is the next prime gap,
the residual endpoint x = n - q² is at most 5qg/2. A gap estimate at q
and a two-prime estimate at x then put both primes in the same window.
All bounds are integral, including at the first endpoint n = 124.
-/

namespace OMA.R_OeisA237720_conjecture_2_R1_H2_R1_H2_R1

/-- A cubic bound on gaps between consecutive primes. -/
def H1 : Prop :=
  ∀ q s : ℕ, q.Prime → 11 ≤ q → s.Prime → q < s →
    (∀ t : ℕ, q < t → t < s → ¬ t.Prime) → 2 * (s - q)^3 ≤ q^2

/-- A backward interval of length (4x³)^(1/5) contains two primes. -/
def H2 : Prop :=
  ∀ x : ℕ, 3 ≤ x → ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p < r ∧ r ≤ x ∧
    (x - p)^5 ≤ 4 * x^3

private lemma bracket (n : ℕ) (hn : 123 < n) :
    ∃ q s : ℕ, q.Prime ∧ 11 ≤ q ∧ s.Prime ∧ q < s ∧
      (∀ t : ℕ, q < t → t < s → ¬ t.Prime) ∧ q^2 + 3 ≤ n ∧ n < s^2 + 3 := by
  let S := (Finset.Iic n).filter (fun q : ℕ => q.Prime ∧ q^2 + 3 ≤ n)
  have h11 : 11 ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_Iic.mpr (by omega), by decide, by norm_num; omega⟩
  let q := S.max' ⟨11, h11⟩
  obtain ⟨_, hq, hqn⟩ := Finset.mem_filter.mp (S.max'_mem ⟨11, h11⟩)
  have hnext : ∃ s : ℕ, q < s ∧ s.Prime := Nat.exists_infinite_primes (q + 1)
  let s := Nat.find hnext
  have hs : q < s ∧ s.Prime := Nat.find_spec hnext
  refine ⟨q, s, hq, Finset.le_max' S 11 h11, hs.2, hs.1, ?_, hqn, ?_⟩
  · intro t ht hts hp
    exact (Nat.find_min hnext hts) ⟨ht, hp⟩
  · by_contra! h
    have hsn : s ≤ n := by nlinarith
    have hmem : s ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hsn, hs.2, h⟩
    exact hs.1.not_ge (Finset.le_max' S s hmem)

private lemma residual {q g x : ℕ} (hq : 11 ≤ q) (hg : 0 < g)
    (hc : 2 * g^3 ≤ q^2) (hx : q^2 + x < (q+g)^2 + 3) :
    x ≤ q^2 ∧ 4 * x^3 ≤ (2*q)^5 := by
  have hratio : 5*g ≤ 2*q := by
    by_contra! h
    have hcube := Nat.pow_le_pow_left h.le 3
    nlinarith only [hc, hcube, Nat.mul_le_mul_right (q^2) hq, show 0 < q^2 by positivity]
  have hpad : 2*g^2 + 4 ≤ q*g := by
    by_cases hsmall : g ≤ 2
    · nlinarith [Nat.mul_le_mul_right g hq]
    · nlinarith [Nat.mul_le_mul_right g hratio]
  have hbound : 2*x ≤ 5*q*g := by nlinarith
  constructor
  · nlinarith [Nat.mul_le_mul_left q hratio]
  · have hcube := Nat.pow_le_pow_left hbound 3
    have hgap := Nat.mul_le_mul_left (q^3) hc
    nlinarith only [hcube, hgap, Nat.zero_le (q^5)]

theorem main : H1 → H2 → OMA.R_OeisA237720_conjecture_2_R1_H2_R1.H2 := by
  intro hgap hpair n hn
  obtain ⟨q, s, hq, h11, hs, hqs, hnext, hlow, hhigh⟩ := bracket n hn
  let x := n - q^2
  have he : q^2 + x = n := by unfold x; omega
  have h := hgap q s hq h11 hs hqs hnext
  obtain ⟨hx, hw⟩ := residual (x := x) h11 (Nat.sub_pos_of_lt hqs) h (by
    rw [he, Nat.add_sub_of_le hqs.le]
    exact hhigh)
  obtain ⟨p, r, hp, hr, hpr, hrx, hdist⟩ := hpair x (by omega)
  have hwidth : x - p ≤ 2*q := by
    by_contra! hlt
    exact (Nat.pow_lt_pow_left hlt (by decide : 5 ≠ 0)).not_ge (hdist.trans hw)
  refine ⟨q, p, r, hq, hp, hr, hpr, by omega, by omega, ?_⟩
  nlinarith [show x ≤ p + 2*q by omega]

end OMA.R_OeisA237720_conjecture_2_R1_H2_R1_H2_R1
