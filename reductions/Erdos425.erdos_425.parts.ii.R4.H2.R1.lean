import OMAReductions.R_Erdos425_erdos_425_parts_ii_R4

namespace OMA.R_Erdos425_erdos_425_parts_ii_R4_H2_R1

open Finset Filter Erdos425
open OMA.R_Erdos425_erdos_425_parts_ii_R4


-- A high-girth graph on rough numbers in a hyperbolic strip.
-- The first coordinate has no prime factor smaller than the second.
def H1 : Prop :=
  ∀ r : ℕ, 4 ≤ r → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ S : Finset (ℕ × ℕ),
    (∀ e ∈ S, e.2.Prime ∧ 2 * ((n : ℝ) ^ (((r : ℝ) - 1) / (2 * r))) < e.2 ∧ 1 < e.1 ∧
      e.2 ≤ e.1.minFac ∧ e.1 * e.2 ≤ n) →
    (∀ k : ℕ, 2 ≤ k → k ≤ r → ∀ x y : Fin k → ℕ, x.Injective → y.Injective →
      (∀ i, (x i, y i) ∈ S ∧ (x (finRotate k i), y i) ∈ S) → False) →
    (S.card : ℝ) ≤ C * ((n : ℝ) ^ (((r : ℝ) + 1) / (2 * r)))

-- Three nonunit factors. The middle prime is the least prime of the
-- remaining quotient, and adjoining it crosses the small divisor cutoff.
def H2 : Prop :=
  ∀ r : ℕ, 4 ≤ r → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ B : Finset ℕ, RProductsDistinct r B →
    (∀ a ∈ B, n / 2 < a ∧ a ≤ n ∧ ∃ d p b : ℕ,
      a = d * (b * p) ∧ 1 < d ∧ p.Prime ∧ 1 < b ∧ p ≤ b.minFac ∧
      2 * (d : ℝ) < ((n : ℝ) ^ (((r : ℝ) - 1) / (2 * r))) ∧ 2 * ((n : ℝ) ^ (((r : ℝ) - 1) / (2 * r))) < (d : ℝ) * p ∧
      2 * ((n : ℝ) ^ (((r : ℝ) + 1) / (2 * r))) < (b : ℝ) * p ∧ 2 * (b : ℝ) < ((n : ℝ) ^ (((r : ℝ) + 1) / (2 * r)))) →
    (B.card : ℝ) ≤ C * ((n : ℝ) ^ (((r : ℝ) + 1) / (2 * r)))

theorem main : H1 → H2 → OMA.R_Erdos425_erdos_425_parts_ii_R4.H2 := by
  classical
  intro h₁ h₂ r hr
  obtain ⟨C, hC, hc⟩ := h₁ r hr
  obtain ⟨D, hD, hd⟩ := h₂ r hr
  refine ⟨C + D + 2 * r, by positivity, ?_⟩
  filter_upwards [hc, hd, eventually_ge_atTop 1] with n hgraph htr hn
  intro A hA hR h
  change (A.card : ℝ) ≤ _ * ((n : ℝ) ^ (((r : ℝ) + 1) / (2 * r)))
  obtain ⟨P, hp, ey, ew, en⟩ := exps r n (by omega) hn
  have hw : 1 ≤ ((n : ℝ) ^ (((r : ℝ) - 1) / (2 * r))) := by rw [ew]; exact one_le_pow₀ hp
  have hy : 1 ≤ ((n : ℝ) ^ (((r : ℝ) + 1) / (2 * r))) := by rw [ey]; exact one_le_pow₀ hp
  have hwy : ((n : ℝ) ^ (((r : ℝ) - 1) / (2 * r))) * ((n : ℝ) ^ (((r : ℝ) + 1) / (2 * r))) = n := by
    rw [ew, ey, ← pow_add, show r - 1 + (r + 1) = 2 * r by omega, ← en]
  have split : ∀ a ∈ A, ∃ d p b : ℕ,
      a = d * (b * p) ∧ 1 ≤ d ∧ p.Prime ∧ 1 < b ∧ p ≤ b.minFac ∧
      2 * (d : ℝ) < ((n : ℝ) ^ (((r : ℝ) - 1) / (2 * r))) ∧ 2 * ((n : ℝ) ^ (((r : ℝ) - 1) / (2 * r))) < (d : ℝ) * p ∧
      2 * ((n : ℝ) ^ (((r : ℝ) + 1) / (2 * r))) < (b : ℝ) * p ∧ 2 * (b : ℝ) < ((n : ℝ) ^ (((r : ℝ) + 1) / (2 * r))) := by
    intro a ha
    obtain ⟨ha0, han⟩ := mem_Icc.mp (hA ha)
    let T := a.divisors.filter fun (t : ℕ) => (t : ℝ) ≤ 2 * ((n : ℝ) ^ (((r : ℝ) - 1) / (2 * r)))
    have ht : 1 ∈ T := mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨one_dvd _, by omega⟩, by push_cast; linarith⟩
    let d := T.max' ⟨1, ht⟩
    have hd1 : 1 ≤ d := le_max' _ _ ht
    obtain ⟨hm, hds⟩ := mem_filter.mp (T.max'_mem ⟨1, ht⟩)
    have hdv : d ∣ a := (Nat.mem_divisors.mp hm).1
    let q := a / d
    have he : a = d * q := (Nat.mul_div_cancel' hdv).symm
    have hq : 2 * ((n : ℝ) ^ (((r : ℝ) + 1) / (2 * r))) < (q : ℝ) :=
      lt_of_not_ge fun hh => (h a ha).2.2.1 ⟨d, hdv, hds, hh⟩
    have hq1 : 1 < q := by exact_mod_cast (show (1 : ℝ) < q by linarith)
    let p := q.minFac
    have hprime : p.Prime := Nat.minFac_prime (by omega : q ≠ 1)
    have hpq : p ∣ q := Nat.minFac_dvd _
    have hpA : p ∣ a := dvd_trans hpq (he ▸ dvd_mul_left q d : q ∣ a)
    have hpy : (p : ℝ) ≤ ((n : ℝ) ^ (((r : ℝ) + 1) / (2 * r))) := (h a ha).2.1 p hprime hpA
    have hcross : 2 * ((n : ℝ) ^ (((r : ℝ) - 1) / (2 * r))) < (d : ℝ) * p := by
      by_contra! hh
      have hmem : d * p ∈ T := mem_filter.mpr ⟨Nat.mem_divisors.mpr
        ⟨by rw [he]; exact mul_dvd_mul_left d hpq, by omega⟩, by push_cast; exact hh⟩
      have hle : d * p ≤ d := le_max' _ _ hmem
      exact (not_lt_of_ge hle) (by simpa using Nat.mul_lt_mul_of_pos_left hprime.one_lt (show 0 < d from hd1))
    obtain ⟨b, hb⟩ := hpq
    rw [mul_comm] at hb
    have hb1 : 1 < b := by
      by_contra! hle
      have : q ≤ p := hb.trans_le (by simpa using Nat.mul_le_mul_right p hle)
      have : (q : ℝ) ≤ p := by exact_mod_cast this
      linarith
    have hmin : p ≤ b.minFac := Nat.minFac_le_of_dvd
      (Nat.minFac_prime (by omega : b ≠ 1)).two_le
      (dvd_trans (Nat.minFac_dvd b) (by rw [hb]; exact dvd_mul_right _ _))
    have hprod : (d : ℝ) * q ≤ ((n : ℝ) ^ (((r : ℝ) - 1) / (2 * r))) * ((n : ℝ) ^ (((r : ℝ) + 1) / (2 * r))) := by
      rw [hwy]; exact_mod_cast he.symm.trans_le han
    refine ⟨d, p, b, by rw [← hb, ← he], hd1, hprime, hb1, hmin, ?_, hcross,
      by rw [hb] at hq; push_cast at hq; exact hq, ?_⟩
    · apply lt_of_mul_lt_mul_right _ (show 0 ≤ ((n : ℝ) ^ (((r : ℝ) + 1) / (2 * r))) by linarith)
      have hdpos : (0 : ℝ) < d := by exact_mod_cast hd1
      linarith [mul_lt_mul_of_pos_left hq hdpos]
    · rw [hb] at hprod
      push_cast at hprod
      apply lt_of_mul_lt_mul_left _ (show 0 ≤ ((n : ℝ) ^ (((r : ℝ) - 1) / (2 * r))) by linarith)
      linarith [mul_lt_mul_of_pos_right hcross (show (0 : ℝ) < b by positivity)]
  choose! d p b hs using split
  let B := A.filter fun a => d a = 1
  let F := A.filter fun a => d a ≠ 1
  have hf := htr F (rpd_sub (filter_subset _ _) hR) (by
    intro a ha
    obtain ⟨ha, hne⟩ := mem_filter.mp ha
    obtain ⟨he, hd1, rest⟩ := hs a ha
    exact ⟨(h a ha).1, (mem_Icc.mp (hA ha)).2, d a, p a, b a, he, by omega, rest⟩)
  have hb : (B.card : ℝ) ≤ (C + 2 * r) * ((n : ℝ) ^ (((r : ℝ) + 1) / (2 * r))) := by
    by_cases small : B.card < 2 * r
    · have hle : (B.card : ℝ) ≤ 2 * r := by exact_mod_cast small.le
      nlinarith [mul_nonneg hC.le (show 0 ≤ ((n : ℝ) ^ (((r : ℝ) + 1) / (2 * r))) by linarith)]
    have spec : ∀ a ∈ B, a = b a * p a ∧ (p a).Prime ∧ 2 * ((n : ℝ) ^ (((r : ℝ) - 1) / (2 * r))) < p a ∧
        1 < b a ∧ p a ≤ (b a).minFac := by
      intro a ha
      obtain ⟨ha, he⟩ := mem_filter.mp ha
      obtain ⟨eq, _, pr, hb1, hm, _, hc', _⟩ := hs a ha
      simp only [he, Nat.cast_one, one_mul] at eq hc'
      exact ⟨eq, pr, hc', hb1, hm⟩
    have dv : ∀ a ∈ B, p a ∣ a := fun a ha =>
      dvd_of_mul_left_eq _ (spec a ha).1.symm
    let g := fun a => (a / p a, p a)
    have recov : ∀ a ∈ B, (g a).1 * (g a).2 = a :=
      fun a ha => Nat.div_mul_cancel (dv a ha)
    have inj : Set.InjOn g (B : Set ℕ) := by
      intro a ha c hc' eq
      exact (recov a ha).symm.trans (by rw [eq, recov c hc'])
    have bound := hgraph (B.image g) (by
      intro e he
      obtain ⟨a, ha, rfl⟩ := mem_image.mp he
      obtain ⟨eq, pr, hw', hb1, hm⟩ := spec a ha
      have fst : (g a).1 = b a := Nat.eq_of_mul_eq_mul_right pr.pos
        ((recov a ha).trans eq)
      rw [recov a ha, fst]
      exact ⟨pr, hw', hb1, hm, (mem_Icc.mp (hA (mem_filter.mp ha).1)).2⟩)
      (rpd_image_noCyc (by omega) (by omega) (rpd_sub (filter_subset _ _) hR) dv)
    rw [card_image_of_injOn inj] at bound
    exact bound.trans (mul_le_mul_of_nonneg_right (by simp) (by linarith))
  have count : B.card + F.card = A.card := card_filter_add_card_filter_not (s := A) (fun a => d a = 1)
  rw [← count, Nat.cast_add]
  linarith

end OMA.R_Erdos425_erdos_425_parts_ii_R4_H2_R1
