import OMAReductions.R_OeisA262813_conjecture_1_R1_H3_R1
import Mathlib

/-!
# A small-prime sieve for the cube shift

A candidate of the form 8m+1 may first be divided by any square.
It suffices to check the prime divisors of the quotient up to its square
root. A larger prime is forced into the two allowed residue classes by
the product of the smaller factors. A lattice collision then constructs
the binary norm for each prime, including the possible doubled norm.

For nonsquare inputs test the zero shift first. For square inputs the
zero shift is forbidden, but the unit shift always lies strictly between
consecutive squares. Only failures of these tests require a search.
-/

namespace OMA.R_OeisA262813_conjecture_1_R1_H3_R1_H2_R1

private def Good (m : ℕ) : Prop := m % 8 = 1 ∨ m % 8 = 3

/-- Trial division is needed only up to the square root after removing a square. -/
private def Sifted (m : ℕ) : Prop :=
  ∃ d r : ℕ, m = d ^ 2 * r ∧
    ∀ p : ℕ, p.Prime → p ∣ r → p ^ 2 ≤ r → p % 8 = 1 ∨ p % 8 = 3

private lemma good_mul {a b : ℕ} (ha : Good a) (hb : Good b) : Good (a * b) := by
  unfold Good at *
  rw [Nat.mul_mod]
  rcases ha with h | h <;> rcases hb with k | k <;> rw [h, k] <;> decide

private lemma good_of_mul {a b : ℕ} (h : Good (a * b)) (hb : Good b) : Good a := by
  unfold Good at *
  rw [Nat.mul_mod] at h
  rcases hb with k | k <;> rw [k] at h <;> omega

private lemma good_product (m : ℕ) (hm : 0 < m)
    (h : ∀ p : ℕ, p.Prime → p ∣ m → Good p) : Good m := by
  induction m using Nat.recOnMul with
  | zero => omega
  | one => unfold Good; decide
  | prime p hp => exact h p hp dvd_rfl
  | mul a b ha hb =>
    exact good_mul (ha (by by_contra! e; simp [Nat.eq_zero_of_le_zero e] at hm)
      fun p hp hd => h p hp (dvd_mul_of_dvd_left hd _))
      (hb (by by_contra! e; simp [Nat.eq_zero_of_le_zero e] at hm)
        fun p hp hd => h p hp (dvd_mul_of_dvd_right hd _))

private lemma complete_sieve {r : ℕ} (hr : Good r)
    (h : ∀ p : ℕ, p.Prime → p ∣ r → p ^ 2 ≤ r → Good p) :
    ∀ p : ℕ, p.Prime → p ∣ r → Good p := by
  intro p hp hd
  by_cases small : p ^ 2 ≤ r
  · exact h p hp hd small
  obtain ⟨k, rfl⟩ := hd
  have hk : 0 < k := by
    by_contra! he
    simp [Nat.eq_zero_of_le_zero he, Good] at hr
  have hkp : k ≤ p := by
    rw [pow_two] at small
    exact le_of_not_gt fun e => small (Nat.mul_le_mul_left _ e.le)
  apply good_of_mul hr
  apply good_product k hk
  intro q hq hdq
  have hqk := Nat.le_of_dvd hk hdq
  exact h q hq (dvd_mul_of_dvd_right hdq _) (by
    rw [pow_two]
    exact Nat.mul_le_mul (hqk.trans hkp) hqk)

private def NormRep (n : ℕ) : Prop := ∃ u v : ℤ, (n : ℤ) = u ^ 2 + 2 * v ^ 2

private lemma norm_mul {a b : ℕ} (ha : NormRep a) (hb : NormRep b) : NormRep (a*b) := by
  obtain ⟨u, v, hu⟩ := ha
  obtain ⟨x, y, hx⟩ := hb
  refine ⟨u*x - 2*v*y, u*y + v*x, ?_⟩
  rw [Nat.cast_mul, hu, hx]
  ring

private lemma diff_bound (p : ℕ) (i j : Fin (p.sqrt + 1)) :
    ((i.val : ℤ) - j.val)^2 ≤ (p : ℤ) := by
  have hi := i.isLt
  have hj := j.isLt
  have hs : (p.sqrt : ℤ) * p.sqrt ≤ p := by exact_mod_cast Nat.sqrt_le p
  have h₁ : 0 ≤ (p.sqrt : ℤ) - (i.val - (j.val : ℤ)) := by omega
  have h₂ : 0 ≤ (p.sqrt : ℤ) + (i.val - (j.val : ℤ)) := by omega
  nlinarith [mul_nonneg h₁ h₂]

private lemma prime_norm (p : ℕ) (hp : p.Prime) (hg : Good p) : NormRep p := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hn : p ≠ 2 := by unfold Good at hg; omega
  obtain ⟨s, hs⟩ := (ZMod.exists_sq_eq_neg_two_iff hn).mpr hg
  let f : Fin (p.sqrt + 1) × Fin (p.sqrt + 1) → ZMod p :=
    fun a => a.1.val + s * a.2.val
  obtain ⟨a, b, hab, he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by
    rw [ZMod.card, Fintype.card_prod, Fintype.card_fin]
    exact Nat.lt_succ_sqrt p)
  let u : ℤ := a.1.val - (b.1.val : ℤ)
  let v : ℤ := a.2.val - (b.2.val : ℤ)
  have hz : (u : ZMod p) + s * (v : ZMod p) = 0 := by
    dsimp [u, v]
    push_cast
    dsimp [f] at he
    linear_combination he
  have hd : (p : ℤ) ∣ u^2 + 2*v^2 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    linear_combination ((u : ZMod p) - s * v) * hz - (v : ZMod p)^2 * hs
  have hpos : 0 < u^2 + 2*v^2 := by
    by_contra! h
    have hu : u = 0 := by nlinarith [sq_nonneg v]
    have hv : v = 0 := by nlinarith [sq_nonneg u]
    dsimp [u] at hu
    dsimp [v] at hv
    exact hab (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  have hu : u^2 ≤ (p : ℤ) := diff_bound p a.1 b.1
  have hv : v^2 ≤ (p : ℤ) := diff_bound p a.2 b.2
  have hlt : u^2 + 2*v^2 < 3*(p : ℤ) := by
    have hne : u^2 ≠ (p : ℤ) := by
      intro e
      have es : u.natAbs ^ 2 = p := by
        rw [← Int.natCast_inj]
        push_cast
        simpa [sq_abs] using e
      exact hp.not_isSquare ⟨u.natAbs, by rw [← pow_two, es]⟩
    omega
  obtain ⟨k, hk⟩ := hd
  have hk₁ : 0 < k := by
    by_contra! h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg p) h]
  have hk₂ : k < 3 := by
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_left h (Int.natCast_nonneg p)]
  interval_cases k
  · exact ⟨u, v, by omega⟩
  · have heven : Even u := by
      rcases Int.even_or_odd u with h | ⟨w, hw⟩
      · exact h
      rw [hw] at hk
      ring_nf at hk
      omega
    obtain ⟨w, hw⟩ := heven
    exact ⟨v, w, by rw [hw] at hk; nlinarith⟩

private lemma product_norm (m : ℕ) (h : ∀ p : ℕ, p.Prime → p ∣ m → Good p) :
    NormRep m := by
  induction m using Nat.recOnMul with
  | zero => exact ⟨0, 0, by norm_num⟩
  | one => exact ⟨1, 0, by norm_num⟩
  | prime p hp => exact prime_norm p hp (h p hp dvd_rfl)
  | mul a b ha hb =>
    exact norm_mul (ha fun p hp hd => h p hp (dvd_mul_of_dvd_left hd _))
      (hb fun p hp hd => h p hp (dvd_mul_of_dvd_right hd _))

private lemma sifted_norm (m : ℕ) (h : Sifted (8*m+1)) : NormRep (8*m+1) := by
  obtain ⟨d, r, he, ht⟩ := h
  have hodd : d % 2 = 1 := by
    by_contra hn
    have hd : d = 2 * (d / 2) := by omega
    have he' : 8*m+1 = 4 * ((d / 2)^2 * r) := by
      calc
        _ = d^2 * r := he
        _ = _ := by nth_rw 1 [hd]; ring
    omega
  have hd : d ^ 2 % 8 = 1 := by
    rw [pow_two, Nat.mul_mod]
    have hr : d % 8 = 1 ∨ d % 8 = 3 ∨ d % 8 = 5 ∨ d % 8 = 7 := by omega
    rcases hr with e | e | e | e <;> rw [e]
  have hr : Good r := by
    have hc : (8*m+1) % 8 = (d^2 * r) % 8 := congrArg (fun a : ℕ => a % 8) he
    rw [Nat.mul_mod (d ^ 2), hd, one_mul, Nat.mod_mod] at hc
    exact Or.inl (by omega)
  rw [he]
  exact norm_mul ⟨d, 0, by simp⟩ (product_norm r (complete_sieve hr ht))

private lemma pred_square (t : ℕ) (ht : 4000 < t ^ 2) : ¬ IsSquare (t ^ 2 - 1) := by
  rintro ⟨s, hs⟩
  have hst : s < t := by
    by_contra! h
    have hle := Nat.mul_le_mul h h
    rw [pow_two] at hs ht
    omega
  have hlarge : 2 ≤ t := by
    by_contra! h
    interval_cases t <;> norm_num at ht
  rw [pow_two] at hs ht
  have hle := Nat.mul_le_mul hst hst
  nlinarith [show s * s + 1 = t * t by omega]

/-- Rescue a failed unshifted test by a positive cube. -/
def H1 : Prop :=
  let sifted := fun m : ℕ => ∃ d r : ℕ, m = d ^ 2 * r ∧
    ∀ p : ℕ, p.Prime → p ∣ r → p ^ 2 ≤ r → p % 8 = 1 ∨ p % 8 = 3
  ∀ n : ℕ, 4000 < n → ¬ IsSquare n → ¬ sifted (8 * n + 1) →
    ∃ x : ℕ, 1 ≤ x ∧ x ^ 3 ≤ n ∧ ¬ IsSquare (n - x ^ 3) ∧
      sifted (8 * (n - x ^ 3) + 1)

/-- On squares only failures of the unit shift need another cube. -/
def H2 : Prop :=
  let sifted := fun m : ℕ => ∃ d r : ℕ, m = d ^ 2 * r ∧
    ∀ p : ℕ, p.Prime → p ∣ r → p ^ 2 ≤ r → p % 8 = 1 ∨ p % 8 = 3
  ∀ t : ℕ, 4000 < t ^ 2 → ¬ sifted (8 * (t ^ 2 - 1) + 1) →
    ∃ x : ℕ, 2 ≤ x ∧ x ^ 3 ≤ t ^ 2 ∧ ¬ IsSquare (t ^ 2 - x ^ 3) ∧
      sifted (8 * (t ^ 2 - x ^ 3) + 1)

theorem main : H1 → H2 → OMA.R_OeisA262813_conjecture_1_R1_H3_R1.H2 := by
  intro h₁ h₂ n hn
  have shift :
      ∃ x : ℕ, x ^ 3 ≤ n ∧ ¬ IsSquare (n - x ^ 3) ∧ Sifted (8 * (n - x ^ 3) + 1) := by
    by_cases sq : IsSquare n
    · obtain ⟨t, rfl⟩ := sq
      rw [← pow_two] at hn ⊢
      by_cases h : Sifted (8 * (t ^ 2 - 1) + 1)
      · exact ⟨1, by simp; omega, by simpa using pred_square t hn, by simpa using h⟩
      obtain ⟨x, _, hx⟩ := h₂ t hn h
      exact ⟨x, hx⟩
    by_cases h : Sifted (8 * n + 1)
    · exact ⟨0, by simp, by simpa using sq, by simpa using h⟩
    obtain ⟨x, _, hx⟩ := h₁ n hn sq h
    exact ⟨x, hx⟩
  obtain ⟨x, hx, hns, hs⟩ := shift
  obtain ⟨u, v, h⟩ := sifted_norm _ hs
  refine ⟨x, u.natAbs, v.natAbs, hns, ?_⟩
  have he : 8 * (n - x ^ 3) + 1 = u.natAbs ^ 2 + 2 * v.natAbs ^ 2 := by
    rw [← Int.natCast_inj]
    push_cast
    simpa [sq_abs] using h
  omega

end OMA.R_OeisA262813_conjecture_1_R1_H3_R1_H2_R1
