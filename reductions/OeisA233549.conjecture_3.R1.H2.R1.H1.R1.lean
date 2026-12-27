import OMAReductions.R_OeisA233549_conjecture_3_R1_H2_R1
import Mathlib

/-!
Sieve the values x² + 1 up to their cube roots. Every remaining composite
comes from two positive lattice vectors with determinant one, dot product x
and prime squared lengths. Thus two counting bounds suffice. The second
counts indices represented by such bases without imposing a sieve on them.
-/

namespace OMA.R_OeisA233549_conjecture_3_R1_H2_R1_H1_R1

open Finset
open scoped Classical

private lemma oriented {q x : ℕ} (hq : q.Prime) (hd : q ∣ x ^ 2 + 1) :
    ∃ a b : ℕ, a ^ 2 + b ^ 2 = q ∧ (a : ZMod q) * x = b := by
  let : Fact q.Prime := ⟨hq⟩
  have hx : (x : ZMod q) ^ 2 = -1 := by
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at h
    exact eq_neg_of_add_eq_zero_left h
  have hs : IsSquare (-1 : ZMod q) := ⟨x, by rw [← sq, hx]⟩
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (ZMod.exists_sq_eq_neg_one_iff.mp hs)
  have hz : (a : ZMod q) ^ 2 + (b : ZMod q) ^ 2 = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff (a ^ 2 + b ^ 2) q).mpr (dvd_of_eq hab.symm)
  have he : ((a : ZMod q) * x) ^ 2 = (b : ZMod q) ^ 2 := by
    rw [mul_pow, hx]
    linear_combination -hz
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h | h
  · exact ⟨a, b, hab, h⟩
  · refine ⟨b, a, by rwa [add_comm], ?_⟩
    calc
      _ = -((a : ZMod q) * x) * x := by rw [h, neg_neg]
      _ = -(a : ZMod q) * (x : ZMod q) ^ 2 := by ring
      _ = _ := by rw [hx]; ring

private lemma leg_pos {a b q : ℕ} (hq : q.Prime) (hab : a ^ 2 + b ^ 2 = q) :
    0 < a := by
  by_contra! h
  have ha : a = 0 := by omega
  have he : q = b * b := by simpa [ha, sq] using hab.symm
  have hb : 1 < b := by
    have := hq.two_le
    by_contra! hsmall
    nlinarith
  exact Nat.not_prime_mul hb.ne' hb.ne' (he ▸ hq)

private lemma basis_of_factor {q x : ℕ} (hq : q.Prime) (hd : q ∣ x ^ 2 + 1)
    (hqx : q ≤ x) :
    ∃ a b c d : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ a ^ 2 + b ^ 2 = q ∧
      a * d = b * c + 1 ∧ a * c + b * d = x := by
  obtain ⟨a, b, hab, hax⟩ := oriented hq hd
  have ha := leg_pos hq hab
  have hb := leg_pos hq (show b ^ 2 + a ^ 2 = q by rwa [add_comm])
  have hlt : b < a * x := by
    have hbx : b < q := by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) b]
    exact (hbx.trans_le hqx).trans_le (Nat.le_mul_of_pos_left x ha)
  have hm : b ≡ a * x [MOD q] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, hax]
  obtain ⟨c, hc⟩ := (Nat.modEq_iff_dvd' hlt.le).mp hm
  have hac : a * x = b + q * c := by omega
  have hdv : q ∣ b * x + a := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_mul, ← hax]
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at hz
    linear_combination (a : ZMod q) * hz
  obtain ⟨d, hd'⟩ := hdv
  have hcpos : 0 < c := by
    by_contra! h
    simp [show c = 0 by omega] at hc
    omega
  have hdpos : 0 < d := by
    by_contra! h
    simp [show d = 0 by omega] at hd'
    omega
  refine ⟨a, b, c, d, ha, hb, hcpos, hdpos, hab, ?_, ?_⟩
  · apply Nat.mul_left_cancel hq.pos
    calc
      _ = a * (q * d) := by ring
      _ = b * (a * x) + a ^ 2 := by rw [← hd']; ring
      _ = q * (b * c) + (a ^ 2 + b ^ 2) := by rw [hac]; ring
      _ = _ := by rw [hab]; ring
  · apply Nat.mul_left_cancel hq.pos
    apply Nat.add_left_cancel (n := a * b)
    calc
      _ = a * (b + q * c) + b * (q * d) := by ring
      _ = (a ^ 2 + b ^ 2) * x + a * b := by rw [← hac, ← hd']; ring
      _ = _ := by rw [hab, add_comm]
private lemma norm_product {a b c d x : ℕ} (hdet : a * d = b * c + 1)
    (hdot : a * c + b * d = x) :
    (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) = x ^ 2 + 1 := by
  rw [← hdot]
  zify at hdet ⊢
  linear_combination ((a : ℤ) * d - b * c + 1) * hdet

private lemma short_factor {x : ℕ} (hx : 0 < x) (hn : ¬ (x ^ 2 + 1).Prime) :
    (x ^ 2 + 1).minFac ≤ x := by
  have hs := Nat.minFac_sq_le_self (by positivity : 0 < x ^ 2 + 1) hn
  by_contra! h
  nlinarith

private lemma second_prime {q r y : ℕ} (hq : q.Prime) (hprod : q * r = y)
    (hm : y.minFac = q) (hs : q ^ 2 ≤ y) (hc : y < q ^ 3) :
    r.Prime ∧ q ≤ r ∧ r < q ^ 2 := by
  have hqr : q ≤ r := by
    rw [sq, ← hprod] at hs
    exact Nat.le_of_mul_le_mul_left hs hq.pos
  have hlt : r < q ^ 2 := by
    rw [← hprod, pow_succ'] at hc
    exact (mul_lt_mul_iff_right₀ hq.pos).mp hc
  refine ⟨?_, hqr, hlt⟩
  by_contra hn
  have hr := hq.two_le.trans hqr
  have hd : r.minFac ∣ y := by
    rw [← hprod]
    exact (Nat.minFac_dvd r).trans (dvd_mul_left r q)
  have hle := Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : r ≠ 1)).two_le hd
  rw [hm] at hle
  exact hlt.not_ge ((Nat.pow_le_pow_left hle 2).trans
    (Nat.minFac_sq_le_self (by omega : 0 < r) hn))

/-- Exact characterization of composites surviving the cube-root sieve. -/
theorem basis_iff {x : ℕ} (hx : 0 < x) :
    (∃ a b c d : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
      a * d = b * c + 1 ∧ a * c + b * d = x ∧
      (a ^ 2 + b ^ 2).Prime ∧ (c ^ 2 + d ^ 2).Prime ∧
      a ^ 2 + b ^ 2 ≤ c ^ 2 + d ^ 2 ∧ c ^ 2 + d ^ 2 < (a ^ 2 + b ^ 2) ^ 2) ↔
      x ^ 2 + 1 < (x ^ 2 + 1).minFac ^ 3 ∧ ¬ (x ^ 2 + 1).Prime := by
  constructor
  · rintro ⟨a, b, c, d, _, _, _, _, hdet, hdot, hq, hr, hle, hlt⟩
    rw [← norm_product hdet hdot]
    refine ⟨?_, Nat.not_prime_mul hq.ne_one hr.ne_one⟩
    have hm : (a ^ 2 + b ^ 2) ≤ ((a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2)).minFac := by
      have hpr := Nat.minFac_prime (show (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) ≠ 1 by
        exact fun h => hq.ne_one (Nat.eq_one_of_mul_eq_one_right h))
      rcases hpr.dvd_mul.mp (Nat.minFac_dvd _) with h | h
      · exact ((Nat.prime_dvd_prime_iff_eq hpr hq).mp h).ge
      · exact hle.trans ((Nat.prime_dvd_prime_iff_eq hpr hr).mp h).ge
    refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_left hm 3)
    rw [pow_succ' (a ^ 2 + b ^ 2) 2]
    exact Nat.mul_lt_mul_of_pos_left hlt hq.pos
  · rintro ⟨hs, hn⟩
    have hxx : 0 < x ^ 2 := by positivity
    have hq := Nat.minFac_prime (show x ^ 2 + 1 ≠ 1 by omega)
    obtain ⟨a, b, c, d, ha, hb, hc, hd, hab, hdet, hdot⟩ :=
      basis_of_factor hq (Nat.minFac_dvd _) (short_factor hx hn)
    have he := norm_product hdet hdot
    rw [hab] at he
    refine ⟨a, b, c, d, ha, hb, hc, hd, hdet, hdot, hab.symm ▸ hq, ?_⟩
    rw [hab]
    exact second_prime hq he rfl (Nat.minFac_sq_le_self (by positivity) hn) hs

/-- Lower bound for the number of indices left after small divisors are excluded. -/
def H1 : Prop :=
  ∀ n : ℕ, 403 < n → Even n → ¬ Nat.Prime ((3 * (n - 2).totient) ^ 2 + 1) →
  let root := fun p : ℕ => (p + 1) * (n - p).totient
  let candidates := (range n).filter fun p => p.Prime ∧ Odd (n - p)
  let sifted := candidates.filter fun p => root p ^ 2 + 1 < (root p ^ 2 + 1).minFac ^ 3
  n ≤ 2 * (Nat.log 2 n) ^ 2 * sifted.card

/-- At most three quarters as many indices occur as dot products of the specified bases. -/
def H2 : Prop :=
  ∀ n : ℕ, 403 < n → Even n → ¬ Nat.Prime ((3 * (n - 2).totient) ^ 2 + 1) →
  let root := fun p : ℕ => (p + 1) * (n - p).totient
  let candidates := (range n).filter fun p => p.Prime ∧ Odd (n - p)
  let sifted := candidates.filter fun p => root p ^ 2 + 1 < (root p ^ 2 + 1).minFac ^ 3
  let represented := candidates.filter fun p =>
    let x := root p
    ∃ a b c d : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
      a * d = b * c + 1 ∧ a * c + b * d = x ∧
      (a ^ 2 + b ^ 2).Prime ∧ (c ^ 2 + d ^ 2).Prime ∧
      a ^ 2 + b ^ 2 ≤ c ^ 2 + d ^ 2 ∧ c ^ 2 + d ^ 2 < (a ^ 2 + b ^ 2) ^ 2
  4 * represented.card ≤ 3 * sifted.card

theorem main : H1 → H2 → OMA.R_OeisA233549_conjecture_3_R1_H2_R1.H1 := by
  intro lower upper n hn he ht
  let root := fun p : ℕ => (p + 1) * (n - p).totient
  let candidates := (range n).filter fun p => p.Prime ∧ Odd (n - p)
  let sifted := candidates.filter fun p => root p ^ 2 + 1 < (root p ^ 2 + 1).minFac ^ 3
  let represented := candidates.filter fun p =>
    let x := root p
    ∃ a b c d : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
      a * d = b * c + 1 ∧ a * c + b * d = x ∧
      (a ^ 2 + b ^ 2).Prime ∧ (c ^ 2 + d ^ 2).Prime ∧
      a ^ 2 + b ^ 2 ≤ c ^ 2 + d ^ 2 ∧ c ^ 2 + d ^ 2 < (a ^ 2 + b ^ 2) ^ 2
  have hlow : n ≤ 2 * (Nat.log 2 n) ^ 2 * sifted.card := lower n hn he ht
  have hupp : 4 * represented.card ≤ 3 * sifted.card := upper n hn he ht
  have hpos : 0 < sifted.card := by
    by_contra! h
    rw [show sifted.card = 0 by omega, mul_zero] at hlow
    omega
  obtain ⟨p, hp, hnrep⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show represented.card < sifted.card by omega)
  obtain ⟨hcan, hs⟩ := mem_filter.mp hp
  obtain ⟨hlt, hprime, ho⟩ := mem_filter.mp hcan
  refine ⟨p, n - p, hprime, ho, Nat.add_sub_of_le (mem_range.mp hlt).le, ?_⟩
  have hx : 0 < root p := Nat.mul_pos (Nat.succ_pos _) (Nat.totient_pos.mpr ho.pos)
  by_contra hcomp
  exact hnrep (mem_filter.mpr ⟨hcan, (basis_iff hx).mpr ⟨hs, hcomp⟩⟩)

end OMA.R_OeisA233549_conjecture_3_R1_H2_R1_H1_R1
