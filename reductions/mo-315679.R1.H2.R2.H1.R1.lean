import OMAReductions.R_mo_315679_R1_H2_R2
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

-- Reduction mo-315679.R1.H2.R2.H1.R1 of step mo-315679.R1.H2.R2.H1
-- Credit: @lee-pedri
-- Source: https://mathoverflow.net/questions/315679 (Zhi-Wei Sun)
-- The local partner formulation is due to @KishanBagaria.

/-!
# A cube-root sieve and a switched count for local prime partners

For each eligible p we use only q ≤ p. The finite prefix is certified
below. In the tail, sieve pq-2 by primes up to the cube root of p².
A composite survivor must have exactly two prime factors counted with
multiplicity. Ordering these factors turns the exceptional set into
points (a,b) under a hyperbola with ab ≡ -2 mod p and prime quotient
(ab+2)/p. The two remaining estimates concern different counting
problems. Neither estimate is claimed here.
-/

namespace OMA.R_mo_315679_R1_H2_R2_H1_R1
open Finset

-- Eight explicit partners suffice for the whole initial interval.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma small_partner (p : ℕ) (hp : p.Prime) (hg : 3 < p) (hm : p % 3 = 2)
    (hl : p ≤ 1000) :
    ∃ q : ℕ, q ≤ p ∧ 3 < q ∧ q.Prime ∧ q % 3 = 2 ∧ (p*q-2).Prime := by
  obtain ⟨t, ht⟩ := hp.odd_of_ne_two (by omega)
  have he : p = 6*(p/6)+5 := by omega
  obtain ⟨k, hk, rfl⟩ : ∃ k : ℕ, k ≤ 165 ∧ p = 6*k+5 := ⟨p/6,by omega,he⟩
  clear hp hg hm hl ht he
  interval_cases k <;> first
    | (refine ⟨5, ?_⟩; norm_num; done)
    | (refine ⟨11, ?_⟩; norm_num; done)
    | (refine ⟨17, ?_⟩; norm_num; done)
    | (refine ⟨23, ?_⟩; norm_num; done)
    | (refine ⟨29, ?_⟩; norm_num; done)
    | (refine ⟨41, ?_⟩; norm_num; done)
    | (refine ⟨47, ?_⟩; norm_num; done)
    | (refine ⟨53, ?_⟩; norm_num)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/reductions/oeis-a078611.R3.lean#L21-L43 (via LTS Wiki)
-- Credit: @Aranduil
lemma composite_below_cube {n : ℕ} (hn : 1 < n) (hcomp : ¬ n.Prime)
    (hcube : n < n.minFac ^ 3) :
    ∃ b, b.Prime ∧ n.minFac ≤ b ∧ n = n.minFac * b := by
  let a := n.minFac
  let b := n / a
  have ha : a.Prime := Nat.minFac_prime (by omega)
  have hab : n = a * b := by
    simpa [a, b, Nat.mul_comm] using (Nat.div_mul_cancel (Nat.minFac_dvd n)).symm
  have hle : a ≤ b := Nat.minFac_le_div (by omega) hcomp
  refine ⟨b, ?_, hle, hab⟩
  by_contra hb
  have hb2 : 2 ≤ b := ha.two_le.trans hle
  have hbn : b ∣ n := ⟨a, hab.trans (Nat.mul_comm a b)⟩
  have hleast : a ≤ b.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : b ≠ 1)).two_le
      ((Nat.minFac_dvd b).trans hbn)
  have hsquare : a ^ 2 ≤ b :=
    (Nat.pow_le_pow_left hleast 2).trans (Nat.minFac_sq_le_self (by omega) hb)
  have hthree : a ^ 3 ≤ n := calc
    a ^ 3 = a * (a ^ 2) := by ring
    _ ≤ a * b := Nat.mul_le_mul_left a hsquare
    _ = n := hab.symm
  exact (not_lt_of_ge hthree) hcube

/-- A lower bound after removing only the small prime factors. -/
def H1 : Prop :=
  ∀ p : ℕ, 1000 < p → p.Prime → p % 3 = 2 →
    3*p / (2 * (Nat.log 2 p)^2) <
      ((Icc 5 p).filter fun q => q.Prime ∧ q % 3 = 2 ∧
        p^2 < (p*q-2).minFac^3).card

/-- Upper bound on prime pairs on a modular hyperbola. -/
def H2 : Prop :=
  ∀ p : ℕ, 1000 < p → p.Prime → p % 3 = 2 →
    (((range p) ×ˢ (range (p^2))).filter fun z =>
      z.1.Prime ∧ z.2.Prime ∧ z.1 ≤ z.2 ∧ p^2 < z.1^3 ∧
      z.1*z.2+2 ≤ p^2 ∧ p ∣ z.1*z.2+2 ∧ ((z.1*z.2+2)/p).Prime).card
      ≤ 3*p / (2 * (Nat.log 2 p)^2)

lemma large_partner (p : ℕ) (hp : p.Prime) (hm : p % 3 = 2) (hl : 1000 < p)
    (h₁ : H1) (h₂ : H2) :
    ∃ q : ℕ, q ≤ p ∧ 3 < q ∧ q.Prime ∧ q % 3 = 2 ∧ (p*q-2).Prime := by
  let S := (Icc 5 p).filter fun q => q.Prime ∧ q % 3 = 2 ∧ p^2 < (p*q-2).minFac^3
  let T := ((range p) ×ˢ (range (p^2))).filter fun z =>
    z.1.Prime ∧ z.2.Prime ∧ z.1 ≤ z.2 ∧ p^2 < z.1^3 ∧
    z.1*z.2+2 ≤ p^2 ∧ p ∣ z.1*z.2+2 ∧ ((z.1*z.2+2)/p).Prime
  have gap : T.card < S.card := lt_of_le_of_lt (h₂ p hl hp hm) (h₁ p hl hp hm)
  by_contra no
  apply (not_le_of_gt gap)
  let f := fun z : ℕ × ℕ => (z.1*z.2+2)/p
  suffices h : S ⊆ T.image f from (card_le_card h).trans card_image_le
  intro q hq
  obtain ⟨hi, hqp, hmod, hrough⟩ := mem_filter.mp hq
  obtain ⟨h5, hle⟩ := mem_Icc.mp hi
  have big : 3 < p*q := by nlinarith
  have small : p*q ≤ p^2 := by rw [sq]; exact Nat.mul_le_mul_left p hle
  have composite : ¬ (p*q-2).Prime :=
    fun h => no ⟨q,hle,by omega,hqp,hmod,h⟩
  let a := (p*q-2).minFac
  obtain ⟨b, hb, hab, he⟩ := composite_below_cube (by omega) composite (by omega)
  change a ≤ b at hab
  change p*q-2 = a*b at he
  have ha : a.Prime := Nat.minFac_prime (by omega)
  have eq : a*b+2 = p*q := by omega
  have div : (a*b+2)/p = q := by rw [eq, Nat.mul_div_cancel_left q hp.pos]
  have ha' : a < p := by
    by_contra! hh
    have : p*p ≤ a*b := Nat.mul_le_mul hh (hh.trans hab)
    rw [sq] at small
    omega
  have hb' : b < p^2 := by
    have : b ≤ a*b := Nat.le_mul_of_pos_left b ha.pos
    omega
  refine mem_image.mpr ⟨(a,b), mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_range.mpr ha', mem_range.mpr hb'⟩, ha,hb,hab,hrough,eq.le.trans small,?_,?_⟩, div⟩
  · exact ⟨q,eq⟩
  · change ((a*b+2)/p).Prime
    rwa [div]

theorem main : H1 → H2 → OMA.R_mo_315679_R1_H2_R2.H1 := by
  intro h₁ h₂ i hg hm
  let p := Nat.nth Nat.Prime i
  have hp : p.Prime := Nat.prime_nth_prime i
  obtain ⟨q, hle, hq, hpr, hmod, hprod⟩ :=
    (show ∃ q : ℕ, q ≤ p ∧ 3 < q ∧ q.Prime ∧ q % 3 = 2 ∧ (p*q-2).Prime from by
      by_cases hl : p ≤ 1000
      · exact small_partner p hp hg hm hl
      · exact large_partner p hp hm (by omega) h₁ h₂)
  have hj : Nat.count Nat.Prime q ≤ i := by
    apply (Nat.nth_le_nth Nat.infinite_setOfPred_prime).mp
    rwa [Nat.nth_count hpr]
  refine ⟨Nat.count Nat.Prime q, by omega, ?_⟩
  rw [Nat.nth_count hpr]
  exact ⟨hq, hmod, hprod⟩

end OMA.R_mo_315679_R1_H2_R2_H1_R1
