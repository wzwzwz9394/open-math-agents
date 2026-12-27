import OMAReductions.R_OeisA234694_conjecture_3_R1

-- Reduction OeisA234694.conjecture_3.R1.H2.R1 of step OeisA234694.conjecture_3.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_OeisA234694_conjecture_3_R1_H2_R1

/-!
A two-stage sieve for the plus case of OEIS A234694(ii).

Restrict to k from 1 to n-2. First retain pairs of values whose least
prime factors exceed the respective 5/11 powers. Each surviving composite
must be a product of just two primes a ≤ b, and b^5 < a^6. This includes
prime squares. Subtract the counts of these products on the two sides
separately. Counting a double failure twice only weakens the lower bound.

H1 is a lower estimate involving only least prime factors. H2 and H3
are separate upper estimates for products in the indicated narrow range
with the opposite coordinate free of small prime factors. None requires
simultaneous primality. The common scale is n divided by the square of
its binary length. The three estimates are conjectural. The choice of
constants comes from finite searches, which cannot establish the tail.
-/

open Finset
open scoped Classical

/-- The cofactor is too small to contain two factors as large as the least one. -/
lemma factor_pair {x : ℕ} (hx : 2 ≤ x) (hr : x^5 < x.minFac^11) (hc : ¬x.Prime) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ b^5 < a^6 ∧ x = a*b := by
  let a := x.minFac
  let b := x / a
  have hp : a.Prime := Nat.minFac_prime (by omega)
  have ha : 2 ≤ a := hp.two_le
  have hab : a ≤ b := Nat.minFac_le_div (by omega) hc
  have hmul : a*b = x := Nat.mul_div_cancel' (Nat.minFac_dvd x)
  have hbal : b^5 < a^6 := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (a^5))
    calc
      a^5 * b^5 = x^5 := by rw [← mul_pow, hmul]
      _ < a^11 := hr
      _ = a^5 * a^6 := pow_add a 5 6
  refine ⟨a,b,hp,?_,hab,hbal,hmul.symm⟩
  by_contra hn
  have hpb : b.minFac.Prime := Nat.minFac_prime (by omega)
  have hb : b ∣ x := ⟨a, hmul.symm.trans (Nat.mul_comm a b)⟩
  have hle : a ≤ b.minFac :=
    Nat.minFac_le_of_dvd hpb.two_le ((Nat.minFac_dvd b).trans hb)
  have hsq : a^2 ≤ b := (Nat.pow_le_pow_left hle 2).trans
    (Nat.minFac_sq_le_self (by omega) hn)
  exact (not_le_of_gt hbal) (calc
    a^6 ≤ a^(2*5) := Nat.pow_le_pow_right hp.pos (by decide)
    _ = (a^2)^5 := pow_mul a 2 5
    _ ≤ b^5 := Nat.pow_le_pow_left hsq 5)

/-- Bound losses in the two coordinates separately for arbitrary finite index sets. -/
lemma sieve_bound (I : Finset ℕ) (u v : ℕ → ℕ)
    (h : ∀ k ∈ I, 2 ≤ u k ∧ 2 ≤ v k) :
    let rough := fun x : ℕ => x^5 < x.minFac^11
    let pair := fun x : ℕ => ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ b^5 < a^6 ∧ x = a*b
    (I.filter fun k => rough (u k) ∧ rough (v k)).card ≤
      (I.filter fun k => (u k).Prime ∧ (v k).Prime).card +
      (I.filter fun k => pair (u k) ∧ rough (v k)).card +
      (I.filter fun k => rough (u k) ∧ pair (v k)).card := by
  intro rough pair
  let S := I.filter fun k => rough (u k) ∧ rough (v k)
  let W := I.filter fun k => (u k).Prime ∧ (v k).Prime
  let A := I.filter fun k => pair (u k) ∧ rough (v k)
  let B := I.filter fun k => rough (u k) ∧ pair (v k)
  have hs : S ⊆ W ∪ A ∪ B := by
    intro k hk
    obtain ⟨hi,hu,hv⟩ := mem_filter.mp hk
    obtain ⟨h₁,h₂⟩ := h k hi
    by_cases pu : (u k).Prime
    · by_cases pv : (v k).Prime
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hi,pu,pv⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨hi,hu,factor_pair h₂ hv pv⟩)
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hi,factor_pair h₁ hu pu,hv⟩))
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le W A) _))

/-- The two strict upper estimates cannot exhaust the survivors. -/
lemma force_witness (I : Finset ℕ) (u v : ℕ → ℕ)
    (h : ∀ k ∈ I, 2 ≤ u k ∧ 2 ≤ v k) (w t : ℕ) :
    let rough := fun x : ℕ => x^5 < x.minFac^11
    let pair := fun x : ℕ => ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ b^5 < a^6 ∧ x = a*b
    t ≤ (I.filter fun k => rough (u k) ∧ rough (v k)).card * w →
    2 * ((I.filter fun k => pair (u k) ∧ rough (v k)).card * w) < t →
    2 * ((I.filter fun k => rough (u k) ∧ pair (v k)).card * w) < t →
    ∃ k ∈ I, (u k).Prime ∧ (v k).Prime := by
  intro rough pair hs ha hb
  by_contra hnone
  have hw : (I.filter fun k => (u k).Prime ∧ (v k).Prime).card = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro k hk
    exact hnone ⟨k,(mem_filter.mp hk).1,(mem_filter.mp hk).2⟩
  have hle := sieve_bound I u v h
  dsimp only at hle
  rw [hw, zero_add] at hle
  have hbad := hs.trans (Nat.mul_le_mul_right w hle)
  rw [add_mul] at hbad
  have hlt := Nat.add_lt_add ha hb
  rw [← mul_add, ← two_mul t] at hlt
  exact (not_lt_of_ge (Nat.mul_le_mul_left 2 hbad)) hlt

/-- Lower bound for pairs free of small prime divisors. -/
def H1 : Prop :=
  ∀ n : ℕ, 4000 < n →
    let m := fun k : ℕ => k + Nat.nth Nat.Prime (n-k-1)
    let u := fun k => m k - 1
    let v := fun k => Nat.nth Nat.Prime (m k - 1) + m k
    let rough := fun x : ℕ => x^5 < x.minFac^11
    let S := (Icc 1 (n-2)).filter fun k => rough (u k) ∧ rough (v k)
    3*n ≤ S.card * (Nat.log 2 n + 1)^2

/-- Upper bound for balanced products in the first coordinate. -/
def H2 : Prop :=
  ∀ n : ℕ, 4000 < n →
    let m := fun k : ℕ => k + Nat.nth Nat.Prime (n-k-1)
    let u := fun k => m k - 1
    let v := fun k => Nat.nth Nat.Prime (m k - 1) + m k
    let rough := fun x : ℕ => x^5 < x.minFac^11
    let pair := fun x : ℕ => ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ b^5 < a^6 ∧ x = a*b
    let S := (Icc 1 (n-2)).filter fun k => pair (u k) ∧ rough (v k)
    2 * (S.card * (Nat.log 2 n + 1)^2) < 3*n

/-- Upper bound for balanced products in the second coordinate. -/
def H3 : Prop :=
  ∀ n : ℕ, 4000 < n →
    let m := fun k : ℕ => k + Nat.nth Nat.Prime (n-k-1)
    let u := fun k => m k - 1
    let v := fun k => Nat.nth Nat.Prime (m k - 1) + m k
    let rough := fun x : ℕ => x^5 < x.minFac^11
    let pair := fun x : ℕ => ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ b^5 < a^6 ∧ x = a*b
    let S := (Icc 1 (n-2)).filter fun k => rough (u k) ∧ pair (v k)
    2 * (S.card * (Nat.log 2 n + 1)^2) < 3*n

theorem main : H1 → H2 → H3 → OMA.R_OeisA234694_conjecture_3_R1.H2 := by
  intro h₁ h₂ h₃ n hn
  let m := fun k : ℕ => k + Nat.nth Nat.Prime (n-k-1)
  let u := fun k => m k - 1
  let v := fun k => Nat.nth Nat.Prime (m k - 1) + m k
  have h : ∀ k ∈ Icc 1 (n-2), 2 ≤ u k ∧ 2 ≤ v k := by
    intro k hk
    have hk₁ := (mem_Icc.mp hk).1
    have hp := (Nat.prime_nth_prime (n-k-1)).two_le
    have hm : 3 ≤ m k := by unfold m; omega
    unfold u v
    omega
  obtain ⟨k,hk,hu,hv⟩ := force_witness (Icc 1 (n-2)) u v h ((Nat.log 2 n + 1)^2) (3*n)
    (h₁ n hn) (h₂ n hn) (h₃ n hn)
  obtain ⟨hl,hr⟩ := mem_Icc.mp hk
  exact ⟨k,hl,by omega,hu,hv⟩

end OMA.R_OeisA234694_conjecture_3_R1_H2_R1
