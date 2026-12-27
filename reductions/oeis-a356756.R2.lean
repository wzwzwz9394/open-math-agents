import OMAStatements.S_oeis_a356756

/-!
# A356756: an integer moment sieve on the survivors of a wheel

Source: https://oeis.org/A356756 (Marco Ripà). Statement by @unserus.
The finite branch collects the range covered by @DanielZagaynov's prefix
and shift in R1, @pRizz's R1.H2.R1 and its H1 (PR #268978 by @vincentkoc,
later proof by @Cameron-Lyons). It remains a separate obligation here.

R1.H1.R1 uses moments over the full interval for prime parameters. Here
one may first remove every position hit by a wheel W, then count hits by
a sparse set P on the remaining positions. The quadratic majorant uses
two consecutive integer roots. It needs no independence or rounding
estimate and works for composite parameters as well.

Example (illustrative arithmetic only): m = 1000115 passes the R1
small-wheel tests. With W = 5, P = {17,23,29}, there are 600069 survivors,
with first and second sums 138071 and 157545. At a = 1 the necessary
inequality would give 1000115 + 3*138071 ≤ 2*600069 + 157545, which fails.
The unbounded exclusion of the survivors is open.
-/

namespace OMA.R_oeis_a356756_R2

open Finset OMA.S_oeis_a356756

theorem wheel_moment (m W : ℕ) (hW : 0 < W) (hm : W ≤ m)
    (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p ∧ p ≤ m) (a : ℕ) :
    let S := (Icc 1 m).filter fun x => (x^2+x+m).Coprime W
    let v := fun x : ℕ => (P.filter fun p => p ∣ x^2+x+m).card
    a*(a+1)*primeCount m + (2*a+1)*(∑ x ∈ S, v x) ≤
      a*(a+1)*S.card + ∑ x ∈ S, (v x)^2 := by
  intro S v
  let T := (Icc 1 m).filter fun x => (x^2+x+m).Prime
  have above (x : ℕ) (hx : x ∈ Icc 1 m) : m < x^2+x+m := by
    have := (mem_Icc.mp hx).1
    omega
  have sub : T ⊆ S := by
    intro x hx
    obtain ⟨hi,hq⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hi, hq.coprime_iff_not_dvd.mpr fun hd =>
      (not_le_of_gt (above x hi)) ((Nat.le_of_dvd hW hd).trans hm)⟩
  have zero (x : ℕ) (hx : x ∈ T) : v x = 0 := by
    obtain ⟨hi,hq⟩ := mem_filter.mp hx
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro p i
    obtain ⟨hmem,hd⟩ := mem_filter.mp i
    have he := (Nat.prime_dvd_prime_iff_eq (hp p hmem).1 hq).mp hd
    have hpm := (hp p hmem).2
    have hlt := above x hi
    omega
  have quad (n : ℕ) : (2*a+1)*n ≤ a*(a+1)+n^2 := by
    have prod : 0 ≤ ((n : ℤ) - (a : ℤ)) * ((n : ℤ) - ((a : ℤ)+1)) := by
      by_cases h : n ≤ a
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      · exact mul_nonneg (by omega) (by omega)
    have hz : (2*(a : ℤ)+1)*(n : ℤ) ≤ (a : ℤ)*((a : ℤ)+1)+(n : ℤ)^2 := by
      nlinarith only [prod]
    exact_mod_cast hz
  have ind : (∑ x ∈ S, if x ∈ T then a*(a+1) else 0) =
      a*(a+1)*primeCount m := by
    change (∑ x ∈ S, if x ∈ T then a*(a+1) else 0) = a*(a+1)*T.card
    rw [card_eq_sum_ite sub, mul_sum]
    apply sum_congr rfl
    intro x _
    by_cases hx : x ∈ T <;> simp [hx]
  have cst : (∑ _x ∈ S, a*(a+1)) = a*(a+1)*S.card := by
    simp only [sum_const, Nat.nsmul_eq_mul, mul_comm S.card]
  have total :
      (∑ x ∈ S, ((if x ∈ T then a*(a+1) else 0) + (2*a+1)*v x)) ≤
        (∑ x ∈ S, (a*(a+1)+(v x)^2)) := by
    apply sum_le_sum
    intro x _
    by_cases hx : x ∈ T
    · simp [hx, zero x hx]
    · simpa only [if_neg hx, zero_add] using quad (v x)
  rw [sum_add_distrib, sum_add_distrib, ind, cst, ← mul_sum] at total
  exact total

/-- The bounded classification, including positivity at the lower endpoint. -/
def H1 : Prop :=
  ∀ m : ℕ, m ≤ 1000000 →
    (1 ≤ m ∧ m ≤ 2 * primeCount m ↔
      m ∈ ({1,5,11,17,41,47,59,67,101,107,161,221,227,347,377} : Set ℕ))

/-- Exclude only parameters surviving every sparse wheel and moment test. -/
def H2 : Prop :=
  ∀ m : ℕ, 1000000 < m →
    (∀ W : ℕ, 0 < W → W ≤ m → ∀ P : Finset ℕ,
      (∀ p ∈ P, Nat.Prime p ∧ p ≤ m) → P.card ^ 2 ≤ m → ∀ a : ℕ,
      let S := (Icc 1 m).filter fun x => (x^2+x+m).Coprime W
      let v := fun x : ℕ => (P.filter fun p => p ∣ x^2+x+m).card
      a*(a+1)*m + 2*((2*a+1)*(∑ x ∈ S, v x)) ≤
        2*(a*(a+1)*S.card + ∑ x ∈ S, (v x)^2)) →
    2 * primeCount m < m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a356756.main := by
  intro h₁ h₂
  ext m
  by_cases hm : m ≤ 1000000
  · exact h₁ m hm
  constructor
  · intro h
    have good : m ≤ 2 * primeCount m := h.2
    exfalso
    apply (not_lt_of_ge good)
    apply h₂ m (by omega)
    intro W hw hwm P hp _ a
    have bound := wheel_moment m W hw hwm P hp a
    have lower := Nat.mul_le_mul_left (a*(a+1)) good
    rw [show a*(a+1)*(2*primeCount m) = 2*(a*(a+1)*primeCount m) by ring] at lower
    have upper := Nat.mul_le_mul_left 2 bound
    rw [Nat.mul_add] at upper
    omega
  · intro h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    omega

end OMA.R_oeis_a356756_R2
