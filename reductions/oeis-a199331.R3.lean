import OMAStatements.S_oeis_a199331

-- Credit: @teamwong111
/-!
# A199331 via a sifted Liouville sum

For a semiprime shift s, keep odd x = n - s > 1 with every prime factor
greater than the fifth root of x. The factor count is then 1, 2, 3 or 4.
The sign bound gives at least one fifth of the sifted set with even
factor count. The second estimate puts the proportion of products of
four nonunits strictly below one fifth.
-/

namespace OMA.R_oeis_a199331_R3

open OMA.S_oeis_a199331 Finset
open scoped Classical

/-- A one-sided bound on the Liouville sum over sifted shifts. -/
def H1 : Prop := ∀ n : ℕ, 300 < n →
    let S := (Icc 2 n).filter fun x =>
      Odd x ∧ x < x.minFac ^ 5 ∧ IsSemiprime (n - x)
    0 ≤ 3 * (S.card : ℤ) + 5 * ∑ x ∈ S, (-1 : ℤ) ^ x.primeFactorsList.length

/-- An upper sieve bound for the contribution of four nonunit factors. -/
def H2 : Prop := ∀ n : ℕ, 300 < n →
    let S := (Icc 2 n).filter fun x =>
      Odd x ∧ x < x.minFac ^ 5 ∧ IsSemiprime (n - x)
    5 * (S.filter fun x => ∃ a b c d : ℕ,
      1 < a ∧ 1 < b ∧ 1 < c ∧ 1 < d ∧ a*b*c*d = x).card < S.card

lemma two_factors (x : ℕ) : IsSemiprime x ↔ x.primeFactorsList.length = 2 := by
  constructor
  · rintro ⟨p, q, hp, hq, rfl⟩
    rw [(Nat.perm_primeFactorsList_mul hp.ne_zero hq.ne_zero).length_eq,
      Nat.primeFactorsList_prime hp, Nat.primeFactorsList_prime hq]
    rfl
  · intro h
    obtain ⟨p, q, e⟩ := List.length_eq_two.mp h
    have hx : x ≠ 0 := by rintro rfl; simp at h
    refine ⟨p, q, Nat.prime_of_mem_primeFactorsList (n := x) (by simp [e]),
      Nat.prime_of_mem_primeFactorsList (n := x) (by simp [e]), ?_⟩
    simpa [e] using Nat.prod_primeFactorsList hx

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/reductions/oeis-a087942.R2.lean#L27-L30 (via LTS Wiki)
lemma pow_le_of_factors {m q : ℕ} (hm : m ≠ 0) (hq : ∀ p ∈ m.primeFactorsList, q ≤ p) :
    q ^ m.primeFactorsList.length ≤ m := by
  have h := List.pow_card_le_prod m.primeFactorsList q hq
  rwa [Nat.prod_primeFactorsList hm] at h

lemma sifted_sign {x : ℕ} (hx : 2 ≤ x) (hr : x < x.minFac ^ 5) (hs : ¬ IsSemiprime x) :
    (-1 : ℤ) ^ x.primeFactorsList.length + 1 ≤
      2 * (if ∃ a b c d : ℕ, 1 < a ∧ 1 < b ∧ 1 < c ∧ 1 < d ∧ a*b*c*d = x
           then (1 : ℤ) else 0) := by
  have h0 : x ≠ 0 := by omega
  have hlen : x.primeFactorsList.length < 5 := by
    by_contra! h
    refine hr.not_ge ((Nat.pow_le_pow_right (Nat.minFac_prime (by omega : x ≠ 1)).pos h).trans
      (pow_le_of_factors h0 ?_))
    intro p hp
    exact Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList hp).two_le
      (Nat.dvd_of_mem_primeFactorsList hp)
  have hne : x.primeFactorsList.length ≠ 0 := by
    rw [Ne, List.length_eq_zero_iff, Nat.primeFactorsList_eq_nil]
    omega
  rw [two_factors] at hs
  have cases' : x.primeFactorsList.length = 1 ∨ x.primeFactorsList.length = 3 ∨
      x.primeFactorsList.length = 4 := by omega
  rcases cases' with h | h | h
  · rw [h]; split <;> norm_num
  · rw [h]; split <;> norm_num
  · obtain ⟨a,b,c,d,e⟩ := List.length_eq_four.mp h
    have ht : ∀ p ∈ [a,b,c,d], 1 < p := by
      intro p hp
      exact (Nat.prime_of_mem_primeFactorsList (n := x) (by rwa [e])).one_lt
    have he : a*b*c*d = x := by
      simpa [e, mul_assoc] using Nat.prod_primeFactorsList h0
    have hfour : ∃ a b c d : ℕ, 1 < a ∧ 1 < b ∧ 1 < c ∧ 1 < d ∧ a*b*c*d = x :=
      ⟨a,b,c,d,ht a (by simp),ht b (by simp),ht c (by simp),ht d (by simp),he⟩
    rw [h, if_pos hfour]
    norm_num

lemma large (h1 : H1) (h2 : H2) {n : ℕ} (hn : 300 < n) :
    ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = n := by
  let S := (Icc 2 n).filter fun x =>
    Odd x ∧ x < x.minFac ^ 5 ∧ IsSemiprime (n - x)
  let P := fun x : ℕ => ∃ a b c d : ℕ, 1 < a ∧ 1 < b ∧ 1 < c ∧ 1 < d ∧ a*b*c*d = x
  have hl : 0 ≤ 3 * (S.card : ℤ) + 5 * ∑ x ∈ S, (-1 : ℤ) ^ x.primeFactorsList.length := h1 n hn
  have hu : 5 * (S.filter P).card < S.card := h2 n hn
  by_contra h
  have bound : (∑ x ∈ S, ((-1 : ℤ) ^ x.primeFactorsList.length + 1)) ≤
      ∑ x ∈ S, 2 * (if P x then (1 : ℤ) else 0) := by
    apply sum_le_sum
    intro x hx
    obtain ⟨hx', _, hr, hb⟩ := mem_filter.mp hx
    obtain ⟨hx2, hxn⟩ := mem_Icc.mp hx'
    exact sifted_sign hx2 hr (fun ha => h ⟨x,n-x,ha,hb,Nat.add_sub_of_le hxn⟩)
  have hcount : ((S.filter P).card : ℤ) = ∑ x ∈ S, if P x then (1 : ℤ) else 0 :=
    natCast_card_filter P S
  rw [sum_add_distrib, sum_const, nsmul_one, ← mul_sum, ← hcount] at bound
  omega

set_option maxRecDepth 4096 in
lemma finite_check : ∀ n < 301, 1 ≤ n →
    ((¬ ∃ a < 301, a ≤ n ∧ a.primeFactorsList.length = 2 ∧
      (n-a).primeFactorsList.length = 2) ↔
      n ∈ ({1,2,3,4,5,6,7,9,11,17,22,33} : Finset ℕ)) := by
  decide +kernel

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a199331.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 300
  · rw [← finite_check n (by omega) hn]
    apply not_congr
    constructor
    · rintro ⟨a,b,ha,hb,rfl⟩
      exact ⟨a,by omega,by omega,(two_factors a).mp ha,by simpa using (two_factors b).mp hb⟩
    · rintro ⟨a,_,ha,hs,ht⟩
      exact ⟨a,n-a,(two_factors a).mpr hs,(two_factors _).mpr ht,Nat.add_sub_of_le ha⟩
  · constructor
    · intro he
      exact (he (large h1 h2 (by omega : 300 < n))).elim
    · intro he
      simp only [mem_insert, mem_singleton] at he
      omega

end OMA.R_oeis_a199331_R3
