import OMAStatements.S_oeis_a176545

-- Reduction oeis-a176545.R2 of A176545
-- Credit: @teamwong111

/-!
For every positive k up to 218 we verify a proper divisor of the Mersenne
number whenever the quadratic exponent p is prime. The sieve and all
divisibility checks run in the kernel. Divisors through k = 45 come from
the first reduction, and the remaining ones from GIMPS exponent reports
at https://www.mersenne.org/M31481 and the corresponding pages for each p.

For larger k, a prime q = 2tp + 1 congruent to 7 modulo 8 with t odd
and t ≤ p gives a proper divisor whenever 2 is a t-th power modulo q.
The remaining exponents satisfy the square condition 2p + 39 = (2k + 7)².
If the Mersenne number is prime, one step before reaching zero the
Lucas-Lehmer orbit must hit one of two explicit residues. The two open
hypotheses exclude these hits separately.
-/

namespace OMA.R_oeis_a176545_R2

open LucasLehmer

lemma penultimate (p : ℕ) (h : 3 ≤ p) (hp : (mersenne p).Prime) :
    sZMod p (p - 3) = 2 ^ ((p + 1) / 2) ∨ sZMod p (p - 3) = -(2 ^ ((p + 1) / 2)) := by
  have : Fact (2 ^ p - 1).Prime := ⟨hp⟩
  have ho := hp.of_mersenne.odd_of_ne_two (by omega)
  have hlast : sZMod p (p - 2) = 0 := lucas_lehmer_necessity p h hp
  rw [show p - 2 = p - 3 + 1 by omega, sZMod, sub_eq_zero] at hlast
  have he : (2 : ZMod (2 ^ p - 1)) ^ p = 1 := by
    change (2 : ZMod (mersenne p)) ^ p = 1
    have hc := congrArg (fun n : ℕ => (n : ZMod (mersenne p))) (succ_mersenne p)
    simpa only [Nat.cast_add, ZMod.natCast_self, Nat.cast_one, zero_add, Nat.cast_pow,
      Nat.cast_ofNat] using hc.symm
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  obtain ⟨n, hn⟩ := ho
  rw [hlast, ← pow_mul, show (p + 1) / 2 * 2 = p + 1 by omega, pow_succ, he, one_mul]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a176545.R1.lean (via LTS Wiki)
-- Adapted from the proper divisor argument of @hafidh561.
lemma certificate (p d : ℕ) (hd : 1 < d)
    (hlt : d + 1 < 2 ^ p) (he : (2 : ZMod d) ^ p = 1) : ¬ (mersenne p).Prime := by
  intro h
  have hcast : ((1 : ℕ) : ZMod d) = ((2 ^ p : ℕ) : ZMod d) := by
    push_cast
    exact he.symm
  have hmodEq := (ZMod.natCast_eq_natCast_iff 1 (2 ^ p) d).mp hcast
  have hdvd : d ∣ 2 ^ p - 1 := (Nat.modEq_iff_dvd' Nat.one_le_two_pow).mp hmodEq
  have heq : 2 ^ p - 1 = d := (h.dvd_iff_eq (by omega)).mp hdvd
  omega

/-- A small prime with a power residue witness supplies a proper divisor.
For t = 3 this only requires a cube root of 2 modulo 6p + 1. -/
lemma power_divisor (p t q : ℕ) (hp : 8 ≤ p) (ht : t ≤ p) (ho : Odd t)
    (hq : q = 2 * t * p + 1) (hprime : q.Prime) (h7 : q % 8 = 7)
    (x : ZMod q) (hx : x ^ t = 2) : ¬ (mersenne p).Prime := by
  have bound : 2 * p * p + 2 < 2 ^ p := by
    clear ht hq
    induction p, hp using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      rw [pow_succ]
      nlinarith [Nat.mul_le_mul_left n hn]
  apply certificate p q hprime.one_lt (by nlinarith)
  have : Fact q.Prime := ⟨hprime⟩
  have hleg : legendreSym q 2 = 1 := by
    rw [legendreSym.at_two (by omega), ZMod.χ₈_nat_eq_if_mod_eight]
    omega
  have half : (2 : ZMod q) ^ (t * p) = 1 := by
    have hh := legendreSym.eq_pow q 2
    rw [hleg, show q / 2 = t * p by rw [hq, mul_assoc]; omega] at hh
    simpa using hh.symm
  obtain ⟨u, hu⟩ := ho
  have hnz : x ≠ 0 := by
    intro h
    rw [← hx, h, zero_pow (by omega : t ≠ 0), zero_pow (Nat.mul_ne_zero (by omega : t ≠ 0) (by omega : p ≠ 0))] at half
    exact zero_ne_one half
  have twice : (2 : ZMod q) ^ (2 * p) = 1 := by
    rw [← hx, ← pow_mul, show t * (2 * p) = q - 1 by rw [hq, Nat.add_sub_cancel]; ring]
    exact ZMod.pow_card_sub_one_eq_one hnz
  rw [show t * p = 2 * p * u + p by rw [hu]; ring, pow_add, pow_mul, twice,
    one_pow, one_mul] at half
  exact half

/- At index k the table supplies a proper divisor of p or of 2^p - 1.
The unused zeroth entry keeps the indices identical to the parameter k. -/
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
lemma initial (k : ℕ) (hk : 1 ≤ k) (hb : k ≤ 218)
    (hp : (2 * k ^ 2 + 14 * k + 5).Prime) : ¬ (mersenne (2 * k ^ 2 + 14 * k + 5)).Prime := by
  let ds : List ℕ :=
    [0, 3, 13367, 5, 3, 5, 7, 3, 5, 40122362455616221971122353, 3, 856971565399, 2767, 3,
     104369, 5, 3, 419273207, 5, 3, 5, 4742897, 3, 5, 3788526319, 3, 175543, 7, 3, 7, 5, 3,
     41, 5, 3, 5, 7, 3, 5, 21559, 3, 7, 13, 3, 6393188928634500752988047, 5, 3,
     40911503911841, 5, 3, 5, 31, 3, 5, 19, 3, 23, 7, 3, 4847218054303, 5, 3, 7, 5, 3, 5, 31,
     3, 5, 7, 3, 7, 19, 3, 67, 5, 3, 103529, 5, 3, 5, 13, 3, 5, 41, 3, 288146009, 9816601, 3,
     8522244301146113, 5, 3, 7, 5, 3, 5, 131, 3, 5, 7, 3, 12219761, 23, 3, 7, 5, 3, 13, 5, 3,
     5, 7, 3, 5, 41, 3, 9304367, 2495807, 3, 89, 5, 3, 29627902417, 5, 3, 5, 433593451909063,
     3, 5, 19, 3, 46213759, 7, 3, 7, 5, 3, 18193344966343, 5, 3, 5, 7, 3, 5, 23, 3, 7,
     42520217431, 3, 19, 5, 3, 303156216710521352149630299041, 5, 3, 5, 181, 3, 5, 13, 3,
     48041689, 7, 3, 2092381087, 5, 3, 7, 5, 3, 5, 23, 3, 5, 7, 3, 7, 58751319311, 3, 932303,
     5, 3, 107, 5, 3, 5, 19, 3, 5, 1037303, 3, 453847, 9875302473774019018648591, 3, 23, 5,
     3, 7, 5, 3, 5, 42399860809, 3, 5, 7, 3, 19, 41, 3, 7, 5, 3, 2540676961, 5, 3, 5, 7, 3,
     5]
  let valid := fun i : ℕ =>
    let p := 2 * i ^ 2 + 14 * i + 5
    let d := ds[i]?.getD 0
    decide (1 < d ∧ ((d < p ∧ p % d = 0) ∨ (d + 1 < 2 ^ p ∧ 2 ^ p % d = 1)))
  have checked : (List.range' 1 218).all valid = true := by
    unfold valid ds
    decide +kernel
  have he := List.all_eq_true.mp checked k (List.mem_range'_1.mpr ⟨hk, by omega⟩)
  simp only [valid, decide_eq_true_eq] at he
  let p := 2 * k ^ 2 + 14 * k + 5
  let d := ds[k]?.getD 0
  change 1 < d ∧ ((d < p ∧ p % d = 0) ∨ (d + 1 < 2 ^ p ∧ 2 ^ p % d = 1)) at he
  rcases he with ⟨hd, ⟨hlt, hmod⟩ | ⟨hlt, hmod⟩⟩
  · have heq : p = d := (hp.dvd_iff_eq (by omega : d ≠ 1)).mp (Nat.dvd_of_mod_eq_zero hmod)
    exact (hlt.ne heq.symm).elim
  · apply certificate p d hd hlt
    have heq : 1 ≡ 2 ^ p [MOD d] := (Nat.mod_eq_of_lt hd).trans hmod.symm
    have hc := (ZMod.natCast_eq_natCast_iff 1 (2 ^ p) d).mpr heq
    simpa using hc.symm

/-- A prime exponent in this family is 5 mod 12. -/
lemma exponent_mod (k : ℕ) (hp : (2 * k ^ 2 + 14 * k + 5).Prime) :
    (2 * k ^ 2 + 14 * k + 5) % 12 = 5 := by
  have h : (2 * k ^ 2 + 14 * k + 5) % 12 = 5 ∨ (2 * k ^ 2 + 14 * k + 5) % 12 = 9 := by
    have residues : ∀ i : Fin 12, (2 * i.val ^ 2 + 14 * i.val + 5) % 12 = 5 ∨
        (2 * i.val ^ 2 + 14 * i.val + 5) % 12 = 9 := by decide
    have he : (2 * k ^ 2 + 14 * k + 5) % 12 =
        (2 * (k % 12) ^ 2 + 14 * (k % 12) + 5) % 12 := by
      have e := (Nat.mod_modEq k 12).symm
      exact (((e.pow 2).mul_left 2).add (e.mul_left 14)).add_right 5
    rw [he]
    exact residues ⟨k % 12, by omega⟩
  rcases h with h | h
  · exact h
  have he := (hp.dvd_iff_eq (by decide : 3 ≠ 1)).mp (by omega)
  omega

/-- Exclude the positive square root of 2 at the penultimate iteration. -/
def H1 : Prop :=
  ∀ p : ℕ, 98993 ≤ p → p.Prime → p % 12 = 5 → IsSquare (2 * p + 39) →
    (∀ t : ℕ, t ≤ p → Odd t → (2 * t * p + 1) % 8 = 7 → (2 * t * p + 1).Prime →
      ∀ x : ZMod (2 * t * p + 1), x ^ t ≠ 2) →
    sZMod p (p - 3) ≠ 2 ^ ((p + 1) / 2)

/-- Exclude the opposite square root on the same residual set. -/
def H2 : Prop :=
  ∀ p : ℕ, 98993 ≤ p → p.Prime → p % 12 = 5 → IsSquare (2 * p + 39) →
    (∀ t : ℕ, t ≤ p → Odd t → (2 * t * p + 1) % 8 = 7 → (2 * t * p + 1).Prime →
      ∀ x : ZMod (2 * t * p + 1), x ^ t ≠ 2) →
    sZMod p (p - 3) ≠ -(2 ^ ((p + 1) / 2))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a176545.main := by
  intro h1 h2 k hk hp hm
  by_cases h : k ≤ 218
  · exact initial k hk h hp hm
  let p := 2 * k ^ 2 + 14 * k + 5
  have hlarge : 98993 ≤ p := by
    dsimp [p]
    nlinarith [show 219 ≤ k by omega]
  have hsq : IsSquare (2 * p + 39) := ⟨2 * k + 7, by dsimp [p]; ring⟩
  have hfilter : ∀ t : ℕ, t ≤ p → Odd t → (2 * t * p + 1) % 8 = 7 →
      (2 * t * p + 1).Prime → ∀ x : ZMod (2 * t * p + 1), x ^ t ≠ 2 := by
    intro t ht ho h7 hq x hx
    exact power_divisor p t _ (by omega) ht ho rfl hq h7 x hx hm
  rcases penultimate p (by omega) hm with hpos | hneg
  · exact h1 p hlarge hp (exponent_mod k hp) hsq hfilter hpos
  · exact h2 p hlarge hp (exponent_mod k hp) hsq hfilter hneg

end OMA.R_oeis_a176545_R2
