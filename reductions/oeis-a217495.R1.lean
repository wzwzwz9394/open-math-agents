import OMAStatements.S_oeis_a217495
import Mathlib.NumberTheory.LucasLehmer

-- Reduction oeis-a217495.R1
-- Credit: @teamwong111

/-!
For n ≤ 523 the only input left is n = 248, with exponent 134437.
A small prime of the form
2kp+1 with k ≡ 3 mod 4 and 2 a kth power gives a proper divisor.
For the remaining exponents the two hypotheses exclude the two possible
values of the penultimate Lucas–Lehmer residue.
-/

namespace OMA.R_oeis_a217495_R1

open OMA.S_oeis_a217495 LucasLehmer

private lemma input_class (n : ℕ) (hp : (f n).Prime) : n % 3 = 2 := by
  have hl : 3 < f n := by unfold f; omega
  by_contra h
  have hd : 3 ∣ f n := by
    have hc : n = 3 * (n / 3) ∨ n = 3 * (n / 3) + 1 := by omega
    unfold f
    rcases hc with e | e <;> rw [e] <;> ring_nf <;> omega
  rcases hp.eq_one_or_self_of_dvd 3 hd with h | h <;> omega

private lemma exponent_class (n : ℕ) (hp : (f n).Prime) : f n % 36 = 13 := by
  have hn := input_class n hp
  let k := n / 3
  have e : n = 3 * k + 2 := by dsimp [k]; omega
  obtain ⟨m, hm⟩ := (Nat.even_mul_succ_self k).two_dvd
  have he : f n = 36 * (m + 4 * k + 3) + 13 := by
    unfold f
    rw [e]
    nlinarith [hm]
  omega

private lemma proper_bound {p : ℕ} (h : 20 ≤ p) : 2 * p ^ 3 + 2 < 2 ^ p := by
  induction p, h using Nat.le_induction with
  | base => norm_num
  | succ p hp ih =>
    rw [pow_succ 2 p]
    nlinarith [Nat.mul_le_mul_right (p ^ 2) hp, Nat.mul_le_mul_right p hp]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/reductions/oeis-a176547.R1.lean#L66-L100 (via LTS Wiki)
-- Credit: @julianibarz
-- Generalize the cubic argument to every k congruent to 3 modulo 4 up to p².
private lemma power_factor {p k : ℕ} (hl : 20 ≤ p) (hp : p % 4 = 1)
    (hk : k % 4 = 3) (hb : k ≤ p ^ 2) (hq : (2 * k * p + 1).Prime)
    (hc : ∃ u : ZMod (2 * k * p + 1), u ^ k = 2) : ¬ (2 ^ p - 1).Prime := by
  let q := 2 * k * p + 1
  have : Fact q.Prime := ⟨hq⟩
  have hq7 : q % 8 = 7 := by
    have eq : q = 8 * ((k / 4) * p + 3 * (p / 4)) + 7 := by
      dsimp [q]
      nlinarith [congrArg (fun a : ℕ => a * p) (show k = 4 * (k / 4) + 3 by omega),
        show p = 4 * (p / 4) + 1 by omega]
    omega
  have htwo : (2 : ZMod q) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 q).mp (by exact_mod_cast h)
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  have hs := (ZMod.exists_sq_eq_two_iff (p := q) (by omega)).2 (Or.inr hq7)
  have hpow := (ZMod.euler_criterion q htwo).mp hs
  have eq : q = 2 * (p * k) + 1 := by dsimp [q]; ring
  rw [show q / 2 = p * k by omega, pow_mul] at hpow
  obtain ⟨u, hu⟩ := hc
  change u ^ k = (2 : ZMod q) at hu
  have hu0 : u ≠ 0 := by
    intro he
    exact htwo (by simpa [he, zero_pow (show k ≠ 0 by omega)] using hu.symm)
  have hsq : ((2 : ZMod q) ^ p) ^ 2 = 1 := by
    rw [← pow_mul, ← hu, ← pow_mul, show k * (p * 2) = q - 1 by rw [eq]; simp; ring]
    exact ZMod.pow_card_sub_one_eq_one hu0
  have hone : (2 : ZMod q) ^ p = 1 := by
    rw [show k = 2 * (k / 2) + 1 by omega, pow_succ, pow_mul, hsq, one_pow, one_mul] at hpow
    exact hpow
  have hd : q ∣ 2 ^ p - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow,
      Nat.cast_ofNat, Nat.cast_one, hone, sub_self]
  have hlt : q < 2 ^ p - 1 := by
    have hle : q ≤ 2 * p ^ 3 + 1 := by
      rw [eq]
      nlinarith [Nat.mul_le_mul_left p hb]
    have := proper_bound hl
    omega
  intro hm
  rcases hm.eq_one_or_self_of_dvd q hd with h | h <;> omega

private lemma penultimate {p : ℕ} (h : 3 ≤ p) (ho : p % 36 = 13)
    (hm : (2 ^ p - 1).Prime) :
    sZMod p (p - 3) = 2 ^ ((p+1)/2) ∨ sZMod p (p - 3) = -(2 ^ ((p+1)/2)) := by
  have : Fact (2 ^ p - 1).Prime := ⟨hm⟩
  have hz := lucas_lehmer_necessity p h hm
  change sZMod p (p - 2) = 0 at hz
  rw [show p - 2 = p - 3 + 1 by omega, sZMod] at hz
  have two : (2 : ZMod (2 ^ p - 1)) ^ p = 1 := by
    have e := ZMod.natCast_self (2 ^ p - 1)
    rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at e
    exact sub_eq_zero.mp e
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [sub_eq_zero.mp hz, ← pow_mul, show (p + 1) / 2 * 2 = p + 1 by omega,
    pow_succ, two, one_mul]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a217495.R2.H2.R1.H1.lean (via LTS Wiki)
-- Credit: @mattdax
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c0e3ec23f8e58645c65641185b037a5eb204880c/proofs/oeis-a243891.R1.H1.lean (via LTS Wiki)
-- Credit: @mikkolaaks0
-- Apply the factorial sieve to n = 3k+2. The Lucas–Lehmer
-- computation covers 7321. The exponent 134437 stays in the two sign cases.

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private lemma residue7321 : ¬ LucasLehmerTest 7321 :=
  LucasLehmer.norm_num_ext.testFalseHelper 7321 rfl (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma candidates (k : ℕ) (hk : k ≤ 173) :
    (f (3 * k + 2)).gcd (Nat.factorial 760) = 1 →
    f (3 * k + 2) = 769 ∨ f (3 * k + 2) = 1381 ∨ f (3 * k + 2) = 1741 ∨
    f (3 * k + 2) = 2137 ∨ f (3 * k + 2) = 3037 ∨ f (3 * k + 2) = 3541 ∨
    f (3 * k + 2) = 4657 ∨ f (3 * k + 2) = 7321 ∨ f (3 * k + 2) = 9697 ∨
    f (3 * k + 2) = 22441 ∨ f (3 * k + 2) = 26437 ∨ f (3 * k + 2) = 30757 ∨
    f (3 * k + 2) = 35401 ∨ f (3 * k + 2) = 37021 ∨ f (3 * k + 2) = 38677 ∨
    f (3 * k + 2) = 47497 ∨ f (3 * k + 2) = 49369 ∨ f (3 * k + 2) = 55201 ∨
    f (3 * k + 2) = 61357 ∨ f (3 * k + 2) = 72337 ∨ f (3 * k + 2) = 79357 ∨
    f (3 * k + 2) = 81769 ∨ f (3 * k + 2) = 96997 ∨ f (3 * k + 2) = 99661 ∨
    f (3 * k + 2) = 105097 ∨ f (3 * k + 2) = 134437 ∨ f (3 * k + 2) = 188869 ∨
    f (3 * k + 2) = 207769 ∨ f (3 * k + 2) = 211657 ∨ f (3 * k + 2) = 227569 ∨
    f (3 * k + 2) = 256801 ∨ f (3 * k + 2) = 306301 ∨ f (3 * k + 2) = 330241 ∨
    f (3 * k + 2) = 469237 ∨ f (3 * k + 2) = 480937 ∨ f (3 * k + 2) = 492781 ∨
    f (3 * k + 2) = 510817 ∨ f (3 * k + 2) = 523021 := by
  interval_cases k <;> decide +kernel

private lemma factor (p d : ℕ) (h : 1 < d ∧ d < 2 ^ p - 1 ∧ (2 ^ p - 1) % d = 0) :
    ¬ (2 ^ p - 1).Prime := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_iff_mod_eq_zero.mpr h.2.2) with he | he
  · exact h.1.ne' he
  · exact h.2.1.ne he

-- Divisor data from the GIMPS exponent reports, e.g. https://www.mersenne.org/M26437
-- Each inequality and remainder is checked by the kernel.
set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma initial (n : ℕ) (hp : (f n).Prime) (h : f n < 573277)
    (hne : f n ≠ 134437) :
    ¬ (2 ^ f n - 1).Prime := by
  have hl : 11 ≤ n := by
    by_contra! hsmall
    interval_cases n <;> norm_num [f] at hp
  have hb : 760 < f n := by unfold f; nlinarith
  have hn : n ≤ 523 := by
    unfold f at h
    by_contra! hbig
    nlinarith
  have hm := input_class n hp
  obtain ⟨k, hk, rfl⟩ : ∃ k : ℕ, k ≤ 173 ∧ n = 3 * k + 2 := ⟨n / 3, by omega, by omega⟩
  have hc := candidates k hk (hp.coprime_factorial_of_lt hb)
  rcases hc with
    e | e | e | e | e | e | e | e | e | e | e | e |
    e | e | e | e | e | e | e | e | e | e | e | e |
    e | e | e | e | e | e | e | e | e | e | e | e |
    e | e <;> rw [e]
  · exact factor 769 1591805393 (by decide +kernel)
  · exact factor 1381 8287 (by decide +kernel)
  · exact factor 1741 1002817 (by decide +kernel)
  · exact factor 2137 434527865148151913428610180914321766584011558417928142522774921 (by decide +kernel)
  · exact factor 3037 18223 (by decide +kernel)
  · exact factor 3541 764857 (by decide +kernel)
  · exact factor 4657 1145623 (by decide +kernel)
  · exact fun hm => residue7321 (lucas_lehmer_necessity 7321 (by decide) hm)
  · exact factor 9697 724126946527 (by decide +kernel)
  · exact factor 22441 6030053068889 (by decide +kernel)
  · exact factor 26437 453850860180983 (by decide +kernel)
  · exact factor 30757 46443071 (by decide +kernel)
  · exact factor 35401 397009735058565241 (by decide +kernel)
  · exact factor 37021 592337 (by decide +kernel)
  · exact factor 38677 165761886601 (by decide +kernel)
  · exact factor 47497 600193728656752999 (by decide +kernel)
  · exact factor 49369 43824072484998382936869596915537432743 (by decide +kernel)
  · exact factor 55201 582656884799259742966873 (by decide +kernel)
  · exact factor 61357 981713 (by decide +kernel)
  · exact factor 72337 93816106348524962569 (by decide +kernel)
  · exact factor 79357 312240550744828591 (by decide +kernel)
  · exact factor 81769 14611894755415828943 (by decide +kernel)
  · exact factor 96997 3471973472057 (by decide +kernel)
  · exact factor 99661 597967 (by decide +kernel)
  · exact factor 105097 182170665820718347103343591199 (by decide +kernel)
  · exact (hne e).elim
  · exact factor 188869 888439777 (by decide +kernel)
  · exact factor 207769 277791723919 (by decide +kernel)
  · exact factor 211657 24975527 (by decide +kernel)
  · exact factor 227569 25487729 (by decide +kernel)
  · exact factor 256801 1540807 (by decide +kernel)
  · exact factor 306301 9189031 (by decide +kernel)
  · exact factor 330241 37309441601009098439 (by decide +kernel)
  · exact factor 469237 1024821115793 (by decide +kernel)
  · exact factor 480937 3587373528559 (by decide +kernel)
  · exact factor 492781 579510457 (by decide +kernel)
  · exact factor 510817 3064903 (by decide +kernel)
  · exact factor 523021 3138127 (by decide +kernel)

def H1 : Prop :=
  ∀ p : ℕ, (p = 134437 ∨ 573277 ≤ p) → p.Prime → p % 36 = 13 → IsSquare (2 * p + 487) →
    (∀ k : ℕ, k % 4 = 3 → k ≤ p ^ 2 → (2 * k * p + 1).Prime →
      ¬ ∃ u : ZMod (2 * k * p + 1), u ^ k = 2) →
    sZMod p (p - 3) ≠ (2 ^ ((p + 1) / 2))

def H2 : Prop :=
  ∀ p : ℕ, (p = 134437 ∨ 573277 ≤ p) → p.Prime → p % 36 = 13 → IsSquare (2 * p + 487) →
    (∀ k : ℕ, k % 4 = 3 → k ≤ p ^ 2 → (2 * k * p + 1).Prime →
      ¬ ∃ u : ZMod (2 * k * p + 1), u ^ k = 2) →
    sZMod p (p - 3) ≠ -(2 ^ ((p + 1) / 2))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a217495.main := by
  intro pos neg n hp
  by_cases hl : f n = 134437 ∨ 573277 ≤ f n
  case neg => exact initial n hp (by omega) (by omega)
  have he := exponent_class n hp
  have hs : IsSquare (2 * f n + 487) := ⟨2 * n + 23, by unfold f; ring⟩
  generalize f n = p at hp hl he hs ⊢
  intro hm
  have ha : ∀ k : ℕ, k % 4 = 3 → k ≤ p ^ 2 → (2 * k * p + 1).Prime →
      ¬ ∃ u : ZMod (2 * k * p + 1), u ^ k = 2 := by
    intro k hk hb hq hc
    exact power_factor (p := p) (k := k) (by omega) (by omega) hk hb hq hc hm
  exact (penultimate (p := p) (by omega) he hm).elim
    (pos p hl hp he hs ha) (neg p hl hp he hs ha)

end OMA.R_oeis_a217495_R1
