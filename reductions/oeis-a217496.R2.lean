import OMAStatements.S_oeis_a217496

-- Reduction oeis-a217496.R2 of A217496: Primes of the form 2*n^2 + 50*n + 23.
-- Credit: @teamwong111
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a217496_R2

open OMA.S_oeis_a217496

/-!
Each entry at index n is a proper divisor of either f n or its Mersenne number.
The three zeros are exceptions handled by the Lucas-Lehmer test.
Larger divisors from FactorDB, independently checked here by the kernel.
-/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma certificates (n : ℕ) (hn : n ≤ 300) :
    f n = 8291 ∨ f n = 43223 ∨ f n = 55823 ∨
    ∃ d : ℕ, 1 < d ∧ ((d < f n ∧ f n % d = 0) ∨
      (d < 2 ^ f n - 1 ∧ (2 ^ f n - 1) % d = 0)) := by
  let ds : List ℕ :=
    [47, 3, 263, 383, 3, 17, 5, 3, 19, 5,
      3, 5, 1823, 3, 5, 2447, 3, 2903, 33788630721577, 3,
      120319, 5, 3, 23, 5, 3, 5, 19, 3, 5,
      2312809, 3, 107423446849988119, 7703, 3, 41, 5, 3, 17, 5,
      3, 5, 2828212481, 3, 5, 12647, 3, 248207439687089, 79, 3,
      14243534274472525406257, 5, 3, 0, 5, 3, 5, 18743, 3, 5,
      1846703167, 3, 19, 41, 3, 19, 5, 3, 25343, 5,
      3, 5, 17, 3, 5, 83, 3, 409007, 32183, 3,
      33647, 5, 3, 29, 5, 3, 5, 109, 3, 5,
      17, 3, 23, 127, 3, 29, 5, 3, 59, 5,
      3, 5, 27434999, 3, 5, 89, 3, 17, 57503, 3,
      59447, 5, 3, 23, 5, 3, 5, 41, 3, 5,
      97, 3, 19, 17, 3, 157, 5, 3, 5124066487, 5,
      3, 5, 113, 3, 5, 0, 3, 89, 19, 3,
      17, 5, 3, 53, 5, 3, 5, 101183, 3, 5,
      53, 3, 1566266777, 29, 3, 0, 5, 3, 17, 5,
      3, 5, 445271453736234815620315013716567606571177, 3, 5, 35057903581206027911, 3, 11290577, 3632777, 3,
      29, 5, 3, 6236892761808473, 5, 3, 5, 233, 3, 5,
      147647, 3, 23, 271, 3, 4721905574447, 5, 3, 71138569, 5,
      3, 5, 17, 3, 5, 19, 3, 6393842281, 19, 3,
      11416588837623720635128325641321, 5, 3, 53, 5, 3, 5, 23, 3, 5,
      269, 3, 15277673, 202823, 3, 109, 5, 3, 211943, 5,
      3, 5, 229, 3, 5, 17, 3, 41, 23, 3,
      23, 5, 3, 19, 5, 3, 5, 223, 3, 5,
      29, 3, 17, 17, 3, 113, 5, 3, 298219063, 5,
      3, 5, 19, 3, 5, 19, 3, 29, 13144591, 3,
      17, 5, 3, 127, 5, 3, 5, 277, 3, 5,
      107, 3, 1014904217498868549823, 325463, 3, 59, 5, 3, 336983, 5,
      3, 5, 157, 3, 5, 79, 3, 358223, 349442719, 3,
      19, 5, 3, 17, 5, 3, 5, 23, 3, 5,
      3010419103199]
  have hc : ∀ i : Fin 301, let p := f i.val
                          let d := ds[i.val]?.getD 0
                          p = 8291 ∨ p = 43223 ∨ p = 55823 ∨
                            (1 < d ∧ ((d < p ∧ p % d = 0) ∨
                              (d < 2 ^ p - 1 ∧ (2 ^ p - 1) % d = 0))) := by
    unfold ds
    decide +kernel
  rcases hc ⟨n, by omega⟩ with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr ⟨_, h⟩))

lemma nonprime {m d : ℕ} (hd : 1 < d) (hlt : d < m) (hmod : m % d = 0) :
    ¬ m.Prime := by
  intro hm
  rcases hm.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega

/-!
The usual Lucas-Lehmer recurrence, forcing each remainder with Nat.casesOn
before the next squaring so that kernel evaluation does not accumulate thunks.
-/
open LucasLehmer.norm_num_ext

lemma ll_cert (p : ℕ) (hp : 3 ≤ p)
    (h : let q := 2 ^ p - 1
         0 < Nat.rec (motive := fun _ => ℕ → ℕ) id
           (fun _ f a => Nat.casesOn ((a ^ 2 + (q - 2)) % q) (f 0) (fun k => f (k + 1)))
           (p - 2) (4 % q)) :
    ¬ (mersenne p).Prime := by
  let q := 2 ^ p - 1
  let step : ℕ → ℕ := fun a => (a ^ 2 + (q - 2)) % q
  let go : ℕ → ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ) id
    (fun _ f a => Nat.casesOn (step a) (f 0) (fun k => f (k + 1)))
  have eval (i a : ℕ) : go i a = step^[i] a := by
    induction i generalizing a with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply]
      change Nat.casesOn (motive := fun _ => ℕ) (step a) (go i 0) (fun k => go i (k + 1)) = _
      generalize step a = t
      cases t <;> exact ih _
  have spec (i : ℕ) : step^[i] (4 % q) = sModNat q i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih]
      rfl
  change 0 < go (p - 2) (4 % q) at h
  rw [eval, spec] at h
  intro hm
  have hz := (LucasLehmer.residue_eq_zero_iff_sMod_eq_zero p (by omega)).mp
    (lucas_lehmer_necessity p hp hm)
  rw [← sModNat_eq_sMod p _ (by omega), Int.natCast_eq_zero] at hz
  exact h.ne' hz

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
lemma initial (n : ℕ) (hn : n ≤ 300) (hp : (f n).Prime) :
    ¬ (mersenne (f n)).Prime := by
  rcases certificates n hn with h | h | h | ⟨d, hd, h | h⟩
  · rw [h]
    exact ll_cert 8291 (by decide) (by decide +kernel)
  · rw [h]
    exact ll_cert 43223 (by decide) (by decide +kernel)
  · rw [h]
    exact ll_cert 55823 (by decide) (by decide +kernel)
  · exact (nonprime hd h.1 h.2 hp).elim
  · exact nonprime hd h.1 h.2

/-!
For the tail the two signs of the penultimate Lucas-Lehmer residue give
separate obstructions. In both cases we first screen for small primes
q = 2kp + 1 for which 2 is a (2k)-th power. This includes the Euler
case k = 1 since p = 11 mod 12 implies 2p + 1 = 7 mod 8. For example
n = 477 survives the Euler case but is disposed of by k = 4, x = 496677.
-/

/-- Exclude the positive penultimate residue after the small-prime screen. -/
def H1 : Prop :=
  ∀ p : ℕ, 195023 < p → p.Prime → p % 12 = 11 → IsSquare (2 * p + 579) →
    (∀ k : ℕ, 1 ≤ k → k ≤ p → (2 * k * p + 1).Prime →
      ∀ x : ZMod (2 * k * p + 1), x ^ (2 * k) ≠ 2) →
    LucasLehmer.sZMod p (p - 3) ≠ 2 ^ ((p + 1) / 2)

/-- Exclude the negative penultimate residue after the small-prime screen. -/
def H2 : Prop :=
  ∀ p : ℕ, 195023 < p → p.Prime → p % 12 = 11 → IsSquare (2 * p + 579) →
    (∀ k : ℕ, 1 ≤ k → k ≤ p → (2 * k * p + 1).Prime →
      ∀ x : ZMod (2 * k * p + 1), x ^ (2 * k) ≠ 2) →
    LucasLehmer.sZMod p (p - 3) ≠ -(2 ^ ((p + 1) / 2))

lemma shape (n : ℕ) : 2 * f n + 579 = (2 * n + 25) ^ 2 := by
  unfold f
  ring

lemma congruence (n : ℕ) (hp : (f n).Prime) : f n % 12 = 11 := by
  have hr : (2 * f n + 579) % 24 = 1 ∨ (2 * f n + 579) % 24 = 9 := by
    rw [shape, Nat.pow_mod]
    have hu := Nat.mod_lt (2 * n + 25) (by decide : 0 < 24)
    have ho : (2 * n + 25) % 24 % 2 = 1 := by omega
    generalize (2 * n + 25) % 24 = r at *
    interval_cases r <;> first | contradiction | decide
  have h3 : ¬ 3 ∣ f n := by
    intro hd
    have h23 : 23 ≤ f n := by unfold f; omega
    rcases hp.eq_one_or_self_of_dvd 3 hd with h | h <;> omega
  omega

lemma bound (p : ℕ) (hp : 8 ≤ p) : 2 * p * p + 2 < 2 ^ p := by
  induction p, hp using Nat.le_induction with
  | base => decide
  | succ p hp ih =>
    rw [pow_succ]
    nlinarith [Nat.mul_le_mul_right p hp]

-- Generalization of the power-residue argument to arbitrary k.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/reductions/oeis-a217494.R2.lean#L113-L145 (via LTS Wiki)
lemma screen (p : ℕ) (hp : 8 ≤ p) (hm : (mersenne p).Prime)
    (k : ℕ) (hk : 1 ≤ k) (hkp : k ≤ p) (hq : (2 * k * p + 1).Prime)
    (x : ZMod (2 * k * p + 1)) : x ^ (2 * k) ≠ 2 := by
  intro hx
  let q := 2 * k * p + 1
  have : Fact q.Prime := ⟨hq⟩
  have hq2 : 2 < q := by dsimp [q]; nlinarith
  have h20 : (2 : ZMod q) ≠ 0 := fun h =>
    (Nat.not_dvd_of_pos_of_lt (by decide) hq2) ((ZMod.natCast_eq_zero_iff 2 q).mp h)
  have hx0 : x ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by omega : 2 * k ≠ 0)] at hx
    exact h20 hx.symm
  have hpow : (2 : ZMod q) ^ p = 1 := by
    change x ^ (2 * k) = (2 : ZMod q) at hx
    rw [← hx, ← pow_mul, show 2 * k * p = q - 1 by rfl]
    exact ZMod.pow_card_sub_one_eq_one hx0
  have hd : q ∣ mersenne p := by
    rw [mersenne, ← ZMod.natCast_eq_zero_iff, Nat.cast_sub Nat.one_le_two_pow,
      Nat.cast_pow, Nat.cast_ofNat, hpow, Nat.cast_one, sub_self]
  have hlt : q < mersenne p := by
    have := bound p hp
    have := Nat.mul_le_mul_right p (Nat.mul_le_mul_left 2 hkp)
    unfold q mersenne
    omega
  exact Nat.not_prime_of_dvd_of_ne hd (by omega) hlt.ne hm

/-- The two roots of 2 in a Mersenne prime field, applied one step before
the zero residue of Lucas-Lehmer. Cf. OEIS A123271. -/
lemma penultimate (p : ℕ) (hp : 3 ≤ p) (ho : p % 2 = 1) (hm : (mersenne p).Prime) :
    LucasLehmer.sZMod p (p - 3) = 2 ^ ((p + 1) / 2) ∨
    LucasLehmer.sZMod p (p - 3) = -(2 ^ ((p + 1) / 2)) := by
  have : Fact (2 ^ p - 1).Prime := ⟨hm⟩
  have hl := lucas_lehmer_necessity p hp hm
  unfold LucasLehmerTest lucasLehmerResidue at hl
  rw [show p - 2 = p - 3 + 1 by omega, LucasLehmer.sZMod, sub_eq_zero] at hl
  have ht : (2 : ZMod (2 ^ p - 1)) ^ p = 1 := by
    have h := congrArg (Nat.cast : ℕ → ZMod (2 ^ p - 1)) (succ_mersenne p)
    unfold mersenne at h
    rw [Nat.cast_add, ZMod.natCast_self, Nat.cast_one, zero_add, Nat.cast_pow,
      Nat.cast_ofNat] at h
    exact h.symm
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [hl, ← pow_mul, show (p + 1) / 2 * 2 = p + 1 by omega, pow_succ, ht, one_mul]

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a217496.main := by
  intro h1 h2 n hp
  by_cases hn : n ≤ 300
  · exact initial n hn hp
  have hbig : 195023 < f n := by
    unfold f
    have := Nat.pow_le_pow_left (show 301 ≤ n by omega) 2
    omega
  have h12 := congruence n hp
  have hs : IsSquare (2 * f n + 579) := by
    rw [shape]
    exact ⟨_, pow_two _⟩
  generalize f n = p at hp hbig h12 hs ⊢
  intro hm
  have hscreen := screen p (by omega) hm
  rcases penultimate p (by omega) (by omega) hm with h | h
  · exact h1 p hbig hp h12 hs hscreen h
  · exact h2 p hbig hp h12 hs hscreen h

end OMA.R_oeis_a217496_R2
