import OMAReductions.R_arxiv_2511_19744_R3

-- Reduction arxiv-2511.19744.R3.H3.R1 of step arxiv-2511.19744.R3.H3
-- Credit: @dchaplinsky

namespace OMA.R_arxiv_2511_19744_R3_H3_R1

/-!
Toda primes on multiples of the product M seeded by 5.
The unconditional global conclusions are Toda.through and Toda.rare.
By also checking the seed-3 certificates, we obtain two Toda primes for
every positive m < 10^131056. At every X > 0 the proportion of exceptions
up to X is strictly below 2 / 10^131052. These bounds use neither of the
two remaining divisor problems nor the positive-density lemma.

The two arithmetic tasks below are restricted to large odd squarefree
quotients k coprime to M. Every prime factor r of k must satisfy r-1 ∣ 4*M*k.

Take the least k for which M*k has at most one Toda prime. The 5120
certified primes already force M*k ≥ 10^133094. In particular k > 1.
For every prime factor r of k, removing r gives at least two Toda primes,
one of which must be r. The survivor p is independent of r. Since p-1
divides 4*M*(k/r), while r is odd and does not divide M*(k/r), p-1
is coprime to k. Hence p-1 divides 4*M. This localizes p to a fixed
finite list even though the least k has no known upper bound.

The remaining divisor problems separate p = 3 from p > 3. In the latter
case the forbidden index t = (p-1)/2 is a divisor of 2*M. Finding another
prime 2*d+1 that does not divide M*k suffices. Conversely the two tasks
follow from the original density step and the proved positive-density lemma.

Credit to @perturbedmuffin for M and its factors. Source:
https://github.com/lefttosolve2/open-math-agents/blob/572f3c53d845d8106af2d435770e3f302b99a28f/reductions/arxiv-2511.19744.R3.lean#L63-L98
The finite-set estimates and certificate checker adapt the seed-3 proof.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/382246
-/

open Finset OMA.S_arxiv_2511_19744

/-- When 3 is absent, find a divisor other than 1. -/
def H1 : Prop :=
  let M : ℕ := 406243367493841979793895954534636025425559608633637293738832341731362624742298325872806776451902486663286021491825599539182945271492445886715200395343320588797926081396575791865631764567287135655578755165
  ∀ k : ℕ, Odd k → Squarefree k → Nat.Coprime k M →
    (∀ r : ℕ, r.Prime → r ∣ k → r-1 ∣ 4*(M*k)) →
    10^133094 ≤ M*k → ¬ 3 ∣ k →
    ∃ d : ℕ, d ∣ 2*(M*k) ∧ 1 < d ∧ (2*d+1).Prime ∧ ¬ (2*d+1) ∣ M*k

/-- When 3 is present, avoid one of the finitely many original indices. -/
def H2 : Prop :=
  let M : ℕ := 406243367493841979793895954534636025425559608633637293738832341731362624742298325872806776451902486663286021491825599539182945271492445886715200395343320588797926081396575791865631764567287135655578755165
  ∀ t : ℕ, t ∣ 2*M → 1 < t → (2*t+1).Prime →
  ∀ k : ℕ, Odd k → Squarefree k → Nat.Coprime k M →
    (∀ r : ℕ, r.Prime → r ∣ k → r-1 ∣ 4*(M*k)) →
    10^133094 ≤ M*k → 3 ∣ k → ¬ (2*t+1) ∣ M*k →
    ∃ d : ℕ, d ∣ 2*(M*k) ∧ d ≠ t ∧ (2*d+1).Prime ∧ ¬ (2*d+1) ∣ M*k

namespace Forced

theorem missing {M m : ℕ} (hm : 0 < m) (hd : M ∣ m) (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ Odd p ∧ p-1 ∣ 4*M) :
    P.filter (fun p => ¬ p ∣ m) ⊆ ((Finset.range (4*m+2)).filter
      (fun p => p.Prime ∧ Odd p ∧ p-1 ∣ 4*m ∧ Nat.Coprime p (4*m/(p-1)))) := by
  intro p h
  obtain ⟨hP,hn⟩ := mem_filter.mp h
  obtain ⟨prime,odd,div⟩ := hp p hP
  have dv : p-1 ∣ 4*m := div.trans (mul_dvd_mul_left 4 hd)
  have size := Nat.le_of_dvd (by omega : 0 < 4*m) dv
  have four : Nat.Coprime p 4 := odd.coprime_two_right.pow_right 2
  exact mem_filter.mpr ⟨mem_range.mpr (by omega), prime, odd, dv,
    (four.mul_right (prime.coprime_iff_not_dvd.mpr hn)).coprime_div_right dv⟩

theorem many {M m B : ℕ} (hm : 0 < m) (hd : M ∣ m) (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ Odd p ∧ p-1 ∣ 4*M) (hb : ∀ p ∈ P, B ≤ p) :
    B^(P.card - ((Finset.range (4*m+2)).filter
      (fun p => p.Prime ∧ Odd p ∧ p-1 ∣ 4*m ∧ Nat.Coprime p (4*m/(p-1)))).card) ≤ m := by
  let Q := P.filter (fun p => p ∣ m)
  have hdiv : (∏ p ∈ Q, p) ∣ m :=
    prod_primes_dvd m (fun p h => (hp p (mem_filter.mp h).1).1.prime)
      (fun p h => (mem_filter.mp h).2)
  have hbound : (max 1 B)^Q.card ≤ ∏ p ∈ Q, p := by
    apply Finset.pow_card_le_prod
    intro p h
    have mem := (mem_filter.mp h).1
    exact max_le (hp p mem).1.one_le (hb p mem)
  apply le_trans _ (hbound.trans (Nat.le_of_dvd hm hdiv))
  refine (Nat.pow_le_pow_left (le_max_right 1 B) _).trans
    (Nat.pow_le_pow_right (by omega) ?_)
  have cover := card_le_card (missing hm hd P hp)
  have total := card_filter_add_card_filter_not (s := P) (fun p => p ∣ m)
  dsimp only [Q]
  omega

end Forced

namespace Count
open Finset

/-- Each element belongs to a set of multiples indexed by the one prime
we may omit. If all primes divide it, we can omit any member of P. -/
theorem cover {B X : ℕ} (hB : 0 < B) (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ B ≤ p) (hP : P.Nonempty)
    (A : Finset ℕ) (sub : A ⊆ Icc 1 X)
    (h : ∀ m ∈ A, (P.filter (fun p => ¬ p ∣ m)).card ≤ 1) :
    B^(P.card-1) * A.card ≤ P.card * X := by
  let d (p : ℕ) := ∏ q ∈ P.erase p, q
  let M (p : ℕ) := (range X.succ).filter (fun m => m ≠ 0 ∧ d p ∣ m)
  have incl : A ⊆ P.biUnion M := by
    intro m hm
    obtain ⟨p,hpP,rest⟩ : ∃ p ∈ P, ∀ q ∈ P.erase p, q ∣ m := by
      by_cases bad : ∃ p ∈ P, ¬ p ∣ m
      · obtain ⟨p,hpP,miss⟩ := bad
        refine ⟨p,hpP,?_⟩
        intro q hq
        obtain ⟨ne,hqP⟩ := mem_erase.mp hq
        by_contra fail
        exact ne (card_le_one.mp (h m hm) q (mem_filter.mpr ⟨hqP,fail⟩)
          p (mem_filter.mpr ⟨hpP,miss⟩))
      · obtain ⟨p,hpP⟩ := hP
        exact ⟨p,hpP,fun q hq => Classical.byContradiction fun fail => bad ⟨q,(mem_erase.mp hq).2,fail⟩⟩
    obtain ⟨pos,le⟩ := mem_Icc.mp (sub hm)
    refine mem_biUnion.mpr ⟨p,hpP,mem_filter.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le le), by omega, ?_⟩⟩
    refine prod_dvd_of_isRelPrime (s := fun q : ℕ => q) ?_ rest
    intro a ha b hb ne
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes
      (hp a (mem_erase.mp ha).2).1 (hp b (mem_erase.mp hb).2).1).mpr ne)
  have bound : (P.biUnion M).card ≤ P.card * (X / B^(P.card-1)) := by
    apply card_biUnion_le_card_mul
    intro p hpP
    have low : B^(P.card-1) ≤ d p := by
      rw [← card_erase_of_mem hpP]
      exact pow_card_le_prod _ (fun q : ℕ => q) B (fun q hq => (hp q (mem_erase.mp hq).2).2)
    exact (Nat.card_multiples' X (d p)).le.trans (Nat.div_le_div_left low (pow_pos hB _))
  calc
    _ ≤ B^(P.card-1) * (P.card * (X / B^(P.card-1))) :=
      Nat.mul_le_mul_left _ ((card_le_card incl).trans bound)
    _ = P.card * (B^(P.card-1) * (X / B^(P.card-1))) := Nat.mul_left_comm _ _ _
    _ ≤ P.card * X := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)

end Count

namespace Rate
open Finset

/-- The product lower bound contributes 16·5119 decimal powers.
Four of them absorb the factor 5120 with strict slack. -/
theorem small {C X : ℕ} (hX : 0 < X) (hC : C ≤ 10^133090)
    (P : Finset ℕ) (pc : P.card = 5120)
    (hp : ∀ p ∈ P, p.Prime ∧ 100000000000000000000000000 ≤ p)
    (A : Finset ℕ) (sub : A ⊆ Icc 1 X)
    (h : ∀ m ∈ A, (P.filter (fun p => ¬ p ∣ m)).card ≤ 1) :
    C * A.card < X := by
  have nonempty : P.Nonempty := card_pos.mp (by rw [pc]; decide)
  have bound := Count.cover (by decide : 0 < 100000000000000000000000000) P hp nonempty A sub h
  rw [pc] at bound
  have gap : C*5120 < 100000000000000000000000000^(5120-1) := by
    calc
      _ ≤ 10^133090 * 5120 := Nat.mul_le_mul_right _ hC
      _ < 10^133090 * 10^4 := Nat.mul_lt_mul_of_pos_left
        (by decide : 5120 < 10^4) (pow_pos (by decide : 0 < (10 : ℕ)) _)
      _ = 100000000000000000000000000^(5120-1) := by
        rw [← pow_add, show (100000000000000000000000000 : ℕ) = 10^26 by decide, ← pow_mul,
          show (26 : ℕ)*(5120-1) = 133090+4 by decide]
  apply Nat.lt_of_mul_lt_mul_left (a := 100000000000000000000000000^(5120-1))
  calc
    _ = C * (100000000000000000000000000^(5120-1) * A.card) := Nat.mul_left_comm _ _ _
    _ ≤ C * (5120 * X) := Nat.mul_le_mul_left _ bound
    _ = C*5120 * X := (Nat.mul_assoc _ _ _).symm
    _ < 100000000000000000000000000^(5120-1) * X := Nat.mul_lt_mul_of_pos_right gap hX

end Rate

namespace Desc

-- Adapted from @SulkBash's nondivisibility and descent arguments.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/572f3c53d845d8106af2d435770e3f302b99a28f/reductions/arxiv-2511.19744.R2.lean
theorem not_dvd {m p : ℕ} (h : IsTodaPrime m p) : ¬ p ∣ m := by
  obtain ⟨hp, _, pred, cop⟩ := h
  intro dvd
  have prod : p ∣ (4*m/(p-1))*(p-1) := by
    rw [Nat.div_mul_cancel pred]
    exact dvd_mul_of_dvd_right dvd 4
  rcases hp.dvd_mul.mp prod with div | div
  · exact hp.coprime_iff_not_dvd.mp cop div
  · have := hp.two_le
    have := Nat.le_of_dvd (by omega : 0 < p-1) div
    omega

/-- Multiplication by a prime can only remove that prime from the Toda primes. -/
theorem lose {d r : ℕ} (_hd : 0 < d) (hr : r.Prime)
    (two : ∃ a b : ℕ, a ≠ b ∧ IsTodaPrime d a ∧ IsTodaPrime d b)
    (bad : ¬ ∃ a b : ℕ, a ≠ b ∧ IsTodaPrime (d*r) a ∧ IsTodaPrime (d*r) b) :
    IsTodaPrime d r ∧ ∃ q, IsTodaPrime (d*r) q ∧ IsTodaPrime d q := by
  have keep {p : ℕ} (hp : IsTodaPrime d p) (ne : p ≠ r) : IsTodaPrime (d*r) p := by
    obtain ⟨prime,odd,pred,cop⟩ := hp
    rw [IsTodaPrime, ← Nat.mul_assoc 4 d r, Nat.mul_comm (4*d) r]
    refine ⟨prime, odd, dvd_mul_of_dvd_right pred _, ?_⟩
    rw [Nat.mul_div_assoc _ pred]
    exact ((Nat.coprime_primes prime hr).mpr ne).mul_right cop
  obtain ⟨a,b,ab,ha,hb⟩ := two
  by_cases ar : a = r
  · subst a
    exact ⟨ha,b,keep hb ab.symm,hb⟩
  have br : b = r := by
    by_contra ne
    exact bad ⟨a,b,ab,keep ha ar,keep hb ne⟩
  subst b
  exact ⟨hb,a,keep ha ar,ha⟩

end Desc

namespace Smallest

variable
  (lose : ∀ {d r : ℕ}, 0 < d → r.Prime →
    (∃ a b : ℕ, a ≠ b ∧ IsTodaPrime d a ∧ IsTodaPrime d b) →
    (¬ ∃ a b : ℕ, a ≠ b ∧ IsTodaPrime (d*r) a ∧ IsTodaPrime (d*r) b) →
    IsTodaPrime d r ∧ ∃ q, IsTodaPrime (d*r) q ∧ IsTodaPrime d q)
  (not_dvd : ∀ {m p : ℕ}, IsTodaPrime m p → ¬ p ∣ m)

-- Inductive step adapted from @SulkBash.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/572f3c53d845d8106af2d435770e3f302b99a28f/reductions/arxiv-2511.19744.R2.lean
include lose not_dvd in
theorem seed {M k : ℕ} (hm : 0 < M) (hk : 1 < k)
    (prev : ∀ i : ℕ, 0 < i → i < k →
      ∃ a b : ℕ, a ≠ b ∧ IsTodaPrime (M*i) a ∧ IsTodaPrime (M*i) b)
    (bad : ¬ ∃ a b : ℕ, a ≠ b ∧ IsTodaPrime (M*k) a ∧ IsTodaPrime (M*k) b) :
    ∃ p, IsTodaPrime (M*k) p ∧ p-1 ∣ 4*M := by
  have pos : 0 < k := by omega
  have drop (r : ℕ) (hr : r.Prime) (hd : r ∣ k) :
      IsTodaPrime (M*(k/r)) r ∧ ∃ q, IsTodaPrime (M*k) q ∧ IsTodaPrime (M*(k/r)) q := by
    have hi := Nat.div_pos (Nat.le_of_dvd pos hd) hr.pos
    have eq : M*(k/r)*r = M*k := by rw [mul_assoc, Nat.div_mul_cancel hd]
    have step := lose (Nat.mul_pos hm hi) hr (prev _ hi (Nat.div_lt_self pos hr.one_lt))
    rw [eq] at step
    exact step bad
  obtain ⟨_, p, hp, _⟩ := drop k.minFac (Nat.minFac_prime hk.ne') (Nat.minFac_dvd k)
  refine ⟨p, hp, ?_⟩
  have cop : Nat.Coprime k (p-1) := by
    apply Nat.coprime_of_dvd
    intro r hr hd hdiv
    obtain ⟨old, q, hq, before⟩ := drop r hr hd
    have eq : p = q := Classical.byContradiction fun ne => bad ⟨p, q, ne, hp, hq⟩
    subst q
    rcases hr.dvd_mul.mp (hdiv.trans before.2.2.1) with four | div
    · have two : r ∣ 2 := (hr.dvd_mul.mp (show r ∣ 2*2 from four)).elim id id
      have := Nat.le_of_dvd (by decide : 0 < 2) two
      obtain ⟨j, hj⟩ := old.2.1
      have := hr.two_le
      omega
    · exact not_dvd old div
  exact cop.symm.dvd_of_dvd_mul_right (by rw [mul_assoc]; exact hp.2.2.1)

end Smallest

namespace Fresh

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/572f3c53d845d8106af2d435770e3f302b99a28f/reductions/arxiv-2511.19744.R2.lean
-- Credit: @SulkBash for the induction by removal of prime factors.
/-- A prime removed from k must be absent from both M and the quotient. -/
theorem restrict {M k : ℕ} (hm : 0 < M) (hk : 0 < k)
    (drop : ∀ r : ℕ, r.Prime → r ∣ k → IsTodaPrime (M*(k/r)) r)
    (nd : ∀ {m p : ℕ}, IsTodaPrime m p → ¬ p ∣ m) :
    Odd k ∧ Squarefree k ∧ Nat.Coprime k M ∧ ∀ r : ℕ, r.Prime → r ∣ k → r-1 ∣ 4*(M*k) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    intro h
    exact (drop 2 Nat.prime_two h).2.1.not_two_dvd_nat (dvd_refl _)
  · apply Nat.squarefree_iff_prime_squarefree.mpr
    intro r hr sq
    have d : r ∣ k := (dvd_mul_right r r).trans sq
    exact nd (drop r hr d) (dvd_mul_of_dvd_right ((Nat.dvd_div_iff_mul_dvd d).mpr sq) M)
  · apply (Nat.disjoint_primeFactors hk.ne' hm.ne').mp
    apply Finset.disjoint_left.mpr
    intro r hrk hrm
    obtain ⟨hr,dk,_⟩ := Nat.mem_primeFactors.mp hrk
    have dm := (Nat.mem_primeFactors.mp hrm).2.1
    exact nd (drop r hr dk) (dvd_mul_of_dvd_left dm _)
  · intro r hr dk
    exact (drop r hr dk).2.2.1.trans
      (Nat.mul_dvd_mul_left 4 (Nat.mul_dvd_mul_left M (Nat.div_dvd_of_dvd dk)))

end Fresh

namespace Divisors

theorem candidate {m d : ℕ} (_hm : 0 < m) (hd : d ∣ 2*m)
    (hp : (2*d+1).Prime) (hn : ¬ (2*d+1) ∣ m) : IsTodaPrime m (2*d+1) := by
  have odd : Odd (2*d+1) := ⟨d,rfl⟩
  have four : Nat.Coprime (2*d+1) 4 := odd.coprime_two_right.pow_right 2
  have pred : 2*d+1-1 ∣ 4*m := by
    rw [Nat.add_sub_cancel, show 4*m = 2*(2*m) by ring]
    exact Nat.mul_dvd_mul_left 2 hd
  exact ⟨hp,odd,pred,(four.mul_right (hp.coprime_iff_not_dvd.mpr hn)).coprime_div_right pred⟩

theorem index {m p : ℕ} (_hp : p.Prime) (ho : Odd p) (dv : p-1 ∣ 4*m) :
    ∃ t : ℕ, t ∣ 2*m ∧ p = 2*t+1 := by
  obtain ⟨t,ht⟩ := ho
  rw [ht, Nat.add_sub_cancel, show 4*m = 2*(2*m) by ring] at dv
  exact ⟨t, Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) dv, ht⟩

end Divisors

namespace Point
open Finset

-- Adapted from @perturbedmuffin's density contradiction and descent of Toda primes.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/572f3c53d845d8106af2d435770e3f302b99a28f/reductions/arxiv-2511.19744.R3.lean
theorem no_bad {M : ℕ}
    (pos : ∀ n : ℕ, 0 < n → ∃ C X₀ : ℕ, ∀ X ≥ X₀,
      X ≤ C * ((Finset.Icc 1 X).filter fun m => 0 < m ∧ n ∣ m ∧ ∀ q ∈ Finset.range (4*m+2),
        q.Prime → q-1 ∣ 4*m → q-1 ∣ 4*n).card)
    (density : ∀ C X₀ : ℕ, 300 < C → ∃ X ≥ X₀, C * ((Finset.Icc 1 X).filter fun m =>
      M ∣ m ∧ ((Finset.range (4 * m + 2)).filter fun p : ℕ =>
        p.Prime ∧ Odd p ∧ p - 1 ∣ 4 * m ∧ Nat.Coprime p (4 * m / (p - 1))).card ≤ 1).card < X)
    (m : ℕ) (hm : 0 < m) (hd : M ∣ m) :
    ¬ ((range (4*m+2)).filter fun p : ℕ =>
      p.Prime ∧ Odd p ∧ p-1 ∣ 4*m ∧ Nat.Coprime p (4*m/(p-1))).card ≤ 1 := by
  intro few
  obtain ⟨C,X₀,lower⟩ := pos m hm
  obtain ⟨X,hX,upper⟩ := density (max C 301) X₀ (by omega)
  apply upper.not_ge
  refine (lower X hX).trans (Nat.mul_le_mul (le_max_left _ _) (card_le_card ?_))
  intro n hn
  obtain ⟨interval,_,mn,shift⟩ := mem_filter.mp hn
  refine mem_filter.mpr ⟨interval, hd.trans mn, (card_le_card ?_).trans few⟩
  intro p hp
  obtain ⟨inside,prime,odd,dvd,cop⟩ := mem_filter.mp hp
  have pred := shift p inside prime dvd
  have le := Nat.le_of_dvd (by omega : 0 < 4*m) pred
  refine mem_filter.mpr ⟨mem_range.mpr (by omega),prime,odd,pred,?_⟩
  apply Nat.Coprime.of_dvd_right _ cop
  obtain ⟨k,rfl⟩ := mn
  refine ⟨k, ?_⟩
  rw [← Nat.mul_assoc, Nat.mul_comm (4*m) k, Nat.mul_div_assoc k pred, Nat.mul_comm]

end Point

/-- For the reverse direction we use the positive-density lemma proved by @longvvy.
Source: https://github.com/lefttosolve2/open-math-agents/blob/572f3c53d845d8106af2d435770e3f302b99a28f/proofs/arxiv-2511.19744.R3.H1.lean -/
theorem necessary
    (positive : ∀ n : ℕ, 0 < n → ∃ C X₀ : ℕ, ∀ X ≥ X₀,
    X ≤ C * ((Finset.Icc 1 X).filter fun m => 0 < m ∧ n ∣ m ∧ ∀ q ∈ Finset.range (4*m+2),
        q.Prime → q-1 ∣ 4*m → q-1 ∣ 4*n).card)
    (density : OMA.R_arxiv_2511_19744_R3.H3) : H1 ∧ H2 := by
  let M : ℕ := 406243367493841979793895954534636025425559608633637293738832341731362624742298325872806776451902486663286021491825599539182945271492445886715200395343320588797926081396575791865631764567287135655578755165
  have point := Point.no_bad (M := M) positive (fun c x _ => density c x)
  have get (t k : ℕ) (big : 10^133094 ≤ M*k) :
      ∃ d : ℕ, d ∣ 2*(M*k) ∧ d ≠ t ∧ (2*d+1).Prime ∧ ¬ (2*d+1) ∣ M*k := by
    have pos := lt_of_lt_of_le (pow_pos (by decide : 0 < (10 : ℕ)) _) big
    have two : ∃ a b : ℕ, a ≠ b ∧ IsTodaPrime (M*k) a ∧ IsTodaPrime (M*k) b :=
      Classical.byContradiction fun h => point _ pos (dvd_mul_right _ _)
        ((OMA.R_arxiv_2511_19744_R3.card_le_one_iff_no_pair pos).mpr h)
    obtain ⟨p,hp,ne⟩ : ∃ p, IsTodaPrime (M*k) p ∧ p ≠ 2*t+1 := by
      obtain ⟨a,b,ab,ha,hb⟩ := two
      by_cases h : a = 2*t+1
      · exact ⟨b,hb,h ▸ ab.symm⟩
      · exact ⟨a,ha,h⟩
    obtain ⟨d,dvd,rfl⟩ := Divisors.index hp.1 hp.2.1 hp.2.2.1
    exact ⟨d,dvd,by omega,hp.1,Desc.not_dvd hp⟩
  constructor
  · intro k _ _ _ _ big _
    obtain ⟨d,dvd,ne,pr,no⟩ := get 1 k big
    have := pr.two_le
    exact ⟨d,dvd,by omega,pr,no⟩
  · intro t _ _ _ k _ _ _ _ big _ _
    exact get t k big

namespace Assemble

open Finset

theorem join {M l b u h k : ℕ} (h1 : l ≤ b) (h2 : b ≤ u)
    (a : ∃ P : Finset ℕ, P.card = h ∧
      ∀ p ∈ P, l ≤ p ∧ p < b ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M)
    (c : ∃ P : Finset ℕ, P.card = k ∧
      ∀ p ∈ P, b ≤ p ∧ p < u ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M) :
    ∃ P : Finset ℕ, P.card = h+k ∧
      ∀ p ∈ P, l ≤ p ∧ p < u ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := by
  obtain ⟨P, hp, left⟩ := a
  obtain ⟨Q, hq, right⟩ := c
  have disj : Disjoint P Q := disjoint_left.mpr fun p hpq hqp =>
    (not_lt_of_ge (right p hqp).1) (left p hpq).2.1
  refine ⟨P ∪ Q, by rw [card_union_of_disjoint disj, hp, hq], ?_⟩
  intro p hmem
  rcases mem_union.mp hmem with hmem | hmem
  · obtain ⟨lo, hi, rest⟩ := left p hmem
    exact ⟨lo, hi.trans_le h2, rest⟩
  · obtain ⟨lo, hi, rest⟩ := right p hmem
    exact ⟨h1.trans lo, hi, rest⟩

theorem of_list {M l u : ℕ} (L : List ℕ)
    (ok : ∀ p ∈ L, p.Prime ∧ Odd p ∧ p-1 ∣ 4*M)
    (h : L.IsChain (· < ·) ∧ ∀ p ∈ L, l ≤ p ∧ p < u) :
    ∃ P : Finset ℕ, P.card = L.length ∧
      ∀ p ∈ P, l ≤ p ∧ p < u ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := by
  refine ⟨L.toFinset, List.toFinset_card_of_nodup h.1.sortedLT.nodup, ?_⟩
  intro p hp
  have hl := List.mem_toFinset.mp hp
  exact ⟨(h.2 p hl).1, (h.2 p hl).2, ok p hl⟩

end Assemble

namespace Supply

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/379493
/- Lucas certificates use Mathlib.NumberTheory.LucasPrimality (Bolton Bailey).
The modular lifting technique also occurs in the OMA proof of oeis-a187553.R1.H1. -/

theorem lower_power (p a e t : ℕ) (h : e < 2^t) :
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1%p)
      (fun _ g i => let x := g (i/2); x*x*a^(i%2)%p) t e = a^e % p := by
  induction t generalizing e with
  | zero =>
    have : e = 0 := by simpa using h
    subst e
    simp
  | succ t ih =>
    rw [pow_succ] at h
    have hr := ih (e/2) (by omega)
    dsimp only
    rw [hr]
    have hmod := Nat.mod_modEq (a^(e/2)) p
    have eq := (hmod.mul hmod).mul_right (a^(e%2))
    rw [← pow_add, ← pow_add, show e/2+e/2+e%2 = e by omega] at eq
    exact eq

theorem lower_lucas (p t a : ℕ) (f : List ℕ)
    (hf : ∀ q ∈ f, Nat.Prime q)
    (hc : let r := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1%p)
            (fun _ g i => let x := g (i/2); x*x*a^(i%2)%p) t
          1 < p ∧ p < 2^t ∧ p-1 ∣ f.prod^2 ∧ r (p-1) = 1 ∧
          f.all (fun q => r ((p-1)/q) != 1) = true) :
    p.Prime := by
  obtain ⟨hp,hu,hd,hpow,hall⟩ := hc
  have hcast (e : ℕ) : (a : ZMod p)^e = 1 ↔ a^e % p = 1 := by
    rw [← Nat.cast_pow, ← (Nat.cast_one : ((1 : ℕ) : ZMod p) = 1),
      ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hp]
  apply lucas_primality p (a : ZMod p)
  · rw [hcast, ← lower_power p a _ t (by omega)]
    exact hpow
  · intro q hq hdiv
    have hmem : q ∈ f := mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hq)
      (fun v hv => Nat.prime_iff.mp (hf v hv)) (hq.dvd_of_dvd_pow (hdiv.trans hd))
    have hle := Nat.div_le_self (p-1) q
    rw [Ne, hcast, ← lower_power p a _ t (by omega)]
    exact bne_iff_ne.mp (List.all_eq_true.mp hall q hmem)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem from_rows (M : ℕ) (Q : List ℕ) (hq : ∀ q ∈ Q, Nat.Prime q)
    (l u n : ℕ) (R : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ))
    (ok :
      let v := fun r : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
        2 * r.2.1 * r.2.2.1 * r.2.2.2.1 * r.2.2.2.2.1 * r.2.2.2.2.2 + 1
      R.length = n ∧ (R.map v).IsChain (· < ·) ∧
      (R.map v).all (fun p => decide (l ≤ p ∧ p < u)) = true ∧
      R.all (fun r =>
        let p := v r
        let a := r.1
        let f := [2,r.2.1,r.2.2.1,r.2.2.2.1,r.2.2.2.2.1,r.2.2.2.2.2]
        let z := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1%p)
          (fun _ g i => let x := g (i/2); x*x*a^(i%2)%p) 100
        decide (1 < p ∧ p < 2^100 ∧ p%2 = 1 ∧ p-1 ∣ 4*M ∧ p-1 ∣ f.prod^2) &&
          f.all (fun q => Q.contains q) && z (p-1) == 1 &&
          f.all (fun q => z ((p-1)/q) != 1)) = true) :
    ∃ P : Finset ℕ, P.card = n ∧ ∀ p ∈ P, l ≤ p ∧ p < u ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := by
  let v := fun r : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
    2 * r.2.1 * r.2.2.1 * r.2.2.2.1 * r.2.2.2.2.1 * r.2.2.2.2.2 + 1
  obtain ⟨len,chain,bnd,all⟩ := ok
  have eq : n = (R.map v).length := by rw [List.length_map,len]
  rw [eq]
  apply Assemble.of_list (R.map v)
  · intro p hp
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
    have chk := List.all_eq_true.mp all r hr
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at chk
    obtain ⟨⟨⟨⟨hlt,hub,odd,dvd,fact⟩,qs⟩,prime⟩,proper⟩ := chk
    refine ⟨?_,Nat.odd_iff.mpr odd,dvd⟩
    apply lower_lucas (v r) 100 r.1 [2,r.2.1,r.2.2.1,r.2.2.2.1,r.2.2.2.2.1,r.2.2.2.2.2]
    · intro q h
      exact hq _ (List.contains_iff_mem.mp (List.all_eq_true.mp qs _ h))
    · exact ⟨hlt,hub,fact,prime,proper⟩
  · refine ⟨chain, fun p hp => ?_⟩
    exact of_decide_eq_true (List.all_eq_true.mp bnd p hp)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem pool :
    ∃ P : Finset ℕ, P.card = 5120 ∧ ∀ p ∈ P, 100000000000000000000000000 ≤ p ∧ p < 1267650600228229401496703205376 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*406243367493841979793895954534636025425559608633637293738832341731362624742298325872806776451902486663286021491825599539182945271492445886715200395343320588797926081396575791865631764567287135655578755165 := by
  let M : ℕ := 406243367493841979793895954534636025425559608633637293738832341731362624742298325872806776451902486663286021491825599539182945271492445886715200395343320588797926081396575791865631764567287135655578755165
  let Q : List ℕ := [2,5,11,23,47,461,941,1013,2027,2069,2531,4139,5171,9221,10343,18443,20261,36887,41381,82763,82781,86573,89189,103421,103511,106031,111431,165527,216431,222863,232853,233267,237821,381077,405221,442271,455093,455291,476111,512579,810443,811493,910583,951557,952691,972431]
  have hq : ∀ q ∈ Q, Nat.Prime q := by
    intro q hq
    simp only [Q,List.mem_cons,List.not_mem_nil,or_false] at hq
    repeat' first | subst q | rcases hq with rfl | hq
    all_goals norm_num
  have b0 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 100000000000000000000000000 ≤ p ∧ p < 110793793254823952472465947 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _
      [(2,951557,512579,222863,111431,4139),(2,972431,455291,106031,103421,10343),(2,910583,405221,89189,41381,36887),(2,972431,455093,106031,103511,10343),
       (5,972431,811493,237821,106031,2531),(2,952691,405221,381077,165527,2069),(5,910583,381077,86573,82781,20261),(5,952691,233267,232853,106031,9221),
       (5,972431,512579,476111,103421,2069),(2,972431,476111,237821,111431,4139),(7,910583,810443,381077,89189,2027),(13,972431,951557,512579,106031,1013),
       (2,952691,810443,86573,82781,9221),(5,910583,512579,237821,89189,5171),(2,972431,455291,216431,103421,5171),(2,910583,237821,216431,106031,10343),
       (2,952691,232853,216431,103511,10343),(2,910583,381077,216431,165527,4139),(5,910583,476111,442271,106031,2531),(5,952691,455291,216431,106031,5171),
       (2,910583,455291,232853,103511,5171),(7,951557,233267,111431,103511,20261),(19,910583,233267,222863,106031,10343),(13,952691,512579,476111,237821,941),
       (2,972431,910583,86573,36887,18443),(5,972431,512579,455093,111431,2069),(5,951557,512579,232853,111431,4139),(2,952691,512579,381077,111431,2531),
       (13,811493,810443,476111,165527,1013),(5,952691,811493,810443,82763,1013),(2,811493,810443,476111,82763,2027),(2,952691,811493,405221,165527,1013),
       (5,972431,442271,222863,106031,5171),(2,952691,811493,405221,82781,2027),(19,951557,910583,89189,36887,18443),(5,910583,811493,405221,381077,461),
       (2,951557,455291,222863,216431,2531),(2,910583,455291,232853,106031,5171),(5,910583,455291,233267,216431,2531),(5,952691,233267,232853,111431,9221),
       (2,972431,512579,232853,111431,4139),(5,951557,165527,111431,82781,36887),(5,951557,910583,82763,36887,20261),(2,952691,811493,405221,82763,2069),
       (2,952691,165527,103511,89189,36887),(2,952691,951557,381077,165527,941),(5,952691,476111,455093,103421,2531),(2,910583,476111,232853,103511,5171),
       (5,952691,442271,222863,111431,5171),(2,952691,811493,103511,36887,18443),(2,951557,455093,165527,82763,9221),(2,952691,810443,165527,82781,5171),
       (5,910583,810443,216431,82763,4139),(2,910583,810443,476111,165527,941),(2,951557,455291,82781,41381,36887),(11,910583,811493,165527,86573,5171),
       (5,952691,910583,165527,36887,10343),(2,972431,165527,103511,89189,36887),(2,951557,810443,405221,86573,2027),(5,952691,512579,233267,232853,2069),
       (5,952691,442271,381077,165527,2069),(2,972431,455093,216431,111431,5171),(5,951557,910583,237821,106031,2531),(2,952691,232853,216431,111431,10343)]
      (by decide +kernel)
  have b1 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 110793793254823952472465947 ≤ p ∧ p < 117871285744622832584296643 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _
      [(2,952691,476111,455093,106031,2531),(5,952691,381077,165527,89189,10343),(5,972431,233267,222863,106031,10343),(2,910583,512579,455093,103511,2531),
       (5,952691,455291,222863,111431,5171),(2,910583,442271,405221,82763,4139),(11,910583,442271,82781,82763,20261),(5,951557,810443,86573,41381,20261),
       (5,972431,810443,405221,86573,2027),(2,952691,810443,86573,41381,20261),(5,952691,951557,810443,36887,2069),(2,952691,476111,165527,36887,20261),
       (5,972431,951557,89189,36887,18443),(2,951557,910583,381077,18443,9221),(2,910583,811493,455291,82763,2027),(5,951557,237821,222863,216431,5171),
       (5,972431,951557,232853,103511,2531),(5,910583,811493,455291,82781,2027),(5,972431,952691,216431,111431,2531),(2,951557,442271,233267,111431,5171),
       (2,910583,455093,381077,86573,4139),(2,972431,455291,455093,111431,2531),(5,952691,811493,216431,36887,9221),(2,952691,455291,232853,222863,2531),
       (5,972431,165527,103421,82763,41381),(2,910583,810443,405221,36887,5171),(5,910583,810443,103421,36887,20261),(5,910583,811493,405221,18443,10343),
       (5,951557,455093,165527,86573,9221),(2,951557,811493,216431,165527,2069),(2,952691,442271,405221,165527,2027),(5,972431,233267,165527,82763,18443),
       (5,910583,381077,216431,82763,9221),(2,952691,910583,86573,82781,9221),(11,910583,455291,405221,165527,2069),(5,972431,455093,237821,216431,2531),
       (7,972431,237821,232853,103511,10343),(2,951557,405221,89189,82781,20261),(2,972431,237821,216431,111431,10343),(5,952691,476111,237821,103421,5171),
       (5,910583,405221,89189,86573,20261),(2,951557,222863,89189,82781,36887),(2,811493,810443,476111,89189,2069),(5,910583,381077,222863,36887,20261),
       (2,952691,811493,222863,165527,2027),(2,951557,381077,232853,165527,4139),(2,952691,442271,233267,232853,2531),(2,972431,405221,216431,36887,18443),
       (2,910583,237821,233267,111431,10343),(5,951557,810443,405221,20261,9221),(5,972431,405221,165527,86573,10343),(7,910583,810443,232853,36887,9221),
       (2,952691,810443,405221,20261,9221),(2,951557,810443,111431,36887,18443),(2,972431,952691,810443,82763,941),(2,972431,951557,811493,82763,941),
       (5,972431,952691,810443,82781,941),(2,972431,476111,165527,41381,18443),(2,972431,381077,103421,82781,18443),(2,952691,233267,86573,82763,36887),
       (2,952691,381077,106031,82763,18443),(2,951557,405221,165527,89189,10343),(2,951557,810443,455093,82781,2027),(5,910583,810443,381077,82781,2531)]
      (by decide +kernel)
  have b2 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 117871285744622832584296643 ≤ p ∧ p < 125776123175191313898170543 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _
      [(2,972431,442271,237821,111431,5171),(5,952691,810443,222863,82763,4139),(5,952691,222863,165527,82781,20261),(5,951557,455093,89189,41381,36887),
       (2,952691,455291,405221,165527,2027),(13,951557,910583,89189,82781,9221),(7,972431,237821,232853,106031,10343),(2,972431,476111,232853,106031,5171),
       (5,811493,810443,512579,86573,2027),(2,910583,476111,233267,232853,2531),(2,952691,455291,233267,232853,2531),(7,972431,103511,86573,82781,82763),
       (2,811493,810443,476111,36887,5171),(7,972431,910583,442271,36887,4139),(2,951557,381077,103511,86573,18443),(19,972431,216431,89189,86573,36887),
       (17,910583,405221,237821,165527,4139),(2,951557,222863,82781,82763,41381),(2,910583,103421,89189,86573,82763),(5,910583,103511,89189,86573,82763),
       (2,972431,811493,222863,82763,4139),(5,972431,910583,811493,20261,4139),(2,972431,811493,455093,82781,2027),(2,972431,951557,381077,41381,4139),
       (5,952691,811493,232853,165527,2027),(2,951557,237821,232853,111431,10343),(5,972431,951557,232853,111431,2531),(2,951557,512579,442271,111431,2531),
       (5,951557,216431,86573,82781,41381),(5,972431,216431,165527,86573,20261),(7,952691,442271,86573,82763,20261),(2,952691,810443,106031,36887,20261),
       (5,910583,811493,810443,222863,461),(5,910583,811493,222863,20261,18443),(2,951557,405221,381077,165527,2531),(5,952691,232853,165527,82763,20261),
       (2,951557,810443,381077,20261,10343),(2,951557,216431,165527,89189,20261),(2,910583,810443,381077,232853,941),(13,910583,810443,381077,86573,2531),
       (5,972431,811493,232853,165527,2027),(2,910583,811493,232853,86573,4139),(5,951557,455093,89189,86573,18443),(2,952691,951557,89189,41381,18443),
       (5,952691,811493,476111,165527,1013),(5,910583,810443,381077,233267,941),(2,952691,455093,89189,86573,18443),(13,952691,381077,165527,111431,9221),
       (5,952691,810443,455291,381077,461),(2,952691,381077,222863,82781,9221),(5,952691,811493,216431,89189,4139),(2,972431,455093,237821,232853,2531),
       (2,972431,476111,232853,111431,5171),(2,972431,810443,103511,41381,18443),(7,972431,811493,810443,103511,941),(5,952691,405221,106031,82781,18443),
       (2,952691,811493,237821,36887,9221),(11,910583,810443,405221,82781,2531),(2,910583,811493,405221,82781,2531),(2,910583,811493,810443,103421,1013),
       (5,972431,910583,455093,165527,941),(2,910583,810443,103421,89189,9221),(7,910583,455291,405221,20261,18443),(2,910583,455093,442271,82763,4139)]
      (by decide +kernel)
  have b3 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 125776123175191313898170543 ≤ p ∧ p < 133145612874225525110967383 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _
      [(5,952691,237821,165527,82763,20261),(7,972431,951557,810443,20261,4139),(2,952691,810443,237821,82763,4139),(2,972431,810443,233267,165527,2069),
       (5,952691,810443,455291,86573,2069),(13,951557,910583,381077,36887,5171),(2,910583,442271,405221,381077,1013),(2,972431,910583,811493,86573,1013),
       (2,972431,455093,89189,86573,18443),(2,972431,381077,103421,89189,18443),(5,952691,455093,381077,41381,9221),(2,972431,910583,89189,86573,9221),
       (2,951557,222863,165527,89189,20261),(2,972431,165527,103511,103421,36887),(5,972431,442271,216431,165527,4139),(7,952691,810443,103511,86573,9221),
       (13,972431,811493,106031,41381,18443),(7,972431,512579,455291,111431,2531),(2,910583,811493,405221,41381,5171),(2,910583,811493,405221,103511,2069),
       (5,910583,811493,455093,18443,10343),(5,951557,237821,82781,82763,41381),(17,951557,381077,165527,103511,10343),(2,972431,810443,381077,103421,2069),
       (5,972431,952691,82763,41381,20261),(2,910583,381077,216431,82763,10343),(7,972431,951557,811493,41381,2069),(2,952691,910583,476111,165527,941),
       (5,972431,811493,476111,82763,2069),(2,952691,232853,165527,86573,20261),(5,951557,811493,232853,86573,4139),(5,951557,381077,232853,82763,9221),
       (2,951557,381077,111431,86573,18443),(5,951557,381077,216431,89189,9221),(2,951557,381077,233267,41381,18443),(7,951557,811493,381077,233267,941),
       (2,952691,381077,233267,82781,9221),(2,910583,232853,89189,82763,41381),(5,972431,910583,810443,89189,1013),(5,972431,442271,222863,36887,18443),
       (2,972431,811493,103511,86573,9221),(13,951557,512579,232853,111431,5171),(2,951557,455093,442271,165527,2069),(2,951557,405221,111431,82781,18443),
       (5,972431,951557,910583,82763,941),(5,910583,810443,405221,233267,941),(5,972431,910583,216431,82763,4139),(2,952691,455093,405221,20261,18443),
       (2,910583,811493,405221,106031,2069),(2,972431,910583,442271,82781,2027),(2,972431,951557,810443,86573,1013),(5,952691,951557,381077,18443,10343),
       (2,951557,910583,455093,82781,2027),(2,972431,455093,405221,89189,4139),(5,972431,455291,405221,89189,4139),(5,952691,910583,455093,82781,2027),
       (5,910583,455291,233267,165527,4139),(5,951557,232853,165527,89189,20261),(5,951557,811493,232853,89189,4139),(2,952691,512579,405221,165527,2027),
       (5,951557,512579,89189,82763,18443),(2,951557,811493,476111,89189,2027),(2,972431,442271,405221,41381,9221),(11,952691,811493,476111,89189,2027)]
      (by decide +kernel)
  have b4 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 133145612874225525110967383 ≤ p ∧ p < 140281614071294090436150443 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _
      [(5,952691,811493,233267,89189,4139),(5,952691,476111,216431,36887,18443),(2,951557,455093,405221,36887,10343),(5,951557,165527,111431,103421,36887),
       (2,951557,222863,165527,103511,18443),(2,952691,810443,455093,36887,5171),(2,952691,222863,165527,103421,18443),(2,952691,910583,103511,36887,20261),
       (2,951557,512579,405221,36887,9221),(5,972431,951557,381077,36887,5171),(19,910583,455093,381077,82763,5171),(2,910583,476111,455093,82763,4139),
       (5,910583,476111,455093,82781,4139),(2,972431,910583,455093,82763,2027),(5,910583,810443,111431,89189,9221),(2,910583,455291,442271,89189,4139),
       (13,972431,810443,232853,89189,4139),(2,951557,405221,381077,111431,4139),(5,952691,455093,89189,86573,20261),(5,972431,476111,216431,36887,18443),
       (7,951557,810443,103421,82763,10343),(2,910583,405221,216431,165527,5171),(2,951557,811493,103421,82763,10343),(5,951557,455093,103421,82781,18443),
       (2,972431,405221,103511,82781,20261),(2,972431,810443,455093,18443,10343),(2,910583,106031,103511,82781,82763),(5,972431,222863,103511,82763,36887),
       (2,910583,476111,103511,82781,18443),(2,951557,810443,106031,41381,20261),(2,951557,405221,106031,82763,20261),(2,972431,952691,216431,82781,4139),
       (13,972431,476111,442271,165527,2027),(2,952691,811493,237821,20261,18443),(2,910583,405221,233267,86573,9221),(2,952691,222863,106031,82781,36887),
       (5,910583,810443,405221,111431,2069),(5,811493,810443,455291,111431,2069),(2,972431,910583,455291,82763,2069),(5,951557,455291,381077,165527,2531),
       (2,951557,910583,455093,86573,2027),(2,952691,951557,165527,111431,4139),(5,972431,455093,405221,381077,1013),(2,952691,910583,476111,165527,1013),
       (2,972431,455291,405221,381077,1013),(5,952691,910583,381077,20261,10343),(2,952691,910583,455093,381077,461),(5,951557,381077,106031,89189,20261),
       (11,952691,810443,512579,381077,461),(2,910583,216431,103421,82781,41381),(7,910583,442271,103421,82763,20261),(2,972431,811493,103421,82781,10343),
       (2,910583,455093,442271,405221,941),(2,910583,810443,442271,103511,2069),(2,951557,405221,103421,86573,20261),(5,951557,810443,237821,41381,9221),
       (2,972431,512579,237821,233267,2531),(13,972431,910583,811493,103511,941),(5,952691,810443,216431,165527,2531),(5,951557,910583,810443,106031,941),
       (2,972431,811493,405221,86573,2531),(2,952691,405221,165527,106031,10343),(2,952691,232853,103511,82763,36887),(2,972431,811493,237821,20261,18443)]
      (by decide +kernel)
  have b5 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 140281614071294090436150443 ≤ p ∧ p < 144585069994138942685365319 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _
      [(2,972431,442271,381077,82763,5171),(2,910583,476111,237821,36887,18443),(5,910583,810443,442271,106031,2027),(5,952691,811493,237821,41381,9221),
       (5,952691,910583,237821,36887,9221),(11,972431,952691,442271,82781,2069),(5,910583,381077,106031,103421,18443),(2,972431,811493,405221,233267,941),
       (2,910583,512579,442271,36887,9221),(2,910583,381077,106031,103511,18443),(2,910583,405221,222863,165527,5171),(2,910583,810443,455291,103421,2027),
       (7,910583,811493,455291,82781,2531),(2,811493,810443,512579,82763,2531),(2,972431,910583,232853,82763,4139),(17,951557,811493,405221,89189,2531),
       (2,952691,951557,455093,41381,4139),(5,972431,381077,222863,82781,10343),(5,972431,910583,381077,20261,10343),(17,910583,476111,381077,103421,4139),
       (2,972431,952691,455291,165527,1013),(2,910583,512579,442271,82781,4139),(2,972431,952691,89189,82763,10343),(5,952691,455291,381077,41381,10343),
       (13,951557,811493,111431,89189,9221),(5,910583,476111,455291,381077,941),(2,952691,455291,455093,381077,941),(7,952691,910583,381077,103511,2069),
       (2,951557,810443,512579,86573,2069),(2,952691,455291,442271,89189,4139),(2,952691,951557,233267,165527,2027),(11,972431,381077,232853,89189,9221),
       (5,952691,381077,237821,89189,9221),(5,910583,512579,222863,165527,4139),(2,951557,810443,216431,82763,5171),(5,972431,232853,165527,103421,18443),
       (2,972431,405221,216431,41381,20261),(5,951557,106031,103511,82781,82763),(2,972431,232853,165527,103511,18443),(7,910583,237821,216431,82781,18443),
       (2,951557,455093,442271,20261,18443),(5,910583,216431,106031,82781,41381),(5,951557,442271,111431,82781,18443),(2,910583,442271,106031,82763,20261),
       (2,972431,952691,810443,10343,9221),(7,910583,455291,216431,86573,9221),(2,952691,442271,222863,41381,18443),(5,972431,910583,106031,82781,9221),
       (2,972431,216431,103511,89189,36887),(5,910583,811493,442271,106031,2069),(2,972431,910583,476111,18443,9221),(5,910583,811493,442271,233267,941),
       (2,952691,951557,442271,86573,2069),(11,910583,455093,103421,82781,20261),(5,910583,810443,455291,103421,2069),(2,910583,111431,103511,82781,82763),
       (2,910583,405221,111431,86573,20261),(7,951557,811493,405221,111431,2069),(11,972431,951557,455291,82763,2069),(5,811493,810443,476111,111431,2069),
       (5,972431,455291,455093,86573,4139),(2,910583,476111,222863,36887,20261),(2,972431,476111,455291,82781,4139),(5,910583,233267,165527,111431,18443)]
      (by decide +kernel)
  have b6 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 144585069994138942685365319 ≤ p ∧ p < 150403529143317725734142987 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _
      [(7,951557,512579,165527,86573,10343),(7,972431,405221,381077,232853,2069),(2,952691,476111,232853,165527,4139),(5,972431,512579,405221,86573,4139),
       (2,951557,910583,381077,216431,1013),(11,952691,951557,476111,82781,2027),(2,972431,405221,381077,233267,2069),(2,952691,381077,233267,82763,10343),
       (5,952691,442271,216431,86573,9221),(2,910583,811493,103511,103421,9221),(2,951557,512579,89189,82763,20261),(5,951557,103511,103421,86573,82781),
       (2,972431,405221,216431,82763,10343),(2,972431,810443,442271,20261,10343),(2,952691,512579,89189,82781,20261),(2,952691,442271,405221,82763,5171),
       (11,951557,811493,442271,103421,2069),(2,952691,442271,103511,82763,20261),(5,972431,381077,103511,103421,18443),(2,972431,442271,111431,82781,18443),
       (7,951557,222863,216431,86573,18443),(5,952691,951557,476111,18443,9221),(5,951557,810443,455291,82781,2531),(5,910583,232853,165527,103511,20261),
       (2,952691,810443,222863,103421,4139),(5,910583,237821,222863,41381,36887),(5,910583,455093,405221,216431,2027),(2,951557,455093,111431,82781,18443),
       (2,910583,237821,103421,89189,36887),(2,951557,910583,111431,82781,9221),(2,910583,455291,106031,82763,20261),(5,910583,811493,476111,103421,2027),
       (2,910583,476111,111431,82781,18443),(2,952691,910583,405221,103511,2027),(23,951557,455291,103511,89189,18443),(5,910583,811493,381077,103511,2531),
       (7,910583,811493,233267,41381,10343),(11,952691,455291,111431,82763,18443),(5,910583,811493,455291,106031,2069),(2,952691,811493,455291,455093,461),
       (13,952691,381077,237821,165527,5171),(2,951557,476111,381077,103421,4139),(5,952691,381077,237821,82763,10343),(5,972431,952691,951557,20261,4139),
       (2,972431,910583,381077,232853,941),(2,972431,381077,222863,216431,4139),(5,952691,951557,222863,89189,4139),(2,972431,455093,442271,405221,941),
       (2,951557,237821,216431,165527,9221),(5,972431,232853,216431,165527,9221),(2,951557,442271,237821,36887,20261),(5,972431,951557,810443,216431,461),
       (2,951557,811493,442271,86573,2531),(5,972431,951557,216431,20261,18443),(2,951557,442271,216431,89189,9221),(2,952691,106031,103511,86573,82763),
       (2,952691,476111,216431,82763,9221),(13,952691,442271,216431,89189,9221),(5,951557,455093,103421,82763,20261),(5,951557,455093,405221,41381,10343),
       (2,951557,165527,111431,103421,41381),(2,951557,111431,103421,82781,82763),(5,910583,237821,165527,103511,20261),(5,972431,810443,103421,89189,10343)]
      (by decide +kernel)
  have b7 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 150403529143317725734142987 ≤ p ∧ p < 156953869174131224547096299 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _
      [(2,910583,476111,103421,82781,20261),(5,952691,455291,405221,41381,10343),(7,952691,455291,405221,103421,4139),(2,972431,810443,103511,89189,10343),
       (5,910583,442271,111431,82781,20261),(13,972431,810443,455291,455093,461),(5,972431,811493,222863,103421,4139),(2,972431,910583,455093,20261,9221),
       (2,972431,910583,111431,41381,18443),(5,951557,512579,405221,41381,9221),(5,952691,232853,222863,41381,36887),(2,972431,952691,951557,41381,2069),
       (5,972431,476111,381077,41381,10343),(5,952691,810443,222863,106031,4139),(5,951557,233267,222863,82781,18443),(2,952691,811493,512579,36887,5171),
       (2,952691,811493,222863,106031,4139),(2,952691,910583,233267,20261,18443),(2,952691,910583,512579,18443,9221),(5,952691,910583,811493,233267,461),
       (7,910583,455093,405221,222863,2027),(2,951557,476111,455093,89189,4139),(5,951557,455291,381077,111431,4139),(5,972431,442271,165527,103511,10343),
       (7,972431,442271,232853,41381,18443),(11,972431,476111,103421,86573,18443),(2,972431,951557,103511,86573,9221),(13,972431,811493,442271,86573,2531),
       (5,952691,476111,442271,405221,941),(5,972431,952691,216431,36887,10343),(2,972431,442271,111431,86573,18443),(11,972431,442271,216431,89189,9221),
       (2,910583,405221,232853,86573,10343),(7,951557,455093,232853,82763,9221),(5,952691,405221,237821,41381,20261),(2,951557,405221,216431,89189,10343),
       (2,951557,512579,165527,103421,9221),(2,910583,811493,232853,86573,5171),(5,972431,232853,111431,82781,36887),(5,910583,381077,232853,103421,9221),
       (5,951557,233267,165527,103511,20261),(2,910583,810443,233267,86573,5171),(5,951557,476111,455291,20261,18443),(2,952691,405221,233267,165527,5171),
       (2,910583,512579,216431,41381,18443),(2,910583,381077,106031,103421,20261),(2,972431,910583,405221,106031,2027),(2,910583,381077,232853,103511,9221),
       (17,910583,811493,233267,86573,5171),(2,952691,476111,111431,82781,18443),(2,952691,951557,103511,89189,9221),(5,972431,811493,106031,89189,10343),
       (5,952691,811493,233267,82781,5171),(5,952691,381077,222863,103511,9221),(2,952691,811493,233267,103511,4139),(2,951557,442271,381077,237821,2027),
       (2,972431,442271,381077,233267,2027),(2,910583,811493,455093,111431,2069),(5,951557,222863,111431,89189,36887),(2,952691,951557,512579,82763,2027),
       (5,972431,216431,103511,86573,41381),(5,952691,810443,106031,103421,9221),(2,952691,910583,442271,216431,941),(5,951557,442271,232853,86573,9221)]
      (by decide +kernel)
  have b8 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 156953869174131224547096299 ≤ p ∧ p < 161888566364025604268544143 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _
      [(2,972431,910583,103511,82781,10343),(2,951557,811493,237821,82763,5171),(5,951557,216431,103421,89189,41381),(5,951557,476111,405221,103511,4139),
       (2,972431,237821,111431,82763,36887),(17,972431,951557,405221,103511,2027),(2,972431,405221,233267,165527,5171),(11,972431,233267,165527,103421,20261),
       (2,951557,216431,103511,89189,41381),(7,952691,476111,405221,103421,4139),(2,952691,455093,165527,106031,10343),(11,910583,476111,103511,86573,20261),
       (7,972431,811493,476111,20261,10343),(11,952691,442271,405221,89189,5171),(2,952691,476111,405221,103511,4139),(5,972431,811493,233267,41381,10343),
       (13,972431,106031,103511,89189,82781),(5,952691,476111,455291,41381,9221),(2,952691,476111,233267,36887,20261),(5,910583,455291,222863,165527,5171),
       (2,952691,381077,111431,106031,18443),(5,910583,232853,165527,111431,20261),(5,910583,810443,232853,89189,5171),(5,910583,811493,455093,232853,1013),
       (2,910583,811493,232853,89189,5171),(5,910583,810443,512579,455093,461),(2,952691,810443,455093,111431,2027),(5,910583,512579,111431,82763,18443),
       (17,951557,455291,111431,89189,18443),(2,952691,811493,455093,222863,1013),(2,910583,476111,111431,89189,18443),(2,952691,811493,455291,111431,2027),
       (2,972431,512579,232853,165527,4139),(2,951557,512579,476111,82763,4139),(2,951557,455291,381077,237821,2027),(5,951557,512579,442271,89189,4139),
       (2,952691,512579,455093,381077,941),(2,972431,811493,106031,103421,9221),(5,972431,216431,106031,86573,41381),(5,951557,910583,216431,41381,10343),
       (2,910583,442271,232853,82763,10343),(2,972431,455093,405221,86573,5171),(5,972431,952691,405221,41381,5171),(2,910583,476111,216431,82781,10343),
       (2,951557,810443,232853,86573,5171),(11,972431,952691,405221,103511,2069),(2,952691,442271,222863,82781,10343),(2,952691,910583,442271,20261,10343),
       (5,952691,951557,910583,103511,941),(5,951557,910583,455291,442271,461),(7,972431,952691,910583,18443,5171),(2,951557,810443,476111,232853,941),
       (2,952691,910583,455291,442271,461),(5,952691,951557,232853,36887,10343),(5,951557,811493,476111,232853,941),(17,951557,512579,216431,82763,9221),
       (5,951557,405221,233267,216431,4139),(5,972431,951557,811493,232853,461),(2,951557,233267,106031,82781,41381),(2,952691,455291,232853,86573,9221),
       (2,972431,233267,165527,106031,20261),(2,952691,476111,111431,86573,18443),(5,952691,811493,233267,86573,5171),(5,951557,222863,111431,82763,41381)]
      (by decide +kernel)
  have b9 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 161888566364025604268544143 ≤ p ∧ p < 169278360767022399337466699 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _
      [(5,910583,512579,103421,82763,20261),(5,972431,810443,222863,111431,4139),(5,951557,810443,232853,222863,2027),(2,951557,455093,381077,237821,2069),
       (2,811493,810443,512579,237821,1013),(5,972431,512579,476111,82763,4139),(7,952691,811493,232853,222863,2027),(6,952691,512579,222863,36887,20261),
       (11,910583,442271,106031,103511,18443),(2,952691,512579,381077,216431,2027),(2,951557,810443,111431,103421,9221),(7,811493,810443,476111,103421,2531),
       (2,972431,951557,910583,103421,941),(13,910583,442271,237821,82781,10343),(2,951557,405221,222863,103511,9221),(7,910583,476111,442271,82763,5171),
       (2,972431,910583,442271,20261,10343),(5,951557,232853,216431,165527,10343),(17,972431,232853,216431,82763,20261),(11,972431,232853,106031,82763,41381),
       (2,972431,476111,232853,82781,9221),(2,972431,455291,232853,86573,9221),(5,972431,405221,233267,86573,10343),(2,972431,810443,233267,216431,2069),
       (5,972431,951557,811493,237821,461),(5,972431,952691,106031,41381,20261),(5,972431,952691,476111,20261,9221),(2,972431,381077,233267,103421,9221),
       (2,910583,455291,232853,165527,5171),(2,951557,910583,222863,82763,5171),(5,972431,810443,455093,111431,2069),(2,972431,455093,111431,82781,20261),
       (5,952691,910583,165527,111431,5171),(2,910583,455291,455093,216431,2027),(5,951557,455093,405221,232853,2027),(2,952691,810443,237821,222863,2027),
       (5,952691,405221,381077,222863,2531),(5,952691,811493,455093,232853,1013),(11,972431,232853,111431,89189,36887),(2,951557,811493,233267,222863,2069),
       (2,952691,512579,222863,41381,18443),(5,972431,951557,381077,232853,1013),(7,952691,512579,381077,86573,5171),(5,910583,232853,103511,103421,36887),
       (2,951557,455093,216431,86573,10343),(5,972431,237821,216431,82763,20261),(2,951557,811493,405221,106031,2531),(11,972431,455093,237821,86573,9221),
       (5,952691,951557,103511,86573,10343),(5,951557,232853,216431,86573,20261),(5,972431,233267,103511,86573,41381),(5,952691,405221,222863,106031,9221),
       (5,910583,455093,237821,165527,5171),(2,972431,512579,106031,86573,18443),(2,972431,455093,165527,111431,10343),(5,972431,910583,165527,111431,5171),
       (5,910583,476111,455093,103421,4139),(5,972431,910583,455093,103421,2027),(7,951557,910583,455291,103511,2069),(2,952691,910583,455291,41381,5171),
       (2,972431,910583,103511,89189,10343),(2,951557,237821,165527,111431,20261),(5,951557,232853,111431,82781,41381),(2,972431,232853,222863,82781,20261)]
      (by decide +kernel)
  have b10 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 169278360767022399337466699 ≤ p ∧ p < 180136360296615945278112347 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _
      [(2,910583,476111,232853,41381,20261),(5,910583,476111,405221,237821,2027),(5,910583,512579,405221,216431,2069),(7,951557,811493,237821,89189,5171),
       (5,910583,237821,233267,82763,20261),(11,972431,952691,405221,89189,2531),(2,951557,111431,103511,89189,86573),(5,972431,455093,232853,89189,9221),
       (5,972431,810443,476111,111431,2027),(2,910583,381077,237821,111431,9221),(2,910583,381077,222863,106031,10343),(5,952691,910583,222863,216431,2027),
       (7,972431,111431,106031,89189,82781),(7,952691,442271,111431,89189,20261),(2,910583,405221,216431,103511,10343),(7,910583,811493,216431,103421,5171),
       (2,951557,512579,455291,381077,1013),(11,972431,442271,232853,82781,10343),(2,952691,951557,512579,89189,2069),(2,910583,405221,237821,106031,9221),
       (2,972431,952691,216431,41381,10343),(5,952691,405221,106031,103511,20261),(2,972431,952691,455291,216431,941),(2,952691,476111,455291,442271,941),
       (2,952691,237821,216431,86573,20261),(5,972431,233267,216431,86573,20261),(5,972431,237821,233267,86573,18443),(2,972431,910583,455291,41381,5171),
       (7,972431,455093,232853,41381,20261),(11,951557,910583,455093,232853,941),(5,972431,810443,512579,103421,2069),(2,952691,455291,232853,165527,5171),
       (5,951557,237821,103511,89189,41381),(5,952691,910583,232853,103421,4139),(2,952691,951557,910583,103421,1013),(2,952691,910583,476111,82781,2531),
       (5,952691,951557,910583,111431,941),(2,952691,910583,233267,41381,10343),(2,952691,512579,405221,216431,2027),(2,952691,810443,476111,233267,1013),
       (5,910583,442271,405221,103421,5171),(2,910583,512579,381077,237821,2069),(2,972431,442271,237821,82763,10343),(5,951557,811493,106031,103511,10343),
       (2,952691,442271,233267,86573,10343),(2,951557,910583,476111,103421,2069),(11,972431,952691,222863,82763,5171),(2,972431,910583,222863,216431,2069),
       (5,972431,952691,455093,103421,2027),(7,951557,476111,405221,232853,2069),(2,972431,952691,910583,111431,941),(23,951557,512579,103421,86573,20261),
       (2,910583,455291,442271,233267,2069),(5,952691,951557,405221,237821,1013),(5,972431,512579,232853,82763,9221),(11,951557,811493,512579,237821,941),
       (5,952691,512579,405221,216431,2069),(2,910583,476111,222863,89189,10343),(2,952691,442271,216431,106031,9221),(5,951557,512579,405221,222863,2027),
       (2,952691,455093,216431,103421,9221),(2,910583,476111,216431,103511,9221),(2,952691,232853,106031,103511,36887),(7,972431,476111,442271,106031,4139)]
      (by decide +kernel)
  have b11 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 180136360296615945278112347 ≤ p ∧ p < 190078525288578608446878467 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _
      [(2,972431,810443,405221,111431,2531),(5,972431,455093,237821,165527,5171),(5,972431,455291,237821,82781,10343),(13,972431,476111,455093,41381,10343),
       (2,972431,952691,455291,41381,5171),(11,951557,512579,216431,82781,10343),(2,952691,951557,455093,86573,2531),(5,972431,405221,237821,233267,4139),
       (5,951557,455291,233267,86573,10343),(2,952691,951557,216431,111431,4139),(2,972431,237821,106031,89189,41381),(5,952691,951557,442271,89189,2531),
       (13,952691,951557,233267,82781,5171),(2,951557,476111,455291,106031,4139),(13,951557,910583,512579,442271,461),(2,910583,512579,455093,82763,5171),
       (2,910583,512579,455291,41381,10343),(2,972431,910583,455093,111431,2027),(5,972431,811493,442271,103421,2531),(5,972431,455093,216431,103511,9221),
       (5,972431,232853,106031,103421,36887),(5,951557,811493,216431,106031,5171),(5,951557,442271,222863,106031,9221),(11,972431,222863,216431,106031,18443),
       (2,910583,476111,216431,106031,9221),(5,952691,442271,111431,106031,18443),(5,952691,476111,106031,103511,18443),(2,910583,810443,476111,103421,2531),
       (5,951557,455291,111431,103421,18443),(2,910583,222863,216431,103511,20261),(5,951557,811493,111431,103511,10343),(5,972431,951557,232853,82763,5171),
       (2,951557,512579,442271,82763,5171),(2,952691,455093,442271,232853,2069),(5,972431,951557,476111,222863,941),(2,951557,405221,233267,111431,9221),
       (2,972431,910583,476111,216431,1013),(2,972431,952691,216431,89189,5171),(2,972431,951557,233267,103511,4139),(2,972431,952691,476111,455291,461),
       (2,952691,455291,442271,233267,2069),(5,972431,952691,233267,103511,4139),(2,951557,910583,232853,222863,2069),(5,951557,381077,222863,111431,10343),
       (5,952691,910583,512579,82763,2531),(7,952691,512579,222863,165527,5171),(7,910583,811493,810443,165527,941),(19,910583,811493,165527,82763,9221),
       (13,951557,810443,512579,233267,1013),(2,951557,106031,103511,103421,86573),(2,972431,405221,216431,106031,10343),(5,952691,216431,106031,103421,41381),
       (2,952691,476111,216431,103511,9221),(2,972431,910583,405221,103511,2531),(11,972431,810443,111431,103511,10343),(5,952691,111431,103511,103421,82781),
       (2,972431,910583,111431,103511,9221),(2,951557,810443,111431,106031,10343),(2,972431,476111,237821,82763,10343),(2,972431,405221,232853,111431,9221),
       (11,972431,455291,237821,86573,10343),(2,972431,512579,442271,103421,4139),(2,952691,910583,111431,106031,9221),(7,972431,952691,233267,216431,2027)]
      (by decide +kernel)
  have b12 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 190078525288578608446878467 ≤ p ∧ p < 199022765266080453624156299 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _
      [(2,951557,910583,455291,237821,1013),(2,972431,951557,455093,89189,2531),(2,972431,455291,232853,222863,4139),(5,910583,476111,455093,237821,2027),
       (5,951557,910583,512579,103511,2069),(5,952691,455291,455093,237821,2027),(2,972431,910583,381077,111431,2531),(5,952691,455093,381077,111431,5171),
       (7,972431,910583,512579,103511,2027),(7,972431,910583,233267,111431,4139),(2,952691,951557,233267,222863,2027),(2,910583,237821,103511,103421,41381),
       (5,951557,910583,103511,103421,10343),(2,972431,111431,103511,103421,82763),(5,951557,810443,476111,103421,2531),(7,910583,405221,232853,216431,5171),
       (2,951557,810443,442271,111431,2531),(5,951557,455291,232853,103421,9221),(2,951557,811493,476111,103421,2531),(2,951557,165527,89189,82781,82763),
       (5,972431,232853,111431,103421,36887),(2,952691,405221,222863,216431,5171),(2,972431,910583,405221,106031,2531),(7,951557,512579,103511,103421,18443),
       (2,951557,111431,106031,103511,82763),(2,910583,442271,405221,233267,2531),(11,952691,811493,232853,103511,5171),(2,972431,951557,232853,216431,2069),
       (2,952691,951557,237821,216431,2069),(7,951557,512579,442271,86573,5171),(13,972431,952691,232853,86573,5171),(5,972431,512579,442271,106031,4139),
       (7,951557,455291,455093,237821,2069),(5,972431,476111,455093,222863,2069),(5,972431,455093,381077,111431,5171),(5,951557,512579,222863,86573,10343),
       (7,952691,951557,232853,111431,4139),(5,910583,476111,381077,232853,2531),(5,951557,910583,512579,233267,941),(5,952691,512579,233267,165527,5171),
       (13,952691,512579,442271,222863,2027),(17,910583,512579,455093,89189,5171),(2,910583,512579,455291,222863,2069),(17,972431,455093,232853,103421,9221),
       (5,972431,810443,216431,111431,5171),(2,972431,111431,106031,103421,82763),(7,972431,165527,89189,82781,82763),(5,972431,455291,232853,103511,9221),
       (2,972431,951557,237821,86573,5171),(2,951557,476111,442271,237821,2069),(5,951557,237821,222863,106031,18443),(5,951557,233267,232853,103511,18443),
       (7,952691,476111,442271,237821,2069),(2,952691,811493,476111,106031,2531),(5,951557,455291,405221,222863,2531),(11,910583,810443,476111,111431,2531),
       (2,910583,455291,405221,233267,2531),(2,910583,455291,233267,111431,9221),(2,972431,951557,455291,232853,1013),(17,951557,476111,237821,222863,4139),
       (2,951557,512579,476111,455093,941),(2,972431,512579,222863,86573,10343),(2,972431,951557,455093,233267,1013),(2,972431,910583,512579,216431,1013)]
      (by decide +kernel)
  have b13 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 199022765266080453624156299 ≤ p ∧ p < 214009786502380512835530803 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _
      [(2,910583,512579,442271,237821,2027),(2,972431,512579,216431,89189,10343),(2,972431,810443,165527,41381,18443),(5,951557,910583,512579,222863,1013),
       (5,951557,442271,222863,103421,10343),(5,972431,405221,237821,103511,10343),(2,951557,455291,216431,103511,10343),(5,972431,476111,103511,103421,20261),
       (2,952691,910583,442271,103421,2531),(2,972431,910583,106031,103421,10343),(2,952691,455093,216431,103511,10343),(5,952691,455291,216431,103511,10343),
       (2,951557,111431,106031,103421,86573),(5,951557,381077,165527,82781,20261),(2,952691,381077,165527,82781,20261),(2,952691,455093,237821,106031,9221),
       (2,972431,476111,222863,106031,9221),(2,952691,811493,381077,165527,2069),(2,972431,910583,405221,111431,2531),(2,951557,455093,111431,103511,20261),
       (5,952691,455291,111431,103421,20261),(5,910583,233267,111431,103421,41381),(5,952691,455093,111431,103511,20261),(2,951557,811493,232853,222863,2531),
       (2,972431,512579,476111,103421,4139),(2,910583,811493,512579,106031,2531),(2,972431,952691,476111,111431,2069),(23,910583,442271,165527,82763,18443),
       (2,952691,810443,86573,82763,18443),(2,910583,810443,405221,82763,4139),(5,952691,512579,455291,111431,4139),(2,910583,381077,86573,82763,41381),
       (5,972431,811493,237821,106031,5171),(5,972431,455291,237821,106031,9221),(2,972431,476111,216431,111431,9221),(2,951557,232853,216431,106031,20261),
       (2,951557,476111,232853,106031,9221),(2,972431,233267,232853,106031,18443),(11,952691,910583,455093,103421,2531),(2,952691,910583,222863,103421,5171),
       (2,952691,910583,455093,103511,2531),(5,951557,222863,111431,106031,41381),(7,972431,476111,455291,237821,2069),(5,951557,111431,106031,103511,89189),
       (5,972431,512579,232853,86573,10343),(5,951557,512579,442271,237821,2027),(5,972431,405221,86573,82763,36887),(2,972431,952691,512579,233267,941),
       (11,952691,512579,232853,89189,10343),(2,972431,951557,106031,103511,10343),(7,910583,810443,89189,86573,18443),(13,952691,810443,165527,89189,9221),
       (13,952691,405221,89189,82763,36887),(5,972431,232853,216431,106031,20261),(5,951557,810443,237821,111431,5171),(2,951557,405221,237821,111431,10343),
       (5,951557,455093,237821,111431,9221),(5,910583,405221,237821,233267,5171),(2,972431,811493,476111,111431,2531),(5,972431,512579,237821,86573,10343),
       (2,951557,811493,233267,232853,2531),(2,972431,512579,476111,216431,2069),(7,972431,952691,512579,237821,941),(2,972431,476111,237821,233267,4139)]
      (by decide +kernel)
  have b14 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 214009786502380512835530803 ≤ p ∧ p < 230922326858206038840160067 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _
      [(2,951557,512579,237821,89189,10343),(19,972431,512579,232853,89189,10343),(7,952691,512579,455093,237821,2027),(7,972431,811493,810443,165527,1013),
       (5,972431,952691,512579,111431,2027),(2,910583,405221,381077,41381,18443),(5,951557,910583,476111,103421,2531),(5,951557,455093,216431,111431,10343),
       (5,952691,951557,111431,103421,10343),(2,951557,455291,222863,216431,5171),(2,972431,476111,111431,103511,20261),(5,952691,910583,442271,111431,2531),
       (7,952691,442271,222863,111431,10343),(2,952691,455291,233267,103421,10343),(2,952691,233267,232853,103421,20261),(2,952691,910583,810443,165527,941),
       (2,910583,455093,86573,82781,36887),(2,972431,442271,232853,106031,10343),(11,910583,455093,237821,216431,5171),(2,972431,455093,216431,111431,10343),
       (13,952691,455093,237821,103511,10343),(5,972431,910583,216431,111431,5171),(5,972431,910583,442271,111431,2531),(2,952691,455291,232853,106031,10343),
       (5,951557,455093,233267,106031,10343),(19,952691,512579,237821,103511,9221),(5,972431,512579,233267,103421,9221),(2,952691,910583,455093,111431,2531),
       (2,952691,442271,165527,86573,18443),(2,951557,810443,512579,111431,2531),(7,951557,811493,512579,111431,2531),(2,951557,512579,237821,232853,4139),
       (2,910583,442271,405221,165527,4139),(5,910583,811493,442271,82781,4139),(5,952691,512579,476111,232853,2069),(2,972431,512579,381077,233267,2531),
       (2,952691,222863,165527,86573,36887),(2,910583,381077,106031,82763,36887),(2,972431,476111,455291,103421,5171),(2,951557,455093,237821,106031,10343),
       (2,952691,910583,237821,106031,5171),(5,972431,476111,237821,111431,9221),(2,952691,476111,455093,106031,5171),(5,951557,237821,232853,106031,20261),
       (2,972431,455093,233267,106031,10343),(5,952691,442271,233267,111431,10343),(2,910583,512579,455093,103511,5171),(5,951557,811493,216431,36887,18443),
       (5,952691,237821,222863,111431,20261),(13,910583,455093,405221,36887,18443),(5,951557,810443,165527,86573,10343),(7,951557,237821,165527,82763,36887),
       (2,951557,811493,165527,86573,10343),(5,910583,237821,165527,86573,36887),(11,952691,810443,216431,165527,4139),(2,952691,165527,106031,82781,82763),
       (5,951557,442271,89189,82763,36887),(2,972431,405221,381077,82763,9221),(2,972431,216431,165527,89189,36887),(2,952691,455291,165527,86573,18443),
       (5,972431,811493,381077,36887,10343),(2,910583,811493,455291,82763,4139),(2,951557,455093,237821,216431,5171),(13,972431,476111,232853,103421,10343)]
      (by decide +kernel)
  have b15 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 230922326858206038840160067 ≤ p ∧ p < 248015951666972821074748199 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _
      [(2,972431,910583,237821,106031,5171),(2,972431,476111,233267,103421,10343),(5,972431,952691,442271,111431,2531),(2,952691,811493,89189,82763,20261),
       (5,972431,476111,233267,103511,10343),(2,952691,442271,405221,36887,18443),(5,910583,512579,232853,103421,10343),(5,951557,455291,232853,222863,5171),
       (11,952691,455291,455093,232853,2531),(5,972431,237821,222863,111431,20261),(2,972431,512579,111431,103511,20261),(5,952691,476111,455291,222863,2531),
       (5,910583,810443,103511,82763,18443),(5,910583,811493,103421,82763,18443),(5,972431,405221,86573,82781,41381),(5,972431,951557,82781,82763,18443),
       (5,972431,455291,86573,82781,36887),(2,951557,910583,165527,89189,9221),(2,910583,381077,165527,111431,18443),(2,972431,811493,405221,89189,4139),
       (19,910583,476111,89189,82781,36887),(2,910583,811493,233267,165527,4139),(7,952691,910583,89189,41381,36887),(5,952691,910583,89189,82781,18443),
       (5,952691,455291,89189,82781,36887),(5,910583,381077,103511,89189,36887),(2,952691,476111,232853,216431,5171),(2,972431,951557,233267,106031,5171),
       (7,910583,455291,237821,232853,5171),(5,910583,512579,237821,103421,10343),(5,951557,476111,455093,111431,5171),(2,972431,455291,232853,111431,10343),
       (5,972431,476111,455291,222863,2531),(2,972431,455291,455093,233267,2531),(2,972431,811493,810443,20261,9221),(7,910583,811493,237821,36887,18443),
       (2,910583,811493,106031,82763,18443),(2,952691,811493,455093,36887,9221),(5,952691,381077,216431,82781,18443),(13,972431,952691,381077,36887,9221),
       (5,951557,810443,455291,165527,2069),(2,910583,165527,111431,86573,82763),(11,910583,810443,455093,86573,4139),(13,951557,811493,455093,165527,2069),
       (5,952691,222863,165527,82781,41381),(2,952691,165527,111431,82781,82763),(2,910583,405221,381077,82781,10343),(2,910583,233267,165527,82763,41381),
       (2,952691,165527,103511,89189,82763),(2,972431,455291,89189,82763,36887),(5,910583,455291,381077,82763,9221),(5,972431,910583,811493,82781,2027),
       (5,972431,455291,455093,237821,2531),(11,951557,512579,455093,106031,5171),(5,910583,811493,103511,86573,18443),(11,972431,381077,216431,165527,9221),
       (5,910583,237821,165527,82763,41381),(2,972431,165527,103511,89189,82763),(7,972431,811493,455291,165527,2069),(5,952691,951557,405221,165527,2027),
       (11,951557,381077,111431,82763,36887),(5,952691,910583,381077,20261,18443),(7,910583,381077,233267,165527,9221),(5,951557,455093,237821,232853,5171)]
      (by decide +kernel)
  have b16 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 248015951666972821074748199 ≤ p ∧ p < 262292815273282162032167663 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _
      [(17,910583,455291,165527,89189,20261),(2,951557,455291,237821,232853,5171),(5,951557,512579,476111,103421,5171),(7,972431,512579,455291,216431,2531),
       (5,972431,405221,103421,82763,36887),(2,972431,405221,103511,82763,36887),(7,811493,810443,455291,442271,941),(5,972431,811493,165527,103511,9221),
       (5,972431,810443,442271,381077,941),(2,972431,811493,233267,36887,18443),(5,910583,810443,455093,20261,18443),(2,952691,951557,810443,82781,2069),
       (5,951557,810443,442271,89189,4139),(13,952691,405221,381077,165527,5171),(2,952691,476111,405221,165527,4139),(2,952691,910583,86573,82781,20261),
       (7,952691,811493,237821,165527,4139),(2,910583,381077,237821,82781,18443),(2,952691,951557,811493,41381,4139),(5,952691,442271,165527,89189,20261),
       (5,952691,811493,381077,82763,5171),(5,972431,381077,222863,82781,18443),(2,910583,476111,381077,82781,9221),(5,952691,811493,455093,381077,941),
       (7,952691,811493,381077,103511,4139),(2,910583,455093,89189,82763,41381),(5,972431,476111,455093,237821,2531),(2,972431,512579,232853,106031,10343),
       (2,951557,512579,233267,216431,5171),(13,952691,512579,476111,216431,2531),(2,972431,952691,233267,232853,2531),(2,951557,405221,216431,41381,36887),
       (2,952691,951557,381077,89189,4139),(2,951557,811493,216431,41381,18443),(2,910583,512579,237821,111431,10343),(2,910583,222863,165527,103421,36887),
       (2,972431,405221,381077,82781,10343),(17,972431,951557,811493,82781,2069),(2,811493,810443,512579,36887,10343),(5,972431,442271,165527,89189,20261),
       (2,972431,455093,381077,41381,18443),(5,972431,455093,381077,82781,9221),(2,952691,442271,89189,82781,41381),(5,972431,952691,811493,82763,2069),
       (2,972431,910583,381077,41381,9221),(5,972431,811493,455093,381077,941),(11,972431,952691,910583,36887,4139),(2,951557,381077,222863,86573,18443),
       (11,952691,512579,86573,82781,36887),(7,952691,381077,165527,106031,20261),(5,952691,381077,233267,41381,36887),(2,910583,455093,405221,381077,2027),
       (5,952691,165527,111431,89189,82781),(17,910583,811493,512579,82781,4139),(2,972431,476111,233267,232853,5171),(2,951557,810443,442271,36887,10343),
       (5,972431,512579,233267,216431,5171),(5,952691,810443,442271,36887,10343),(5,910583,442271,165527,106031,18443),(5,910583,476111,442271,36887,18443),
       (5,952691,455291,442271,36887,18443),(5,952691,405221,106031,86573,36887),(13,910583,405221,103511,82763,41381),(5,972431,237821,165527,82763,41381)]
      (by decide +kernel)
  have b17 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 262292815273282162032167663 ≤ p ∧ p < 279223108933638621570980663 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _
      [(5,910583,810443,232853,41381,18443),(2,951557,811493,810443,103421,2027),(2,951557,405221,111431,82781,36887),(2,972431,910583,165527,86573,10343),
       (11,952691,810443,222863,82781,9221),(17,952691,910583,405221,20261,18443),(5,952691,455291,442271,165527,4139),(2,951557,233267,165527,86573,41381),
       (2,952691,951557,405221,86573,4139),(2,952691,381077,237821,41381,36887),(5,972431,952691,810443,381077,461),(5,972431,952691,381077,20261,18443),
       (2,951557,910583,222863,165527,4139),(11,972431,810443,455093,89189,4139),(5,910583,381077,111431,82763,41381),(2,910583,381077,232853,89189,18443),
       (2,951557,216431,165527,106031,36887),(2,951557,811493,103421,82781,20261),(2,910583,405221,216431,82781,20261),(2,910583,405221,237821,41381,36887),
       (2,952691,810443,455093,405221,941),(5,972431,405221,222863,41381,36887),(13,972431,810443,222863,82781,9221),(7,972431,405221,222863,82781,18443),
       (5,952691,811493,103421,82781,20261),(5,952691,455093,405221,82781,9221),(13,952691,811493,103511,82763,20261),(5,972431,405221,103511,89189,36887),
       (2,952691,811493,103511,82781,20261),(5,972431,476111,165527,86573,20261),(11,952691,476111,86573,82763,41381),(5,952691,381077,103421,86573,41381),
       (2,952691,442271,405221,381077,2069),(5,952691,811493,106031,89189,18443),(2,972431,910583,455093,165527,2027),(7,910583,476111,455291,165527,4139),
       (5,952691,910583,455093,82781,4139),(5,972431,810443,512579,165527,2027),(2,952691,951557,89189,82763,20261),(5,952691,951557,89189,82781,20261),
       (2,951557,233267,89189,82781,82763),(2,952691,810443,381077,111431,4139),(2,952691,810443,476111,89189,4139),(7,910583,810443,381077,233267,2069),
       (2,972431,951557,811493,89189,2027),(7,952691,455291,405221,381077,2027),(2,972431,442271,103421,82763,36887),(2,952691,811493,455291,381077,1013),
       (5,952691,455093,103511,82781,36887),(2,952691,910583,103511,41381,36887),(2,972431,811493,455291,36887,10343),(5,951557,810443,476111,20261,18443),
       (2,951557,811493,810443,216431,1013),(2,951557,405221,233267,165527,9221),(2,951557,811493,476111,20261,18443),(2,910583,810443,405221,111431,4139),
       (2,972431,455291,455093,165527,4139),(5,972431,910583,455291,82763,4139),(2,951557,476111,89189,82763,41381),(2,910583,237821,89189,86573,82763),
       (2,910583,405221,381077,237821,4139),(2,951557,910583,233267,165527,4139),(5,952691,381077,111431,82763,41381),(13,972431,811493,381077,111431,4139)]
      (by decide +kernel)
  have b18 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 279223108933638621570980663 ≤ p ∧ p < 293380492343896880029949159 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _
      [(5,910583,512579,165527,89189,20261),(2,972431,811493,165527,103511,10343),(2,910583,455291,442271,82763,9221),(11,910583,811493,455291,442271,941),
       (2,972431,405221,232853,165527,9221),(2,972431,405221,232853,41381,36887),(2,951557,455093,405221,86573,9221),(7,951557,811493,405221,216431,2069),
       (2,952691,951557,810443,18443,10343),(5,972431,951557,442271,165527,2069),(5,952691,810443,165527,106031,10343),(2,910583,405221,106031,86573,41381),
       (5,952691,810443,476111,405221,941),(2,910583,476111,405221,86573,9221),(5,972431,811493,233267,41381,18443),(17,910583,810443,165527,111431,10343),
       (2,910583,455291,222863,41381,36887),(2,910583,455291,111431,82781,36887),(5,951557,910583,237821,165527,4139),(2,952691,951557,455093,82781,4139),
       (5,910583,512579,442271,165527,4139),(7,972431,952691,455291,165527,2027),(2,952691,405221,381077,232853,4139),(5,951557,811493,512579,381077,941),
       (2,952691,811493,381077,233267,2069),(2,951557,910583,103421,86573,18443),(5,951557,455291,216431,82781,18443),(5,972431,222863,216431,82763,36887),
       (2,951557,910583,811493,216431,941),(2,910583,165527,106031,103511,86573),(2,972431,455291,405221,86573,9221),(2,972431,952691,405221,36887,10343),
       (2,952691,811493,442271,165527,2531),(2,952691,442271,222863,82781,18443),(5,972431,476111,455291,36887,18443),(2,910583,811493,442271,106031,4139),
       (2,910583,442271,233267,82781,18443),(5,910583,455093,405221,82763,10343),(2,910583,455291,405221,165527,5171),(2,910583,165527,111431,103511,82781),
       (2,951557,811493,111431,82763,20261),(7,952691,810443,455291,405221,1013),(5,811493,810443,512579,82781,5171),(5,951557,811493,111431,82781,20261),
       (2,972431,455093,381077,82781,10343),(2,972431,910583,381077,82763,5171),(5,972431,910583,476111,82763,4139),(2,972431,811493,810443,111431,2027),
       (2,910583,811493,233267,41381,20261),(5,972431,910583,455291,381077,941),(2,972431,381077,232853,82763,20261),(2,972431,233267,89189,86573,82781),
       (2,972431,811493,381077,233267,2069),(2,951557,442271,165527,103421,20261),(7,972431,237821,165527,103421,36887),(2,910583,216431,103421,86573,82781),
       (2,951557,455093,442271,41381,18443),(5,972431,455093,216431,41381,36887),(19,910583,442271,237821,82781,18443),(7,952691,810443,455093,442271,941),
       (5,972431,442271,103421,89189,36887),(13,952691,455093,442271,82763,9221),(23,972431,910583,811493,442271,461),(5,972431,951557,232853,36887,18443)]
      (by decide +kernel)
  have b19 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 293380492343896880029949159 ≤ p ∧ p < 306069652829332878012377003 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _
      [(13,951557,910583,106031,86573,18443),(5,972431,442271,381077,86573,10343),(5,951557,442271,106031,89189,36887),(5,952691,455093,106031,86573,36887),
       (7,952691,381077,106031,103421,36887),(2,952691,442271,106031,89189,36887),(13,910583,405221,232853,165527,10343),(2,951557,810443,165527,111431,10343),
       (2,910583,810443,222863,86573,10343),(2,952691,910583,405221,165527,2531),(2,910583,455093,232853,41381,36887),(2,972431,405221,222863,82781,20261),
       (2,910583,405221,111431,86573,41381),(11,951557,910583,222863,82763,9221),(2,951557,455291,103421,89189,36887),(2,952691,455093,222863,82763,18443),
       (7,910583,811493,455093,216431,2027),(2,951557,910583,381077,86573,5171),(2,972431,951557,476111,165527,2027),(13,952691,951557,455291,86573,4139),
       (2,972431,476111,405221,381077,2069),(7,972431,952691,476111,165527,2027),(2,952691,910583,476111,86573,4139),(5,952691,811493,232853,89189,9221),
       (2,952691,455291,442271,381077,2027),(5,910583,810443,111431,89189,20261),(2,972431,442271,405221,82763,10343),(11,951557,216431,165527,106031,41381),
       (2,972431,232853,216431,82763,36887),(5,972431,232853,216431,82781,36887),(5,952691,951557,216431,41381,18443),(7,910583,216431,106031,86573,82781),
       (13,952691,476111,216431,82763,18443),(2,952691,455291,216431,86573,18443),(2,951557,810443,455291,82763,5171),(5,972431,810443,455291,165527,2531),
       (5,972431,810443,222863,165527,5171),(5,952691,455093,405221,165527,5171),(13,951557,165527,111431,103511,82781),(17,910583,222863,216431,82781,41381),
       (2,952691,455291,405221,82763,10343),(2,952691,910583,455093,405221,941),(2,910583,811493,455093,216431,2069),(2,952691,910583,455093,36887,10343),
       (5,972431,910583,811493,103421,2027),(2,910583,233267,103511,82781,82763),(2,972431,910583,455291,20261,18443),(2,951557,512579,405221,41381,18443),
       (5,811493,810443,476111,237821,2027),(5,972431,951557,476111,82781,4139),(5,952691,405221,233267,82763,20261),(5,951557,811493,405221,233267,2069),
       (2,951557,233267,165527,111431,36887),(5,972431,951557,381077,103511,4139),(5,972431,811493,232853,89189,9221),(2,910583,233267,216431,89189,36887),
       (2,910583,455291,111431,89189,36887),(2,951557,910583,381077,89189,5171),(2,951557,910583,455291,381077,1013),(2,952691,910583,455093,381077,1013),
       (13,952691,910583,381077,89189,5171),(29,972431,476111,216431,82763,18443),(7,910583,442271,106031,86573,41381),(5,972431,381077,216431,103421,18443)]
      (by decide +kernel)
  have b20 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 306069652829332878012377003 ≤ p ∧ p < 321076030304355330905921387 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _
      [(2,952691,381077,233267,89189,20261),(2,972431,455093,165527,103421,20261),(5,952691,951557,810443,82781,2531),(5,951557,237821,222863,165527,18443),
       (2,951557,810443,442271,222863,2027),(2,952691,810443,455093,216431,2027),(2,952691,237821,222863,82763,36887),(5,951557,512579,103511,82781,36887),
       (5,952691,455291,232853,41381,36887),(2,910583,222863,106031,86573,82763),(2,910583,237821,233267,82763,36887),(5,910583,442271,232853,89189,18443),
       (5,951557,381077,111431,103511,36887),(11,952691,512579,165527,103511,18443),(2,952691,811493,222863,216431,4139),(19,972431,455093,106031,89189,36887),
       (2,972431,910583,106031,89189,18443),(5,951557,476111,442271,381077,2027),(5,811493,810443,512579,455291,1013),(2,972431,910583,512579,82781,4139),
       (2,972431,910583,455093,381077,1013),(5,951557,910583,381077,233267,2027),(5,972431,442271,237821,82781,18443),(2,972431,442271,106031,82763,41381),
       (5,972431,952691,442271,41381,9221),(5,951557,476111,216431,86573,18443),(11,951557,810443,476111,103421,4139),(5,952691,951557,810443,41381,5171),
       (2,910583,810443,237821,216431,4139),(5,951557,455093,237821,82781,18443),(5,951557,810443,476111,455291,941),(13,951557,442271,405221,222863,4139),
       (2,952691,222863,103421,86573,82781),(5,910583,405221,381077,216431,5171),(7,952691,455291,405221,86573,10343),(5,972431,951557,111431,82781,18443),
       (5,972431,810443,442271,222863,2027),(5,972431,455093,222863,86573,18443),(5,952691,910583,165527,106031,10343),(2,972431,952691,811493,82763,2531),
       (7,910583,455291,106031,86573,41381),(2,972431,476111,222863,41381,36887),(5,952691,405221,381077,103511,10343),(13,972431,512579,165527,103511,18443),
       (2,972431,811493,222863,216431,4139),(2,951557,455291,381077,103511,9221),(2,952691,476111,455291,82763,9221),(5,972431,811493,455093,106031,4139),
       (2,972431,811493,442271,222863,2027),(2,972431,381077,222863,103511,18443),(2,972431,442271,222863,89189,18443),(7,952691,811493,455291,442271,1013),
       (2,972431,951557,381077,216431,2069),(5,951557,512579,106031,82781,36887),(5,910583,233267,232853,86573,36887),(7,952691,512579,106031,82763,36887),
       (2,910583,455093,111431,82781,41381),(2,952691,381077,111431,106031,36887),(2,910583,810443,455093,233267,2027),(2,910583,811493,455291,233267,2027),
       (5,910583,442271,405221,106031,9221),(2,910583,811493,103511,103421,20261),(2,972431,232853,165527,103421,41381),(2,951557,910583,216431,82763,10343)]
      (by decide +kernel)
  have b21 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 321076030304355330905921387 ≤ p ∧ p < 330609921931832956808334263 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _
      [(2,952691,237821,103421,82781,82763),(11,972431,910583,405221,86573,5171),(2,972431,810443,455291,86573,5171),(2,972431,455093,237821,165527,9221),
       (2,972431,811493,237821,82781,10343),(5,972431,951557,455093,41381,9221),(5,972431,952691,405221,82781,5171),(11,972431,455093,106031,82763,41381),
       (7,972431,910583,237821,41381,18443),(2,972431,810443,476111,455291,941),(11,910583,476111,103511,86573,41381),(5,910583,442271,233267,165527,10343),
       (7,952691,442271,103511,89189,41381),(2,952691,810443,232853,216431,4139),(5,910583,232853,106031,86573,82763),(17,951557,237821,233267,82763,36887),
       (2,952691,810443,381077,216431,2531),(2,952691,951557,811493,86573,2531),(2,952691,951557,222863,86573,9221),(5,951557,455291,233267,86573,18443),
       (5,972431,476111,442271,381077,2069),(2,910583,455291,455093,165527,5171),(2,972431,952691,811493,106031,2027),(2,951557,455291,222863,82781,20261),
       (5,910583,810443,455093,233267,2069),(2,952691,910583,810443,111431,2069),(2,952691,810443,455291,222863,2069),(5,952691,810443,512579,405221,1013),
       (2,972431,951557,512579,82763,4139),(2,972431,512579,381077,165527,5171),(11,972431,455291,381077,232853,4139),(2,951557,476111,455291,381077,2069),
       (5,952691,455291,381077,237821,4139),(2,952691,405221,233267,89189,20261),(2,952691,442271,405221,103421,9221),(5,972431,910583,381077,233267,2069),
       (2,952691,951557,381077,232853,2027),(7,952691,810443,222863,103421,9221),(2,972431,455093,103511,86573,41381),(5,910583,455093,442271,86573,10343),
       (2,910583,512579,455291,381077,2027),(2,910583,811493,106031,103421,20261),(13,910583,811493,216431,111431,9221),(5,951557,810443,476111,86573,5171),
       (2,952691,910583,455291,442271,941),(11,952691,232853,216431,82763,41381),(2,972431,237821,232853,82781,36887),(7,951557,455093,237821,86573,18443),
       (2,972431,951557,232853,41381,18443),(2,951557,233267,103421,86573,82763),(7,972431,232853,106031,82781,82763),(2,951557,476111,237821,82781,18443),
       (2,972431,810443,442271,232853,2027),(2,972431,810443,233267,86573,10343),(2,952691,476111,405221,216431,4139),(11,972431,222863,106031,86573,82781),
       (2,951557,811493,476111,442271,1013),(5,972431,952691,106031,82781,20261),(2,972431,512579,442271,36887,20261),(11,952691,811493,476111,86573,5171),
       (7,952691,442271,216431,89189,20261),(2,972431,952691,810443,233267,941),(2,972431,476111,233267,165527,9221),(2,972431,455093,381077,106031,9221)]
      (by decide +kernel)
  have b22 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 330609921931832956808334263 ≤ p ∧ p < 346110551415177683805256583 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _
      [(5,951557,455291,455093,41381,20261),(7,910583,455291,237821,82763,20261),(13,910583,476111,222863,165527,10343),(5,972431,165527,111431,103421,89189),
       (2,972431,910583,810443,111431,2069),(5,952691,910583,222863,82763,10343),(2,951557,232853,222863,165527,20261),(2,951557,810443,455093,232853,2027),
       (2,951557,810443,232853,89189,10343),(7,952691,455291,103511,89189,41381),(2,951557,512579,111431,82763,36887),(2,952691,910583,811493,232853,1013),
       (5,951557,811493,476111,222863,2027),(2,952691,910583,512579,20261,18443),(2,952691,811493,476111,222863,2027),(2,952691,512579,442271,381077,2027),
       (2,910583,405221,106031,103421,41381),(2,952691,811493,405221,103421,5171),(5,910583,405221,106031,103511,41381),(29,972431,811493,111431,103421,18443),
       (2,952691,951557,442271,165527,2531),(5,952691,951557,216431,82781,10343),(5,972431,952691,442271,405221,1013),(2,972431,442271,233267,82763,20261),
       (5,952691,910583,442271,216431,2027),(2,952691,512579,216431,86573,18443),(2,951557,910583,455093,82781,5171),(2,910583,455093,442271,222863,4139),
       (5,910583,455291,442271,222863,4139),(5,972431,910583,810443,232853,1013),(2,951557,455291,405221,381077,2531),(7,952691,455093,232853,82781,20261),
       (2,951557,455291,216431,89189,20261),(2,952691,810443,455291,237821,2027),(2,910583,232853,103511,89189,86573),(2,910583,512579,106031,82763,41381),
       (2,972431,910583,811493,232853,1013),(5,952691,405221,381077,111431,10343),(13,952691,455291,222863,86573,20261),(2,972431,910583,232853,89189,9221),
       (2,972431,512579,111431,82781,36887),(5,952691,811493,455291,237821,2027),(5,952691,381077,222863,103511,20261),(2,972431,811493,476111,222863,2027),
       (5,972431,237821,103421,86573,82781),(5,952691,951557,442271,103421,4139),(5,952691,442271,381077,103421,10343),(2,910583,442271,381077,216431,5171),
       (2,952691,951557,442271,103511,4139),(2,952691,455291,442271,86573,10343),(5,951557,232853,216431,86573,41381),(2,910583,811493,237821,106031,9221),
       (5,952691,455291,405221,106031,9221),(11,952691,237821,106031,86573,82763),(5,952691,233267,216431,86573,41381),(5,972431,910583,455093,103421,4139),
       (5,951557,910583,232853,165527,5171),(5,951557,455093,237821,82763,20261),(5,910583,810443,476111,237821,2069),(2,952691,910583,232853,165527,5171),
       (2,910583,476111,237821,82781,20261),(7,952691,237821,222863,82763,41381),(5,972431,811493,455093,232853,2069),(2,972431,810443,476111,222863,2069)]
      (by decide +kernel)
  have b23 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 346110551415177683805256583 ≤ p ∧ p < 360519666750659302318206563 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _
      [(5,951557,910583,233267,82781,10343),(11,910583,476111,111431,86573,41381),(7,972431,910583,111431,86573,20261),(2,951557,442271,111431,89189,41381),
       (5,972431,811493,237821,222863,4139),(2,972431,951557,811493,111431,2069),(2,972431,810443,455291,233267,2069),(2,952691,910583,216431,89189,10343),
       (2,972431,233267,103421,89189,82781),(5,972431,222863,103511,89189,86573),(2,952691,810443,476111,232853,2027),(11,910583,512579,232853,86573,18443),
       (2,910583,381077,232853,106031,20261),(5,952691,951557,405221,233267,2027),(5,952691,222863,106031,89189,86573),(2,910583,512579,233267,86573,18443),
       (2,952691,811493,512579,216431,2027),(2,952691,512579,233267,41381,36887),(5,952691,233267,106031,89189,82781),(2,972431,810443,405221,216431,2531),
       (2,972431,405221,232853,103421,18443),(5,972431,951557,512579,89189,4139),(13,972431,810443,232853,103511,9221),(5,951557,910583,106031,103421,18443),
       (7,951557,455291,106031,103421,36887),(5,952691,405221,237821,103511,18443),(2,972431,952691,512579,89189,4139),(5,972431,811493,106031,103511,20261),
       (2,972431,455291,232853,165527,10343),(5,972431,455093,237821,82781,20261),(2,951557,910583,455093,86573,5171),(2,972431,237821,222863,82781,41381),
       (2,952691,951557,455093,82781,5171),(17,951557,910583,455291,216431,2069),(11,972431,476111,455291,405221,2069),(2,972431,910583,455093,216431,2027),
       (5,952691,455093,442271,89189,10343),(2,952691,237821,232853,165527,20261),(5,910583,476111,455291,442271,2027),(5,952691,951557,232853,41381,20261),
       (5,972431,810443,381077,232853,2531),(5,910583,811493,233267,111431,9221),(7,972431,512579,232853,41381,36887),(2,952691,951557,476111,405221,1013),
       (5,910583,381077,237821,232853,9221),(2,951557,216431,111431,89189,86573),(2,951557,476111,233267,82781,20261),(2,951557,811493,512579,476111,941),
       (2,951557,442271,233267,89189,20261),(2,952691,455093,233267,86573,20261),(5,952691,381077,237821,111431,18443),(2,952691,381077,233267,103421,20261),
       (2,952691,476111,405221,233267,4139),(7,952691,233267,103511,89189,86573),(5,910583,237821,111431,89189,82763),(5,951557,910583,455093,222863,2027),
       (5,951557,512579,222863,89189,18443),(13,951557,512579,111431,89189,36887),(2,951557,455291,216431,103511,18443),(5,951557,405221,232853,216431,9221),
       (13,972431,810443,232853,106031,9221),(7,951557,442271,381077,216431,5171),(5,952691,405221,216431,106031,20261),(7,910583,455291,405221,103421,10343)]
      (by decide +kernel)
  have b24 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 360519666750659302318206563 ≤ p ∧ p < 376423902721396314363545999 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _
      [(2,972431,951557,455093,82781,5171),(11,972431,952691,455093,41381,10343),(2,951557,811493,111431,103511,20261),(2,972431,455093,442271,222863,4139),
       (2,951557,512579,216431,165527,10343),(5,910583,233267,222863,103511,36887),(5,972431,381077,232853,103421,20261),(2,972431,951557,512579,36887,10343),
       (2,972431,951557,405221,233267,2069),(7,952691,951557,455093,106031,4139),(5,952691,476111,111431,86573,41381),(2,972431,512579,442271,405221,2027),
       (2,972431,512579,455093,86573,9221),(2,952691,910583,442271,232853,2027),(2,972431,233267,103421,89189,86573),(5,972431,455291,233267,86573,20261),
       (7,972431,476111,106031,89189,41381),(2,952691,910583,233267,86573,10343),(5,972431,442271,233267,89189,20261),(5,972431,952691,910583,106031,2027),
       (2,951557,810443,512579,111431,4139),(2,910583,810443,512579,233267,2069),(11,952691,233267,222863,89189,41381),(5,952691,232853,216431,103421,36887),
       (2,951557,476111,106031,103511,36887),(2,910583,455093,103511,103421,41381),(5,972431,810443,111431,103421,20261),(2,910583,811493,232853,103421,10343),
       (2,951557,910583,222863,103421,9221),(2,910583,811493,233267,103511,10343),(2,972431,237821,222863,86573,41381),(11,951557,455291,442271,232853,4139),
       (7,972431,476111,405221,237821,4139),(2,952691,810443,405221,233267,2531),(5,952691,951557,476111,41381,10343),(5,972431,476111,111431,86573,41381),
       (5,972431,512579,442271,405221,2069),(2,951557,811493,111431,106031,20261),(7,952691,951557,442271,222863,2069),(5,952691,951557,455291,442271,1013),
       (2,951557,476111,455291,442271,2027),(2,972431,910583,233267,86573,10343),(2,952691,405221,233267,111431,18443),(2,952691,910583,442271,233267,2069),
       (11,951557,237821,106031,89189,86573),(2,972431,232853,106031,89189,86573),(5,952691,381077,237821,232853,9221),(13,910583,810443,512579,237821,2069),
       (2,972431,810443,512579,222863,2069),(2,972431,810443,512579,89189,5171),(2,972431,951557,111431,89189,20261),(11,952691,951557,910583,89189,2531),
       (5,972431,811493,512579,89189,5171),(2,910583,381077,233267,222863,10343),(13,952691,512579,232853,89189,18443),(2,972431,232853,216431,103511,36887),
       (2,952691,216431,106031,103421,82763),(2,972431,381077,165527,82763,36887),(2,910583,810443,476111,103421,5171),(2,951557,910583,103511,103421,20261),
       (2,952691,222863,103511,103421,82763),(17,910583,811493,476111,103421,5171),(5,951557,811493,455291,103511,5171),(2,972431,910583,111431,103421,18443)]
      (by decide +kernel)
  have b25 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 376423902721396314363545999 ≤ p ∧ p < 393806200064490412069555967 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _
      [(7,972431,810443,405221,232853,2531),(5,952691,455291,455093,103511,9221),(13,910583,405221,237821,232853,9221),(5,951557,455291,442271,237821,4139),
       (2,972431,810443,111431,106031,20261),(2,972431,951557,455093,442271,1013),(2,951557,476111,455093,442271,2069),(5,952691,810443,237821,111431,9221),
       (5,972431,512579,442271,165527,5171),(5,972431,952691,476111,82763,5171),(2,952691,232853,222863,103511,36887),(2,951557,233267,222863,103511,36887),
       (5,952691,381077,232853,216431,10343),(11,952691,951557,381077,106031,5171),(2,910583,512579,476111,82781,10343),(2,952691,951557,455291,455093,1013),
       (5,951557,455291,455093,233267,4139),(5,910583,512579,455291,216431,4139),(5,951557,910583,455291,233267,2069),(5,952691,910583,512579,455093,941),
       (5,951557,442271,237821,103511,18443),(5,952691,442271,216431,103421,20261),(5,972431,810443,442271,106031,5171),(19,952691,381077,233267,111431,20261),
       (2,972431,442271,222863,216431,9221),(5,972431,476111,216431,103511,18443),(2,972431,810443,455093,103511,5171),(2,951557,810443,442271,222863,2531),
       (2,951557,455291,232853,103421,18443),(5,951557,810443,455093,106031,5171),(2,951557,455093,405221,106031,10343),(7,952691,810443,222863,216431,5171),
       (2,910583,810443,381077,165527,4139),(13,952691,455093,405221,106031,10343),(2,951557,455093,233267,103421,18443),(5,951557,910583,106031,103511,20261),
       (2,910583,222863,216431,106031,41381),(5,952691,951557,811493,103511,2531),(5,952691,222863,106031,103421,82781),(2,910583,455291,216431,106031,20261),
       (11,972431,512579,405221,103511,9221),(5,972431,222863,216431,111431,36887),(2,952691,512579,103511,103421,36887),(2,910583,811493,476111,106031,5171),
       (5,952691,951557,237821,216431,4139),(5,972431,381077,232853,216431,10343),(5,952691,951557,442271,233267,2069),(7,910583,455291,455093,405221,2531),
       (2,910583,455093,381077,237821,5171),(5,910583,455291,381077,237821,5171),(2,972431,951557,455291,111431,4139),(7,972431,810443,512579,232853,2069),
       (5,972431,512579,232853,82763,20261),(5,951557,476111,237821,89189,20261),(5,952691,810443,512579,237821,2069),(5,972431,442271,216431,103421,20261),
       (5,951557,811493,165527,82763,18443),(5,972431,442271,106031,103421,41381),(5,972431,811493,512579,233267,2069),(5,951557,232853,103511,103421,82781),
       (11,952691,232853,103511,103421,82763),(2,951557,811493,476111,103421,5171),(2,951557,233267,103511,103421,82781),(11,910583,811493,442271,237821,2531)]
      (by decide +kernel)
  have b26 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 393806200064490412069555967 ≤ p ∧ p < 422320545855701441968344539 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _
      [(5,972431,455093,233267,103421,18443),(2,972431,952691,111431,103421,18443),(2,910583,233267,216431,103511,41381),(5,951557,910583,405221,222863,2531),
       (13,952691,910583,810443,111431,2531),(13,910583,810443,233267,222863,5171),(5,951557,910583,222863,111431,9221),(2,910583,222863,106031,103511,89189),
       (5,952691,512579,476111,82763,10343),(11,952691,951557,381077,111431,5171),(2,951557,476111,455291,233267,4139),(5,910583,405221,165527,89189,36887),
       (7,952691,222863,106031,103421,86573),(2,972431,237821,222863,106031,36887),(2,910583,216431,111431,106031,86573),(2,952691,405221,233267,216431,10343),
       (2,952691,222863,216431,106031,41381),(2,952691,951557,233267,103421,9221),(11,951557,233267,106031,103511,82781),(2,910583,233267,216431,106031,41381),
       (2,952691,455291,237821,106031,18443),(5,952691,476111,455093,106031,9221),(5,952691,455093,233267,216431,9221),(5,952691,442271,233267,111431,18443),
       (5,910583,810443,512579,103511,5171),(5,951557,405221,232853,111431,20261),(2,972431,910583,222863,111431,9221),(7,972431,455291,222863,111431,18443),
       (7,910583,233267,103511,103421,89189),(7,972431,951557,237821,222863,4139),(2,972431,512579,455291,86573,10343),(5,952691,951557,233267,232853,4139),
       (2,910583,810443,165527,82763,20261),(13,910583,811493,165527,82763,20261),(5,951557,810443,237821,216431,5171),(2,972431,232853,106031,103421,82781),
       (5,951557,237821,106031,103511,82763),(5,972431,232853,106031,103511,82781),(7,910583,237821,106031,103511,86573),(5,972431,810443,442271,233267,2531),
       (2,972431,442271,232853,111431,18443),(11,951557,442271,233267,103511,20261),(2,952691,442271,216431,111431,20261),(2,952691,476111,216431,103511,20261),
       (5,972431,455093,233267,216431,9221),(5,910583,455291,405221,237821,5171),(5,910583,455291,237821,103511,20261),(2,910583,512579,232853,103511,18443),
       (2,910583,233267,222863,216431,20261),(2,910583,237821,233267,222863,18443),(2,952691,455093,233267,111431,18443),(5,951557,512579,381077,216431,5171),
       (5,972431,952691,381077,232853,2531),(5,952691,951557,237821,233267,4139),(2,910583,455291,222863,111431,20261),(7,910583,512579,455093,237821,4139),
       (5,972431,476111,216431,103421,20261),(5,972431,442271,232853,103511,20261),(5,952691,910583,442271,216431,2531),(5,910583,810443,89189,86573,36887),
       (2,952691,811493,810443,165527,2027),(11,910583,476111,442271,106031,10343),(2,952691,455093,442271,106031,10343),(2,910583,476111,455291,103421,10343)]
      (by decide +kernel)
  have b27 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 422320545855701441968344539 ≤ p ∧ p < 442886870118841674897903839 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _
      [(2,952691,512579,442271,106031,9221),(5,951557,811493,455093,237821,2531),(2,910583,476111,232853,103421,20261),(11,952691,232853,111431,103421,82763),
       (2,951557,811493,455291,237821,2531),(5,951557,455093,237821,222863,9221),(2,972431,810443,455093,233267,2531),(5,972431,952691,810443,111431,2531),
       (2,972431,952691,405221,222863,2531),(5,952691,810443,476111,111431,5171),(2,952691,476111,405221,222863,5171),(5,951557,811493,476111,111431,5171),
       (2,910583,476111,216431,111431,20261),(5,952691,455093,216431,111431,20261),(2,972431,455291,232853,111431,18443),(5,972431,810443,233267,111431,10343),
       (2,952691,455291,216431,111431,20261),(2,952691,233267,111431,103421,82763),(2,972431,455291,222863,106031,20261),(5,910583,811493,237821,233267,5171),
       (2,972431,512579,381077,216431,5171),(5,952691,811493,405221,36887,18443),(5,910583,512579,222863,111431,18443),(5,951557,512579,381077,111431,10343),
       (5,972431,237821,216431,103511,41381),(2,952691,512579,476111,89189,10343),(7,972431,442271,222863,216431,10343),(5,952691,476111,442271,103511,10343),
       (2,972431,811493,89189,82781,36887),(5,910583,811493,381077,82781,9221),(5,972431,233267,106031,103421,86573),(5,951557,455093,405221,237821,5171),
       (2,951557,237821,111431,103421,82763),(2,972431,455093,405221,232853,5171),(11,972431,455093,232853,103421,20261),(5,951557,237821,103511,103421,89189),
       (2,972431,455093,232853,103511,20261),(5,972431,810443,476111,111431,5171),(29,910583,237821,111431,103511,86573),(5,972431,811493,455291,237821,2531),
       (23,952691,910583,216431,111431,10343),(2,951557,232853,222863,216431,20261),(2,951557,811493,476111,232853,2531),(2,952691,455093,232853,106031,20261),
       (5,951557,222863,111431,106031,86573),(23,951557,512579,222863,216431,9221),(2,951557,512579,455093,106031,9221),(2,952691,222863,111431,106031,86573),
       (7,910583,455291,232853,111431,20261),(5,952691,512579,455093,237821,4139),(5,952691,405221,165527,82763,41381),(2,972431,952691,512579,222863,2069),
       (5,972431,512579,476111,455291,2027),(11,972431,811493,405221,165527,4139),(2,952691,811493,82781,82763,41381),(2,951557,810443,381077,36887,20261),
       (5,952691,442271,233267,216431,10343),(5,951557,476111,455291,103421,10343),(5,951557,455093,442271,111431,10343),(2,972431,237821,111431,103511,82763),
       (2,910583,455291,442271,232853,5171),(17,910583,476111,442271,111431,10343),(2,910583,237821,232853,216431,20261),(7,972431,951557,405221,233267,2531)]
      (by decide +kernel)
  have b28 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 442886870118841674897903839 ≤ p ∧ p < 478917606662400316679599907 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _
      [(13,951557,476111,405221,233267,5171),(5,972431,455291,232853,106031,20261),(5,952691,476111,232853,103511,20261),(2,951557,910583,233267,106031,10343),
       (2,952691,512579,442271,111431,9221),(2,972431,811493,82781,82763,41381),(2,972431,910583,82781,82763,36887),(5,951557,512579,476111,381077,2531),
       (2,952691,512579,381077,233267,5171),(5,952691,476111,442271,216431,5171),(2,952691,811493,381077,82763,9221),(5,952691,237821,232853,103421,41381),
       (5,951557,910583,232853,216431,5171),(5,972431,952691,405221,237821,2531),(5,972431,405221,237821,233267,10343),(2,952691,951557,222863,216431,5171),
       (5,972431,237821,111431,106031,82781),(5,972431,476111,237821,222863,9221),(2,972431,381077,89189,82781,82763),(2,952691,455291,455093,222863,5171),
       (5,910583,811493,512579,237821,2531),(5,951557,910583,165527,86573,18443),(5,952691,951557,165527,41381,36887),(5,972431,237821,232853,103421,41381),
       (2,952691,951557,237821,103421,10343),(5,951557,910583,237821,216431,5171),(5,951557,455291,442271,232853,5171),(5,951557,476111,455093,216431,5171),
       (2,972431,910583,232853,216431,5171),(5,972431,237821,216431,111431,41381),(2,952691,455291,442271,232853,5171),(5,972431,952691,222863,216431,5171),
       (5,972431,910583,442271,233267,2531),(7,951557,455291,232853,222863,10343),(5,910583,237821,233267,111431,41381),(2,952691,512579,111431,103511,41381),
       (5,952691,811493,512579,232853,2531),(2,972431,512579,476111,237821,4139),(2,910583,442271,381077,82763,18443),(5,910583,455291,165527,82781,41381),
       (7,972431,455093,237821,216431,10343),(5,972431,951557,237821,103511,10343),(2,910583,810443,89189,86573,41381),(5,910583,405221,89189,86573,82781),
       (2,972431,952691,237821,103511,10343),(5,972431,476111,455291,216431,5171),(2,910583,381077,222863,82763,36887),(5,972431,952691,442271,111431,5171),
       (5,972431,952691,476111,103511,5171),(2,972431,952691,232853,106031,10343),(5,951557,910583,237821,111431,10343),(2,972431,951557,455291,222863,2531),
       (2,951557,910583,512579,103511,5171),(2,972431,512579,111431,103511,41381),(2,952691,512579,455093,103511,10343),(2,951557,512579,237821,222863,9221),
       (2,951557,512579,233267,103421,20261),(2,951557,810443,405221,82763,9221),(5,952691,233267,232853,111431,41381),(13,952691,810443,405221,82763,9221),
       (2,952691,442271,165527,82763,41381),(2,910583,810443,106031,82781,36887),(7,972431,512579,233267,111431,18443),(2,952691,811493,810443,36887,10343)]
      (by decide +kernel)
  have b29 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 478917606662400316679599907 ≤ p ∧ p < 528233718560414784928121039 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _
      [(2,952691,811493,455291,36887,18443),(7,952691,512579,442271,216431,5171),(2,952691,405221,381077,89189,18443),(5,951557,237821,232853,111431,41381),
       (5,951557,512579,237821,103421,20261),(2,972431,512579,216431,111431,20261),(2,910583,810443,442271,36887,20261),(2,952691,810443,103511,82781,36887),
       (7,910583,811493,103511,86573,36887),(13,972431,811493,455093,36887,18443),(11,952691,442271,381077,41381,36887),(13,972431,810443,455291,165527,4139),
       (7,910583,442271,165527,89189,41381),(2,951557,381077,222863,82781,36887),(2,951557,512579,442271,111431,10343),(5,972431,811493,103421,82763,36887),
       (2,951557,810443,476111,36887,18443),(5,951557,811493,106031,82763,36887),(5,910583,810443,222863,82763,18443),(2,910583,405221,222863,82763,36887),
       (2,910583,811493,222863,82763,18443),(2,972431,810443,381077,41381,20261),(2,972431,476111,442271,237821,5171),(11,952691,455093,381077,82763,18443),
       (17,952691,455291,381077,165527,9221),(5,952691,455291,381077,82781,18443),(5,910583,811493,442271,381077,2027),(2,972431,951557,455093,237821,2531),
       (2,972431,951557,512579,103511,5171),(2,972431,952691,512579,103421,5171),(19,910583,405221,381077,89189,20261),(5,952691,951557,476111,232853,2531),
       (5,910583,405221,216431,86573,36887),(11,972431,442271,86573,82781,82763),(5,910583,811493,216431,86573,18443),(2,972431,811493,476111,36887,18443),
       (2,951557,442271,165527,89189,41381),(2,910583,381077,216431,82781,41381),(5,811493,810443,512579,41381,18443),(5,910583,442271,89189,86573,82763),
       (2,910583,442271,89189,86573,82781),(7,972431,952691,811493,165527,2069),(5,910583,237821,111431,103511,103421),(2,972431,222863,111431,103511,103421),
       (5,910583,810443,512579,165527,4139),(2,972431,476111,455291,237821,5171),(2,951557,222863,111431,106031,103511),(2,952691,222863,111431,106031,103421),
       (5,910583,811493,455291,381077,2027),(5,972431,810443,103421,86573,36887),(2,972431,810443,216431,41381,36887),(5,972431,811493,442271,36887,20261),
       (2,910583,810443,232853,82763,18443),(7,951557,910583,810443,20261,18443),(5,951557,811493,111431,82763,36887),(5,952691,405221,222863,82781,36887),
       (2,910583,810443,216431,89189,18443),(5,972431,442271,165527,89189,41381),(2,910583,810443,233267,41381,36887),(7,952691,811493,103511,89189,36887),
       (5,972431,381077,232853,82763,36887),(2,972431,512579,165527,86573,36887),(5,972431,381077,216431,89189,36887),(11,952691,811493,381077,216431,4139)]
      (by decide +kernel)
  have b30 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 528233718560414784928121039 ≤ p ∧ p < 577139511951998111703747779 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _
      [(11,952691,442271,381077,89189,18443),(2,972431,222863,111431,106031,103421),(5,952691,910583,89189,82763,41381),(7,972431,512579,476111,216431,5171),
       (2,951557,442271,165527,103511,36887),(2,951557,811493,216431,86573,18443),(2,910583,810443,405221,216431,4139),(2,951557,455291,405221,165527,9221),
       (2,951557,910583,405221,41381,18443),(2,951557,810443,455291,82781,9221),(5,952691,455291,405221,82781,18443),(5,952691,811493,165527,103511,20261),
       (5,972431,811493,222863,41381,36887),(5,952691,910583,455291,36887,18443),(2,972431,810443,381077,216431,4139),(2,910583,810443,222863,89189,18443),
       (5,972431,405221,381077,89189,20261),(2,952691,233267,165527,89189,82763),(2,972431,951557,512579,111431,5171),(2,951557,405221,165527,103511,41381),
       (11,972431,512579,476111,455291,2531),(5,972431,811493,405221,165527,5171),(5,910583,455291,216431,165527,18443),(5,952691,910583,103511,82763,36887),
       (17,952691,455291,165527,103511,36887),(2,910583,405221,232853,86573,36887),(2,952691,810443,232853,82763,18443),(5,952691,810443,232853,41381,36887),
       (5,972431,381077,216431,82763,41381),(2,952691,810443,222863,86573,18443),(17,972431,810443,442271,381077,2069),(2,972431,810443,106031,89189,36887),
       (2,951557,811493,233267,41381,36887),(5,952691,811493,476111,36887,20261),(7,972431,811493,106031,89189,36887),(2,951557,237821,165527,89189,82763),
       (2,952691,237821,165527,89189,82781),(2,951557,381077,103511,89189,82763),(2,910583,381077,111431,86573,82781),(5,910583,381077,233267,82763,41381),
       (2,972431,910583,811493,381077,1013),(13,972431,442271,165527,106031,36887),(2,972431,910583,165527,103421,18443),(5,972431,405221,232853,82763,36887),
       (2,910583,232853,216431,165527,36887),(5,951557,476111,405221,82763,18443),(2,951557,811493,216431,82763,20261),(5,952691,810443,216431,82781,20261),
       (2,952691,810443,476111,41381,18443),(2,910583,811493,237821,86573,18443),(5,952691,951557,811493,36887,10343),(7,952691,811493,106031,82763,41381),
       (2,952691,811493,106031,82781,41381),(7,951557,811493,442271,89189,9221),(13,952691,811493,476111,41381,18443),(2,972431,952691,381077,86573,9221),
       (2,811493,810443,512579,405221,2069),(5,951557,810443,381077,233267,4139),(2,951557,405221,103511,86573,82763),(2,951557,442271,222863,165527,18443),
       (5,951557,910583,103511,86573,36887),(2,972431,910583,405221,86573,9221),(5,951557,810443,233267,86573,18443),(2,910583,811493,455291,82763,10343)]
      (by decide +kernel)
  have b31 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 577139511951998111703747779 ≤ p ∧ p < 617696612972803019867767547 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _
      [(2,811493,810443,512579,82763,10343),(2,972431,910583,381077,82763,10343),(2,972431,952691,910583,165527,2069),(17,972431,811493,111431,89189,36887),
       (2,972431,951557,810443,381077,1013),(5,952691,512579,86573,82781,82763),(5,951557,811493,381077,237821,4139),(11,952691,951557,89189,86573,41381),
       (5,952691,455093,381077,86573,20261),(5,952691,476111,89189,86573,82763),(2,910583,810443,442271,86573,10343),(2,952691,442271,405221,165527,10343),
       (5,910583,442271,237821,82781,36887),(2,972431,811493,442271,41381,20261),(2,910583,455093,165527,103421,41381),(2,951557,810443,103511,89189,41381),
       (2,952691,405221,222863,82781,41381),(5,952691,405221,111431,82781,82763),(2,952691,455093,222863,165527,18443),(7,952691,811493,455093,41381,20261),
       (5,952691,455093,222863,82781,36887),(2,951557,810443,232853,89189,18443),(7,972431,810443,381077,237821,4139),(5,972431,951557,405221,381077,2069),
       (7,952691,811493,810443,232853,2027),(2,910583,512579,89189,86573,82781),(2,910583,476111,381077,89189,20261),(2,972431,910583,442271,41381,18443),
       (5,951557,442271,232853,165527,18443),(13,951557,216431,165527,106031,82781),(2,910583,216431,165527,106031,86573),(5,951557,810443,455093,165527,5171),
       (2,910583,232853,165527,103421,82781),(5,910583,405221,237821,82781,41381),(13,951557,811493,455093,82781,10343),(5,951557,910583,455291,82763,9221),
       (2,951557,910583,455291,82781,9221),(2,972431,405221,103511,89189,82781),(2,910583,216431,165527,103511,89189),(2,910583,476111,455291,41381,36887),
       (11,910583,455093,381077,103511,18443),(23,952691,811493,232853,82781,20261),(5,910583,512579,405221,86573,18443),(5,952691,512579,405221,41381,36887),
       (5,910583,512579,165527,106031,36887),(2,972431,811493,232853,89189,18443),(5,951557,910583,106031,89189,36887),(5,952691,810443,381077,111431,9221),
       (5,952691,405221,381077,111431,18443),(5,952691,811493,512579,41381,18443),(13,972431,455093,381077,89189,20261),(2,951557,810443,405221,106031,9221),
       (2,952691,442271,237821,82763,36887),(5,952691,951557,442271,82763,9221),(2,952691,455291,442271,86573,18443),(5,972431,455093,405221,165527,10343),
       (2,951557,455093,103511,82781,82763),(5,972431,811493,455093,165527,5171),(5,910583,381077,103511,103421,82763),(5,972431,455291,455093,165527,9221),
       (2,952691,910583,103511,82763,41381),(19,972431,811493,455291,82781,10343),(2,951557,405221,381077,103421,20261),(5,972431,811493,810443,237821,2027)]
      (by decide +kernel)
  have b32 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 617696612972803019867767547 ≤ p ∧ p < 653564453282797089177492599 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _
      [(2,952691,455291,216431,89189,36887),(2,972431,910583,106031,89189,36887),(13,910583,455093,222863,165527,20261),(5,910583,810443,455291,222863,4139),
       (7,951557,910583,455093,381077,2069),(2,951557,512579,381077,82763,20261),(11,910583,811493,442271,103511,9221),(5,951557,381077,111431,89189,86573),
       (2,952691,476111,216431,86573,36887),(2,910583,810443,222863,103421,18443),(5,972431,405221,232853,82781,41381),(7,910583,405221,237821,86573,41381),
       (2,951557,455093,237821,165527,18443),(5,951557,222863,165527,103511,86573),(5,972431,476111,405221,82763,20261),(11,951557,910583,810443,442271,1013),
       (2,972431,811493,810443,237821,2069),(2,972431,952691,405221,41381,20261),(2,951557,476111,455093,82781,18443),(5,952691,455093,237821,82763,36887),
       (5,972431,222863,165527,106031,82763),(2,951557,811493,455291,86573,10343),(2,952691,910583,810443,476111,941),(5,910583,810443,476111,442271,2027),
       (2,972431,952691,222863,41381,36887),(2,910583,442271,106031,89189,82763),(5,952691,910583,811493,216431,2069),(5,910583,455291,381077,216431,9221),
       (2,910583,442271,381077,111431,18443),(5,952691,512579,165527,106031,36887),(2,951557,455093,222863,89189,36887),(5,952691,951557,381077,222863,4139),
       (7,972431,442271,103421,86573,82763),(2,972431,442271,103421,86573,82781),(2,972431,952691,216431,86573,18443),(5,952691,442271,106031,86573,82781),
       (2,972431,951557,810443,82763,5171),(5,972431,951557,405221,82763,10343),(2,951557,237821,165527,103511,82781),(5,951557,455291,216431,82763,41381),
       (11,972431,951557,165527,103511,20261),(5,972431,455093,165527,106031,41381),(5,972431,951557,455291,82763,9221),(2,952691,455291,103511,86573,82763),
       (7,972431,952691,811493,41381,10343),(2,972431,910583,381077,103421,9221),(5,972431,952691,910583,36887,10343),(5,910583,442271,103511,89189,86573),
       (5,951557,476111,405221,86573,20261),(2,972431,811493,455291,442271,2027),(2,951557,405221,381077,237821,9221),(2,951557,381077,232853,103511,36887),
       (2,952691,405221,233267,86573,41381),(2,952691,512579,216431,82781,36887),(2,910583,455093,232853,165527,20261),(5,910583,232853,165527,111431,82781),
       (5,952691,222863,165527,111431,82763),(2,910583,810443,476111,89189,10343),(7,952691,222863,165527,103421,89189),(2,952691,910583,405221,222863,4139),
       (2,972431,951557,512579,165527,4139),(5,951557,476111,455291,381077,4139),(2,952691,810443,442271,103511,9221),(5,952691,811493,442271,103511,9221)]
      (by decide +kernel)
  have b33 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 653564453282797089177492599 ≤ p ∧ p < 677563776996669001009436219 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _
      [(11,952691,810443,216431,106031,18443),(2,952691,811493,216431,106031,18443),(2,910583,810443,232853,103511,18443),(5,972431,455291,216431,82781,41381),
       (2,952691,455093,442271,165527,10343),(5,972431,910583,442271,41381,20261),(7,972431,910583,103511,86573,41381),(5,952691,455291,442271,165527,10343),
       (7,972431,442271,103511,89189,82781),(2,951557,237821,165527,106031,82781),(17,972431,951557,165527,106031,20261),(5,951557,476111,106031,82781,82763),
       (2,972431,951557,810443,106031,4139),(5,952691,951557,810443,442271,1013),(19,951557,381077,106031,103421,82781),(2,951557,442271,237821,89189,36887),
       (2,951557,810443,442271,233267,4139),(5,910583,381077,237821,216431,18443),(2,951557,381077,106031,103511,82781),(7,952691,910583,106031,86573,41381),
       (2,972431,381077,222863,216431,18443),(5,972431,381077,233267,103421,36887),(2,972431,952691,811493,216431,2027),(2,972431,442271,233267,89189,36887),
       (7,910583,512579,165527,103421,41381),(5,951557,455291,455093,82781,20261),(2,910583,455291,232853,82781,41381),(5,951557,455291,103421,89189,82781),
       (2,972431,810443,455093,222863,4139),(5,910583,455093,103421,89189,86573),(5,910583,381077,111431,103421,82763),(7,910583,476111,222863,82781,41381),
       (5,972431,910583,810443,111431,4139),(5,972431,910583,405221,89189,10343),(13,910583,455291,111431,86573,82781),(2,951557,910583,811493,232853,2027),
       (2,951557,455093,233267,89189,36887),(2,972431,952691,455093,381077,2069),(2,972431,442271,405221,103511,18443),(5,972431,811493,442271,103511,9221),
       (2,951557,455291,405221,103421,18443),(11,910583,405221,106031,103421,82763),(2,951557,810443,455093,103511,9221),(2,952691,810443,455093,103421,9221),
       (2,952691,810443,455291,103511,9221),(2,952691,811493,455291,103421,9221),(5,972431,951557,216431,82763,20261),(2,972431,237821,165527,106031,82763),
       (5,972431,951557,106031,82763,41381),(5,952691,237821,165527,103511,86573),(2,951557,442271,111431,86573,82781),(7,972431,951557,442271,405221,2027),
       (5,972431,951557,455093,86573,9221),(5,952691,476111,442271,82781,20261),(5,952691,476111,103511,86573,82781),(7,972431,381077,237821,103511,36887),
       (13,972431,952691,442271,89189,9221),(5,952691,232853,165527,106031,86573),(2,952691,512579,216431,86573,36887),(2,952691,951557,381077,106031,9221),
       (2,951557,910583,232853,82763,20261),(5,951557,512579,405221,165527,10343),(2,951557,910583,222863,86573,20261),(5,951557,910583,811493,232853,2069)]
      (by decide +kernel)
  have b34 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 677563776996669001009436219 ≤ p ∧ p < 709337475039631258077205799 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _
      [(2,952691,512579,405221,165527,10343),(7,910583,810443,512579,216431,4139),(2,951557,910583,106031,89189,41381),(2,952691,810443,476111,89189,10343),
       (2,951557,811493,381077,222863,5171),(2,951557,811493,476111,455093,2027),(2,951557,455291,106031,89189,82781),(2,952691,811493,512579,165527,5171),
       (2,952691,216431,165527,111431,89189),(2,952691,951557,811493,455291,1013),(2,952691,910583,512579,41381,18443),(5,952691,512579,455291,82763,18443),
       (5,910583,811493,381077,233267,5171),(13,972431,952691,381077,232853,4139),(2,972431,952691,476111,381077,2027),(2,972431,810443,442271,106031,9221),
       (5,951557,811493,103511,103421,41381),(2,910583,512579,222863,89189,36887),(2,972431,455291,405221,103511,18443),(2,952691,910583,103511,103421,36887),
       (5,951557,405221,222863,216431,18443),(2,972431,442271,232853,82781,41381),(2,952691,810443,405221,106031,10343),(2,951557,811493,405221,106031,10343),
       (2,952691,951557,442271,82763,10343),(11,972431,442271,222863,86573,41381),(2,972431,476111,103511,86573,82763),(2,952691,811493,455093,106031,9221),
       (5,952691,237821,165527,106031,86573),(2,972431,951557,810443,111431,4139),(2,972431,951557,222863,82781,20261),(11,952691,455291,232853,82763,41381),
       (2,951557,455291,405221,381077,5171),(2,951557,455291,111431,86573,82781),(2,952691,455291,232853,82781,41381),(11,951557,455093,442271,89189,20261),
       (2,910583,810443,512579,442271,2069),(2,910583,512579,103511,86573,82763),(2,910583,381077,111431,103421,86573),(2,951557,455291,381077,103511,20261),
       (5,910583,455093,381077,237821,9221),(13,952691,455291,222863,86573,41381),(11,972431,810443,455291,233267,4139),(5,972431,811493,476111,455093,2027),
       (2,951557,810443,106031,103421,41381),(2,910583,405221,106031,103421,86573),(5,952691,811493,405221,216431,5171),(2,952691,811493,237821,103421,18443),
       (2,951557,811493,442271,111431,9221),(2,972431,952691,910583,442271,941),(2,910583,455093,405221,103511,20261),(5,910583,405221,111431,103511,82781),
       (2,951557,910583,476111,82763,10343),(5,910583,405221,232853,111431,36887),(2,972431,512579,165527,103511,41381),(5,972431,476111,455291,82781,20261),
       (13,951557,232853,216431,89189,82781),(2,910583,381077,232853,216431,20261),(11,972431,512579,232853,82781,36887),(2,951557,811493,512579,86573,10343),
       (2,951557,512579,455093,86573,18443),(2,951557,476111,237821,89189,36887),(5,951557,233267,216431,89189,82763),(7,952691,951557,512579,41381,18443)]
      (by decide +kernel)
  have b35 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 709337475039631258077205799 ≤ p ∧ p < 753452677522930958824437419 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _
      [(7,972431,381077,232853,222863,18443),(2,952691,951557,106031,89189,41381),(2,910583,512579,476111,86573,18443),(2,952691,811493,512579,216431,4139),
       (2,951557,442271,216431,106031,36887),(13,951557,455291,455093,89189,20261),(2,972431,810443,405221,216431,5171),(2,972431,811493,216431,103421,20261),
       (2,951557,455291,216431,103511,36887),(2,972431,476111,405221,103511,18443),(2,972431,910583,106031,103421,36887),(2,952691,442271,222863,103421,36887),
       (2,910583,455291,405221,232853,9221),(7,910583,405221,222863,106031,41381),(2,972431,952691,455093,165527,5171),(5,910583,405221,111431,106031,82781),
       (7,910583,476111,405221,222863,9221),(2,972431,952691,455291,82781,10343),(2,910583,237821,232853,86573,82763),(2,972431,951557,232853,82763,20261),
       (5,910583,811493,512579,103511,9221),(11,951557,512579,216431,82763,41381),(2,972431,405221,381077,232853,10343),(5,972431,455093,381077,232853,9221),
       (2,972431,476111,233267,165527,20261),(2,972431,951557,381077,111431,9221),(5,952691,455093,381077,237821,9221),(5,952691,381077,111431,103511,86573),
       (17,972431,455291,381077,233267,9221),(2,910583,512579,455093,165527,10343),(2,951557,232853,165527,111431,89189),(5,910583,233267,232853,89189,82763),
       (5,951557,512579,455291,89189,18443),(2,972431,442271,222863,103421,36887),(5,952691,455291,442271,103511,18443),(11,951557,512579,476111,381077,4139),
       (5,952691,810443,237821,216431,9221),(7,910583,405221,232853,103421,41381),(5,951557,810443,111431,103511,41381),(2,951557,455093,222863,103421,36887),
       (7,972431,811493,405221,222863,5171),(2,951557,405221,232853,222863,18443),(2,972431,951557,405221,237821,4139),(5,951557,810443,222863,106031,20261),
       (5,972431,237821,165527,111431,86573),(13,972431,512579,216431,82781,41381),(2,952691,951557,455291,216431,4139),(2,952691,951557,442271,222863,4139),
       (2,952691,810443,233267,222863,9221),(5,972431,442271,233267,89189,41381),(2,952691,951557,512579,86573,9221),(2,952691,512579,106031,86573,82763),
       (2,972431,910583,455291,455093,2027),(5,952691,910583,455291,455093,2069),(2,910583,381077,232853,111431,41381),(5,910583,512579,216431,89189,41381),
       (5,910583,476111,381077,111431,20261),(7,972431,233267,222863,89189,82781),(2,972431,405221,106031,103421,86573),(2,952691,810443,455291,103421,10343),
       (5,910583,455291,237821,103421,36887),(5,972431,405221,222863,103511,41381),(2,952691,910583,455093,103421,9221),(2,951557,810443,232853,103511,20261)]
      (by decide +kernel)
  have b36 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 753452677522930958824437419 ≤ p ∧ p < 787209992127998224206359087 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _
      [(2,952691,810443,232853,103421,20261),(2,910583,455291,442271,222863,9221),(2,952691,910583,811493,103511,5171),(5,951557,455093,405221,106031,20261),
       (7,910583,810443,237821,106031,20261),(7,972431,455093,237821,86573,41381),(5,972431,405221,232853,111431,36887),(2,972431,952691,951557,82763,5171),
       (2,952691,455291,405221,232853,9221),(19,910583,405221,111431,106031,86573),(5,972431,951557,910583,442271,1013),(5,910583,442271,381077,237821,10343),
       (2,952691,405221,106031,103421,89189),(5,952691,455291,405221,106031,20261),(2,952691,476111,405221,111431,18443),(2,910583,476111,442271,381077,5171),
       (13,952691,811493,237821,111431,18443),(5,952691,811493,405221,233267,5171),(2,952691,455093,222863,106031,36887),(2,972431,233267,232853,86573,82781),
       (5,972431,512579,455093,82763,20261),(2,910583,381077,237821,111431,41381),(2,951557,910583,455291,233267,4139),(2,951557,512579,237821,89189,36887),
       (5,951557,512579,381077,111431,18443),(2,951557,442271,106031,103511,82763),(2,952691,811493,512579,476111,2027),(5,952691,381077,111431,106031,89189),
       (5,952691,455093,442271,216431,9221),(2,972431,810443,455291,103421,10343),(2,972431,910583,455093,103421,9221),(5,951557,810443,237821,103421,20261),
       (13,952691,442271,233267,106031,36887),(5,951557,405221,232853,103511,41381),(2,972431,810443,476111,405221,2531),(7,951557,810443,455093,106031,10343),
       (5,972431,810443,233267,103421,20261),(5,972431,405221,222863,106031,41381),(5,952691,910583,233267,103511,18443),(5,952691,951557,476111,86573,10343),
       (11,952691,951557,381077,216431,5171),(2,910583,810443,233267,111431,20261),(2,972431,910583,476111,89189,10343),(2,910583,476111,455291,381077,5171),
       (5,951557,810443,512579,237821,4139),(11,972431,512579,232853,165527,20261),(5,952691,512579,232853,82763,41381),(2,952691,810443,512579,237821,4139),
       (5,951557,512579,233267,82763,41381),(2,951557,512579,381077,103511,20261),(5,952691,512579,405221,381077,5171),(2,951557,442271,103511,103421,86573),
       (13,972431,811493,512579,381077,2531),(2,952691,237821,233267,89189,82781),(2,972431,442271,106031,103421,82763),(5,972431,952691,233267,89189,20261),
       (2,910583,232853,216431,103421,82781),(5,952691,405221,237821,103421,41381),(2,951557,455291,237821,103421,36887),(2,951557,910583,106031,103421,41381),
       (5,951557,455291,106031,103421,82763),(2,951557,216431,165527,111431,103511),(5,951557,910583,237821,103511,18443),(17,910583,455093,216431,106031,41381)]
      (by decide +kernel)
  have b37 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 787209992127998224206359087 ≤ p ∧ p < 840958249983592425872360687 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _
      [(5,951557,811493,442271,111431,10343),(5,952691,455093,237821,103511,36887),(2,910583,442271,222863,106031,41381),(2,910583,442271,111431,106031,82781),
       (2,910583,233267,216431,103511,82781),(2,952691,811493,455291,216431,5171),(5,972431,476111,222863,103511,36887),(2,952691,910583,442271,111431,9221),
       (13,972431,455291,233267,103511,36887),(2,972431,810443,233267,106031,20261),(5,910583,455291,111431,103421,82781),(2,910583,455093,103511,103421,89189),
       (2,972431,381077,232853,111431,41381),(2,952691,455093,381077,232853,10343),(5,972431,512579,222863,86573,41381),(7,952691,951557,910583,512579,941),
       (2,951557,512579,381077,106031,20261),(5,952691,512579,381077,106031,20261),(5,952691,442271,106031,103421,86573),(5,952691,512579,381077,233267,9221),
       (2,910583,512579,455291,455093,4139),(2,972431,952691,442271,106031,9221),(5,972431,232853,165527,103511,103421),(2,910583,810443,442271,237821,5171),
       (5,910583,476111,216431,103421,41381),(5,972431,810443,455291,442271,2531),(7,972431,811493,476111,103421,10343),(2,972431,910583,106031,103511,41381),
       (5,952691,951557,811493,216431,2531),(2,972431,455291,232853,106031,36887),(5,972431,476111,222863,106031,36887),(5,910583,512579,442271,106031,18443),
       (13,951557,810443,455093,111431,10343),(5,951557,910583,455291,405221,2531),(2,910583,233267,222863,103421,82763),(5,910583,810443,455291,233267,5171),
       (2,972431,951557,512579,165527,5171),(2,910583,512579,405221,232853,9221),(2,951557,512579,405221,222863,9221),(7,972431,952691,951557,222863,2069),
       (5,952691,381077,237821,232853,20261),(2,910583,442271,237821,103421,41381),(5,972431,455093,442271,405221,5171),(2,972431,951557,810443,216431,2531),
       (2,972431,951557,232853,103421,18443),(5,972431,951557,811493,106031,5171),(5,951557,442271,106031,103511,89189),(5,952691,476111,455093,216431,9221),
       (5,952691,233267,216431,103511,82763),(2,972431,910583,476111,106031,9221),(2,972431,910583,233267,216431,9221),(2,910583,455291,232853,103421,41381),
       (2,910583,455291,455093,237821,9221),(2,972431,910583,222863,103511,20261),(2,910583,455291,442271,111431,20261),(5,952691,455291,455093,103511,20261),
       (2,951557,810443,237821,111431,20261),(2,972431,811493,232853,111431,20261),(7,910583,476111,233267,222863,18443),(7,952691,910583,512579,455093,2069),
       (5,910583,512579,476111,455291,4139),(2,972431,951557,237821,103421,18443),(2,951557,476111,103511,103421,86573),(5,951557,442271,111431,103511,86573)]
      (by decide +kernel)
  have b38 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 840958249983592425872360687 ≤ p ∧ p < 887002568073650842829758859 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _
      [(5,910583,476111,442271,237821,9221),(5,972431,476111,442271,111431,18443),(2,972431,952691,232853,106031,18443),(5,951557,910583,455291,103421,10343),
       (5,952691,233267,216431,106031,82763),(5,972431,455291,455093,103511,20261),(2,951557,810443,455093,232853,5171),(2,951557,910583,405221,232853,5171),
       (2,972431,810443,232853,222863,10343),(23,951557,232853,222863,103511,82763),(2,951557,910583,232853,103511,20261),(2,951557,455093,237821,222863,18443),
       (2,910583,233267,232853,103421,82781),(13,952691,810443,476111,222863,5171),(5,951557,811493,476111,455291,2531),(5,952691,951557,222863,103511,20261),
       (2,951557,455291,106031,103421,89189),(2,951557,233267,165527,111431,103511),(7,952691,811493,455291,232853,5171),(11,951557,910583,512579,103511,9221),
       (5,910583,381077,111431,106031,103421),(2,952691,910583,476111,111431,9221),(5,952691,951557,476111,237821,4139),(5,972431,442271,232853,103511,41381),
       (11,952691,910583,512579,476111,2027),(2,910583,811493,381077,41381,36887),(2,972431,476111,232853,216431,18443),(5,952691,237821,216431,106031,82781),
       (5,952691,233267,216431,103421,86573),(5,972431,476111,233267,216431,18443),(7,952691,455093,232853,103421,41381),(7,972431,455291,405221,232853,10343),
       (2,910583,455093,237821,216431,20261),(11,910583,442271,232853,111431,41381),(2,952691,455093,232853,103511,41381),(5,952691,476111,455093,405221,5171),
       (5,972431,455093,237821,111431,36887),(5,972431,952691,222863,103421,20261),(2,952691,811493,455093,237821,5171),(5,952691,455093,216431,111431,41381),
       (2,910583,237821,233267,103511,82763),(2,972431,476111,455093,111431,18443),(2,951557,910583,232853,106031,20261),(2,952691,442271,111431,103511,89189),
       (2,952691,951557,811493,232853,2531),(2,951557,455093,233267,232853,18443),(7,951557,237821,233267,222863,36887),(13,951557,910583,512579,106031,9221),
       (5,910583,810443,512579,455291,2531),(11,910583,455093,233267,222863,20261),(5,951557,810443,165527,82763,41381),(2,952691,512579,476111,455093,4139),
       (5,952691,237821,216431,103511,86573),(2,972431,442271,111431,106031,86573),(5,972431,455093,216431,111431,41381),(2,972431,476111,111431,103511,82781),
       (19,952691,910583,442271,111431,10343),(11,951557,455093,237821,232853,18443),(2,972431,952691,810443,232853,2531),(2,952691,951557,233267,103421,20261),
       (2,952691,233267,232853,103511,82763),(5,952691,233267,232853,103511,82781),(5,952691,810443,476111,233267,5171),(5,972431,910583,233267,232853,9221)]
      (by decide +kernel)
  have b39 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 887002568073650842829758859 ≤ p ∧ p < 959129840892007468642942583 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _
      [(2,910583,381077,165527,89189,86573),(2,952691,476111,222863,106031,41381),(5,910583,512579,455093,405221,5171),(13,910583,237821,222863,111431,82781),
       (5,910583,237821,222863,103511,89189),(5,910583,512579,233267,222863,18443),(5,952691,951557,512579,381077,2531),(17,951557,811493,381077,165527,9221),
       (11,951557,811493,381077,41381,36887),(2,952691,405221,381077,82781,36887),(5,972431,951557,455093,103511,10343),(5,972431,910583,455291,216431,5171),
       (2,951557,237821,232853,103511,82763),(2,951557,476111,405221,237821,10343),(7,972431,232853,222863,216431,41381),(2,952691,476111,232853,103421,41381),
       (2,972431,455093,232853,106031,41381),(2,951557,237821,216431,103511,89189),(7,972431,951557,405221,233267,5171),(2,951557,237821,233267,103511,82781),
       (5,952691,442271,232853,111431,41381),(11,952691,237821,216431,103511,89189),(5,972431,233267,216431,103421,89189),(2,972431,952691,111431,106031,41381),
       (2,972431,442271,233267,222863,20261),(2,972431,952691,476111,111431,9221),(5,972431,512579,233267,106031,36887),(2,952691,910583,455291,455093,2531),
       (2,951557,810443,512579,455291,2531),(17,972431,512579,405221,111431,20261),(13,952691,910583,232853,111431,20261),(2,910583,512579,455291,233267,9221),
       (2,972431,512579,381077,233267,10343),(2,951557,910583,476111,442271,2531),(2,951557,476111,442271,222863,10343),(2,972431,476111,216431,111431,41381),
       (17,972431,237821,216431,103511,89189),(2,972431,512579,216431,103511,41381),(2,910583,405221,381077,89189,36887),(5,952691,951557,237821,232853,9221),
       (5,951557,512579,442271,106031,20261),(2,972431,476111,233267,232853,18443),(2,972431,233267,216431,106031,89189),(11,972431,910583,455291,222863,5171),
       (5,910583,512579,111431,103421,86573),(5,951557,476111,111431,103511,89189),(2,972431,910583,233267,111431,20261),(13,972431,512579,381077,237821,10343),
       (5,972431,405221,165527,86573,82763),(2,952691,512579,232853,222863,18443),(2,972431,951557,165527,82763,36887),(2,972431,455093,442271,233267,10343),
       (2,951557,512579,442271,237821,9221),(2,952691,237821,233267,103421,86573),(2,972431,512579,442271,106031,20261),(13,951557,476111,455093,222863,10343),
       (5,972431,237821,222863,111431,82781),(2,951557,512579,111431,106031,82763),(5,952691,233267,232853,111431,82781),(2,910583,512579,233267,216431,20261),
       (5,951557,233267,216431,111431,89189),(2,811493,810443,476111,82763,18443),(2,952691,811493,512579,233267,5171),(2,952691,442271,106031,103511,103421)]
      (by decide +kernel)
  have b40 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 959129840892007468642942583 ≤ p ∧ p < 1074558883115371008215503103 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _
      [(5,910583,512579,455093,111431,20261),(5,910583,237821,222863,111431,89189),(5,972431,405221,111431,106031,103421),(2,952691,476111,442271,232853,10343),
       (5,972431,951557,455093,222863,5171),(2,972431,951557,455291,111431,10343),(2,910583,512579,455093,442271,5171),(2,951557,237821,232853,111431,82763),
       (2,910583,476111,237821,232853,20261),(2,951557,512579,476111,103421,20261),(2,972431,952691,512579,405221,2531),(2,972431,512579,455093,232853,9221),
       (5,972431,951557,512579,111431,9221),(5,952691,237821,233267,222863,41381),(2,972431,512579,106031,103511,89189),(5,910583,811493,216431,82781,36887),
       (2,951557,233267,232853,106031,89189),(2,951557,442271,381077,82781,36887),(17,910583,232853,216431,103511,103421),(2,952691,222863,216431,103511,103421),
       (13,952691,810443,405221,381077,4139),(2,951557,910583,512579,216431,5171),(2,952691,951557,476111,111431,10343),(2,910583,442271,405221,165527,18443),
       (5,910583,811493,442271,165527,9221),(5,951557,512579,233267,216431,20261),(5,952691,476111,233267,232853,20261),(2,952691,951557,810443,36887,18443),
       (2,910583,237821,232853,111431,89189),(5,910583,237821,216431,103511,103421),(2,972431,810443,89189,86573,82781),(2,910583,476111,381077,82763,36887),
       (5,952691,455093,381077,82763,36887),(11,952691,455291,381077,82781,36887),(2,972431,512579,237821,103421,41381),(2,952691,951557,455093,237821,5171),
       (5,951557,476111,455291,237821,10343),(5,972431,512579,442271,222863,10343),(5,951557,237821,232853,111431,86573),(2,951557,512579,476111,237821,9221),
       (2,972431,951557,810443,36887,18443),(5,972431,442271,165527,86573,82781),(2,972431,512579,476111,233267,9221),(2,972431,952691,811493,36887,18443),
       (2,972431,512579,111431,103511,89189),(2,952691,951557,476111,233267,5171),(2,972431,810443,216431,82781,36887),(2,951557,811493,442271,82781,18443),
       (17,952691,811493,442271,82781,18443),(2,910583,405221,165527,103421,82781),(5,972431,512579,455291,222863,10343),(5,910583,811493,165527,103511,41381),
       (2,951557,810443,405221,82763,20261),(2,951557,237821,233267,111431,89189),(2,972431,952691,165527,82763,41381),(2,952691,233267,222863,103511,103421),
       (5,811493,810443,512579,381077,4139),(13,972431,512579,442271,233267,10343),(2,972431,442271,405221,82763,36887),(5,951557,810443,405221,165527,10343),
       (5,910583,811493,216431,165527,20261),(2,951557,512579,233267,232853,20261),(5,910583,811493,476111,41381,36887),(5,972431,910583,811493,36887,20261)]
      (by decide +kernel)
  have b41 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 1074558883115371008215503103 ≤ p ∧ p < 1197387349179364618298224427 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _
      [(5,952691,811493,455291,41381,36887),(5,972431,232853,216431,106031,103421),(7,952691,381077,216431,165527,41381),(17,972431,952691,381077,165527,9221),
       (2,972431,952691,381077,82763,18443),(7,952691,232853,222863,106031,103421),(5,952691,222863,216431,111431,106031),(2,972431,810443,216431,86573,36887),
       (2,951557,810443,103421,82781,82763),(2,972431,951557,512579,111431,10343),(2,910583,442271,381077,86573,41381),(2,951557,811493,216431,89189,36887),
       (2,952691,405221,233267,165527,36887),(2,951557,381077,165527,106031,86573),(17,910583,237821,232853,106031,103511),(5,910583,381077,165527,111431,86573),
       (2,952691,237821,222863,106031,103511),(5,952691,910583,89189,86573,82763),(5,972431,233267,222863,106031,103511),(5,972431,405221,165527,103421,82763),
       (11,972431,810443,103421,82781,82763),(11,972431,512579,476111,455291,5171),(2,910583,455291,442271,82781,36887),(5,952691,811493,810443,86573,10343),
       (5,910583,811493,106031,86573,82763),(2,952691,951557,910583,36887,18443),(7,952691,811493,106031,82781,82763),(2,972431,811493,233267,165527,18443),
       (5,972431,952691,381077,86573,18443),(2,972431,381077,165527,103421,89189),(5,972431,381077,222863,82781,82763),(5,910583,476111,381077,82763,41381),
       (5,972431,910583,89189,86573,82763),(17,972431,455291,165527,89189,86573),(2,952691,232853,222863,111431,103511),(11,972431,951557,512579,232853,5171),
       (2,972431,951557,512579,476111,2531),(2,910583,442271,232853,165527,36887),(2,952691,810443,442271,82763,20261),(5,951557,811493,103511,86573,82781),
       (2,910583,442271,405221,381077,9221),(5,972431,811493,476111,41381,36887),(7,910583,455291,405221,82763,41381),(5,951557,910583,810443,405221,2027),
       (2,951557,910583,811493,405221,2027),(2,951557,381077,233267,165527,41381),(5,972431,476111,381077,89189,36887),(2,972431,810443,103421,86573,82781),
       (5,951557,811493,442271,165527,10343),(11,972431,952691,165527,103511,36887),(5,910583,455093,165527,103511,82781),(2,952691,811493,381077,216431,9221),
       (5,910583,810443,216431,89189,41381),(5,952691,810443,455291,82781,20261),(5,910583,810443,233267,82781,41381),(2,952691,810443,103511,89189,82763),
       (5,811493,810443,455291,381077,5171),(2,952691,811493,103421,89189,82763),(5,972431,455291,405221,89189,36887),(5,972431,237821,232853,106031,103511),
       (2,972431,810443,476111,381077,4139),(5,952691,381077,165527,111431,89189),(2,972431,910583,442271,165527,9221),(5,972431,810443,237821,86573,36887)]
      (by decide +kernel)
  have b42 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 1197387349179364618298224427 ≤ p ∧ p < 1307082870689414629783215767 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _
      [(2,951557,476111,216431,165527,36887),(2,952691,811493,216431,86573,41381),(13,972431,810443,222863,82781,41381),(2,951557,910583,455093,41381,36887),
       (2,972431,810443,103511,89189,82763),(2,972431,455093,222863,165527,36887),(2,910583,476111,455291,82781,36887),(2,951557,810443,512579,82763,18443),
       (5,951557,512579,405221,165527,18443),(2,972431,381077,222863,89189,82781),(11,972431,811493,405221,103511,18443),(2,972431,405221,216431,86573,82781),
       (29,952691,951557,442271,165527,9221),(2,952691,951557,442271,82763,18443),(2,910583,455093,165527,103421,86573),(5,910583,476111,165527,103421,82781),
       (2,972431,455291,405221,82781,41381),(2,910583,476111,165527,103511,82781),(2,972431,910583,811493,165527,5171),(2,972431,455291,455093,165527,18443),
       (7,951557,810443,455093,86573,20261),(2,952691,405221,232853,165527,41381),(5,952691,810443,237821,165527,20261),(2,951557,810443,111431,86573,82781),
       (5,951557,405221,216431,89189,82781),(5,952691,405221,165527,111431,86573),(2,952691,810443,103421,89189,86573),(7,952691,405221,233267,165527,41381),
       (2,952691,811493,111431,86573,82781),(2,972431,381077,232853,86573,82763),(2,972431,455291,165527,103421,82763),(2,972431,910583,103511,82781,82763),
       (5,951557,910583,237821,82763,36887),(5,972431,455093,232853,165527,36887),(11,972431,810443,111431,86573,82781),(2,972431,811493,237821,165527,20261),
       (2,972431,810443,233267,82763,41381),(2,952691,455093,165527,106031,82763),(2,910583,455291,165527,106031,86573),(5,952691,910583,237821,82781,36887),
       (5,952691,951557,910583,41381,18443),(2,972431,952691,222863,82781,36887),(2,952691,910583,442271,89189,18443),(2,952691,811493,381077,106031,20261),
       (2,910583,455093,405221,103421,36887),(5,972431,951557,810443,82781,10343),(5,972431,455093,165527,106031,82781),(7,951557,810443,232853,86573,41381),
       (5,910583,381077,216431,103511,82781),(29,972431,455291,381077,103421,36887),(2,952691,442271,165527,103511,89189),(5,972431,952691,910583,82781,9221),
       (5,910583,455291,442271,381077,9221),(5,972431,810443,106031,89189,86573),(2,952691,951557,233267,165527,18443),(5,972431,811493,512579,86573,18443),
       (5,952691,476111,233267,165527,36887),(2,952691,910583,233267,86573,36887),(2,910583,512579,455093,165527,18443),(5,910583,233267,222863,165527,82763),
       (5,972431,811493,111431,89189,82763),(5,910583,455093,381077,111431,36887),(2,952691,910583,455291,89189,18443),(17,951557,811493,810443,512579,2027)]
      (by decide +kernel)
  have b43 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 1307082870689414629783215767 ≤ p ∧ p < 1412879082121089394653381803 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _
      [(5,952691,442271,216431,86573,82781),(2,951557,811493,405221,103421,20261),(2,972431,810443,405221,111431,18443),(5,972431,476111,165527,103511,82763),
       (5,910583,810443,233267,103511,36887),(2,910583,811493,216431,111431,36887),(5,910583,811493,455093,106031,18443),(5,972431,512579,216431,165527,36887),
       (2,952691,442271,381077,222863,18443),(2,910583,455093,405221,381077,10343),(2,952691,810443,455291,455093,4139),(5,952691,910583,103421,89189,82763),
       (2,910583,811493,476111,455291,4139),(2,952691,405221,222863,89189,86573),(2,952691,811493,111431,89189,86573),(2,951557,910583,811493,103511,9221),
       (7,951557,476111,216431,165527,41381),(2,972431,951557,810443,216431,4139),(13,972431,811493,237821,86573,41381),(13,972431,951557,476111,165527,9221),
       (2,952691,442271,165527,111431,86573),(5,972431,476111,455093,86573,36887),(5,910583,442271,216431,89189,86573),(2,910583,811493,233267,106031,36887),
       (2,972431,455093,165527,103421,89189),(2,951557,512579,405221,82763,41381),(2,951557,910583,810443,476111,2027),(7,951557,910583,233267,165527,20261),
       (7,951557,910583,811493,233267,4139),(7,952691,476111,455093,89189,36887),(5,910583,811493,381077,233267,10343),(2,952691,442271,405221,216431,18443),
       (2,910583,811493,216431,103421,41381),(5,910583,455291,442271,405221,9221),(2,972431,951557,103421,86573,82763),(2,951557,810443,455291,106031,18443),
       (2,972431,952691,103421,86573,82781),(2,952691,811493,216431,111431,36887),(7,951557,233267,216431,165527,86573),(5,910583,455093,405221,222863,18443),
       (11,910583,237821,232853,165527,82763),(11,951557,910583,111431,86573,82763),(5,952691,951557,222863,82763,41381),(7,952691,951557,810443,455291,2069),
       (5,951557,476111,165527,103511,89189),(2,972431,222863,216431,165527,89189),(5,972431,910583,810443,476111,2027),(2,972431,952691,810443,455093,2027),
       (2,952691,910583,103421,89189,86573),(5,972431,952691,810443,455291,2027),(5,910583,455291,381077,237821,18443),(2,952691,951557,232853,89189,36887),
       (2,952691,951557,810443,103421,9221),(5,951557,442271,405221,222863,18443),(5,951557,811493,106031,103421,82781),(2,952691,810443,476111,103421,18443),
       (2,972431,476111,442271,82763,41381),(7,952691,811493,405221,216431,10343),(5,972431,232853,216431,165527,86573),(5,951557,810443,232853,106031,36887),
       (13,972431,910583,811493,106031,9221),(5,952691,381077,216431,103511,86573),(5,972431,512579,165527,103421,82781),(2,951557,810443,222863,111431,36887)]
      (by decide +kernel)
  have b44 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 1412879082121089394653381803 ≤ p ∧ p < 1490593373116067432699127023 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _
      [(2,972431,951557,910583,41381,20261),(5,972431,951557,455291,405221,4139),(2,972431,910583,810443,476111,2069),(5,910583,381077,237821,103511,82763),
       (5,972431,952691,455291,82781,20261),(5,972431,381077,222863,103511,82781),(5,972431,811493,455291,381077,5171),(5,951557,910583,381077,232853,9221),
       (2,952691,951557,237821,89189,36887),(5,952691,455291,381077,232853,18443),(11,910583,381077,216431,106031,89189),(2,972431,381077,233267,222863,36887),
       (2,910583,455291,232853,89189,82781),(2,952691,910583,111431,89189,82763),(5,951557,810443,442271,405221,5171),(2,972431,810443,405221,216431,10343),
       (5,972431,810443,237821,103421,36887),(5,952691,810443,442271,103421,20261),(5,972431,951557,810443,103511,9221),(5,972431,811493,237821,103511,36887),
       (2,910583,455093,442271,106031,36887),(5,972431,237821,216431,165527,86573),(5,811493,810443,455291,232853,10343),(7,972431,810443,381077,232853,10343),
       (5,910583,476111,232853,86573,82763),(2,951557,237821,233267,165527,82781),(2,951557,910583,476111,86573,20261),(2,952691,951557,222863,86573,41381),
       (2,952691,951557,405221,381077,5171),(5,952691,951557,476111,405221,4139),(7,972431,951557,106031,89189,82763),(2,910583,381077,237821,106031,82781),
       (2,952691,381077,222863,103421,86573),(5,952691,476111,405221,381077,10343),(5,910583,476111,381077,106031,41381),(2,952691,455093,381077,106031,41381),
       (5,910583,455291,237821,89189,82763),(5,951557,910583,442271,103421,18443),(2,972431,810443,442271,103511,20261),(2,972431,811493,442271,103421,20261),
       (2,952691,910583,442271,103421,18443),(5,972431,811493,442271,103511,20261),(2,972431,810443,237821,106031,36887),(2,951557,405221,165527,111431,103421),
       (5,972431,455093,405221,111431,36887),(2,952691,811493,455093,405221,5171),(2,951557,811493,455291,103511,20261),(2,972431,910583,810443,111431,9221),
       (5,910583,476111,455291,405221,9221),(2,951557,476111,237821,165527,41381),(2,951557,476111,237821,82781,82763),(2,952691,951557,237821,82763,41381),
       (5,972431,951557,455093,86573,20261),(2,972431,951557,222863,86573,41381),(13,952691,455093,237821,86573,82781),(2,972431,952691,232853,82781,41381),
       (19,972431,910583,476111,86573,20261),(2,972431,381077,216431,103421,89189),(2,972431,455093,233267,86573,82781),(2,910583,811493,512579,106031,18443),
       (2,952691,811493,233267,222863,18443),(5,952691,233267,232853,165527,86573),(2,951557,381077,233267,106031,82781),(5,952691,381077,216431,106031,89189)]
      (by decide +kernel)
  have b45 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 1490593373116067432699127023 ≤ p ∧ p < 1607604563228686613402393903 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _
      [(5,951557,476111,165527,111431,89189),(5,952691,455093,232853,89189,82781),(17,972431,810443,442271,232853,9221),(11,972431,811493,237821,216431,18443),
       (2,951557,455093,405221,103421,41381),(13,972431,810443,111431,103511,82763),(2,972431,810443,232853,222863,18443),(2,952691,951557,811493,405221,2531),
       (5,972431,952691,951557,82781,10343),(11,952691,810443,455291,232853,9221),(5,951557,811493,455093,106031,20261),(5,951557,811493,455093,233267,9221),
       (2,952691,455291,405221,233267,18443),(5,952691,811493,455291,233267,9221),(2,951557,381077,233267,103511,86573),(2,951557,442271,233267,89189,86573),
       (2,972431,455093,232853,89189,82763),(2,972431,512579,222863,82781,82763),(2,972431,951557,222863,89189,41381),(5,972431,381077,222863,111431,82781),
       (17,952691,476111,455291,89189,41381),(7,972431,381077,222863,103511,89189),(11,951557,512579,165527,106031,89189),(7,952691,810443,442271,216431,10343),
       (13,910583,512579,222863,89189,82781),(2,972431,455291,455093,103511,36887),(5,951557,405221,216431,111431,82763),(5,910583,476111,405221,216431,20261),
       (2,952691,455093,222863,216431,36887),(5,972431,811493,405221,233267,10343),(5,972431,910583,222863,106031,36887),(7,951557,442271,237821,89189,86573),
       (5,972431,476111,381077,237821,18443),(5,951557,381077,232853,106031,86573),(5,910583,811493,111431,106031,89189),(2,910583,512579,232853,86573,82781),
       (5,952691,810443,512579,476111,4139),(2,952691,951557,476111,89189,20261),(2,910583,381077,233267,232853,41381),(2,951557,381077,216431,111431,89189),
       (2,910583,442271,216431,103511,86573),(5,952691,442271,216431,103511,82763),(2,972431,455093,442271,216431,18443),(2,972431,810443,476111,405221,5171),
       (2,951557,811493,455093,216431,10343),(2,952691,405221,237821,103511,82781),(5,951557,455291,455093,216431,18443),(5,972431,455291,405221,106031,41381),
       (11,910583,455093,216431,106031,82781),(5,951557,811493,232853,216431,20261),(5,972431,810443,512579,106031,18443),(2,951557,811493,237821,233267,18443),
       (2,910583,405221,232853,111431,82781),(7,952691,810443,455093,111431,20261),(2,910583,811493,512579,103421,20261),(2,910583,810443,233267,111431,41381),
       (5,972431,381077,232853,111431,82763),(5,952691,381077,237821,111431,82763),(7,972431,952691,476111,89189,20261),(2,972431,811493,512579,476111,4139),
       (5,972431,381077,216431,111431,89189),(2,972431,951557,810443,103511,10343),(5,972431,455093,165527,106031,103421),(13,910583,810443,476111,442271,5171)]
      (by decide +kernel)
  have b46 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 1607604563228686613402393903 ≤ p ∧ p < 1703452053404816885156380883 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _
      [(5,972431,476111,455093,103421,36887),(2,952691,811493,455291,442271,5171),(5,952691,455093,232853,216431,36887),(5,952691,405221,216431,111431,86573),
       (2,952691,405221,233267,103421,86573),(2,972431,405221,233267,106031,82763),(13,952691,512579,442271,405221,9221),(5,972431,811493,237821,233267,18443),
       (2,951557,910583,811493,455093,2531),(2,952691,455093,405221,111431,41381),(5,910583,476111,455291,111431,36887),(13,811493,810443,512579,232853,10343),
       (5,910583,810443,512579,232853,9221),(13,951557,810443,111431,106031,89189),(7,952691,476111,233267,89189,86573),(2,910583,381077,237821,111431,89189),
       (5,972431,910583,512579,89189,20261),(5,972431,455291,216431,103511,82763),(5,951557,442271,222863,106031,82781),(5,951557,910583,476111,216431,9221),
       (2,952691,455093,216431,106031,82763),(2,952691,910583,237821,216431,18443),(2,910583,476111,216431,106031,82781),(5,972431,476111,222863,216431,36887),
       (2,972431,476111,455093,106031,36887),(2,910583,442271,233267,106031,82781),(5,952691,455291,442271,233267,18443),(2,972431,455093,405221,111431,41381),
       (11,910583,455291,455093,216431,20261),(5,952691,455291,222863,103421,82781),(7,951557,810443,512579,405221,5171),(2,910583,442271,222863,103511,89189),
       (5,811493,810443,512579,237821,10343),(5,951557,910583,232853,111431,36887),(5,951557,455291,232853,222863,36887),(5,910583,810443,237821,233267,20261),
       (5,952691,476111,405221,222863,20261),(5,952691,811493,476111,111431,20261),(13,951557,476111,237821,89189,86573),(5,951557,442271,216431,106031,86573),
       (2,951557,455093,216431,103511,86573),(2,972431,952691,405221,216431,10343),(2,910583,442271,237821,106031,82763),(17,972431,910583,106031,103421,86573),
       (5,952691,810443,476111,442271,5171),(2,910583,476111,442271,216431,20261),(11,972431,910583,442271,232853,9221),(2,972431,811493,476111,216431,10343),
       (7,952691,442271,216431,103421,89189),(2,972431,910583,442271,233267,9221),(2,952691,951557,476111,106031,18443),(7,972431,910583,222863,103421,41381),
       (2,972431,455291,222863,103511,82781),(2,951557,455291,455093,232853,18443),(2,951557,512579,455093,103421,36887),(5,910583,476111,455093,232853,18443),
       (5,952691,810443,455291,233267,10343),(2,952691,455291,222863,106031,82781),(2,910583,476111,455093,233267,18443),(19,952691,476111,455291,222863,18443),
       (19,952691,811493,455093,233267,10343),(7,952691,951557,476111,381077,5171),(2,972431,952691,951557,476111,2027),(2,951557,811493,512579,233267,9221)]
      (by decide +kernel)
  have b47 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 1703452053404816885156380883 ≤ p ∧ p < 1811158729512927685378030799 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _
      [(2,910583,455093,222863,111431,82763),(5,910583,455093,222863,103511,89189),(5,952691,512579,237821,89189,82763),(2,952691,512579,237821,89189,82781),
       (2,972431,476111,442271,405221,10343),(5,972431,476111,216431,103511,82763),(5,972431,952691,442271,103421,20261),(2,952691,951557,106031,103421,86573),
       (17,952691,455093,216431,106031,86573),(2,952691,455291,216431,106031,86573),(5,910583,237821,232853,165527,103511),(2,952691,455291,232853,103421,82781),
       (2,951557,910583,811493,237821,5171),(11,972431,910583,810443,476111,2531),(5,951557,910583,111431,103511,86573),(5,952691,951557,222863,103511,41381),
       (2,972431,910583,237821,111431,36887),(2,972431,455291,237821,222863,36887),(11,972431,952691,455093,222863,9221),(5,951557,232853,222863,165527,106031),
       (2,951557,512579,405221,237821,18443),(11,952691,512579,405221,106031,41381),(5,972431,405221,233267,106031,89189),(5,972431,952691,512579,442271,4139),
       (11,910583,810443,512579,222863,10343),(5,972431,512579,237821,89189,82763),(5,972431,512579,476111,89189,41381),(17,951557,442271,233267,216431,41381),
       (5,972431,476111,216431,106031,82763),(2,972431,952691,237821,216431,18443),(5,972431,951557,111431,103421,82763),(23,952691,455093,237821,103511,82763),
       (5,972431,910583,476111,103421,20261),(5,910583,455291,442271,237821,20261),(2,972431,455291,222863,216431,41381),(5,972431,952691,455093,103511,20261),
       (2,951557,455093,222863,106031,86573),(2,910583,233267,232853,216431,82763),(13,910583,476111,232853,106031,82781),(11,972431,512579,405221,106031,41381),
       (5,952691,951557,811493,476111,2531),(5,910583,381077,232853,106031,103511),(2,952691,910583,111431,106031,86573),(5,952691,512579,476111,103511,36887),
       (2,952691,476111,455093,233267,18443),(5,972431,952691,233267,222863,18443),(2,910583,455093,232853,222863,41381),(5,951557,455291,222863,111431,82781),
       (5,910583,455093,233267,111431,82781),(2,910583,381077,222863,111431,103511),(2,972431,910583,512579,381077,5171),(5,972431,811493,106031,103511,103421),
       (5,972431,442271,237821,106031,82781),(5,972431,476111,455093,103511,41381),(2,951557,476111,232853,103421,82763),(5,972431,405221,237821,232853,41381),
       (7,952691,476111,232853,103421,82763),(2,952691,951557,111431,103421,86573),(2,972431,512579,165527,106031,103421),(11,952691,512579,216431,103421,82781),
       (5,910583,442271,233267,232853,41381),(7,972431,910583,476111,232853,9221),(2,952691,951557,910583,106031,10343),(7,952691,811493,476111,237821,10343)]
      (by decide +kernel)
  have b48 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 1811158729512927685378030799 ≤ p ∧ p < 1946999842542611015635944323 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _
      [(7,951557,455291,442271,233267,20261),(2,972431,381077,222863,106031,103511),(2,972431,952691,106031,103511,89189),(2,952691,951557,512579,106031,18443),
       (7,910583,476111,455093,111431,41381),(2,951557,910583,232853,222863,20261),(5,951557,405221,237821,111431,89189),(5,951557,811493,512579,222863,10343),
       (7,952691,512579,405221,111431,41381),(2,951557,512579,455291,111431,36887),(13,910583,811493,405221,165527,18443),(5,952691,810443,165527,86573,82781),
       (5,972431,442271,237821,103511,86573),(17,952691,811493,165527,86573,82763),(2,952691,810443,111431,103511,103421),(13,951557,910583,442271,232853,10343),
       (7,972431,476111,222863,103421,86573),(2,952691,951557,455291,216431,10343),(5,972431,476111,455093,216431,20261),(5,972431,455291,237821,106031,82781),
       (5,972431,952691,476111,103421,20261),(2,951557,232853,222863,216431,86573),(2,952691,951557,237821,232853,18443),(2,951557,442271,232853,106031,89189),
       (2,910583,512579,216431,106031,86573),(5,951557,442271,233267,106031,89189),(2,972431,910583,455093,222863,10343),(2,910583,455093,232853,111431,86573),
       (5,910583,512579,222863,103421,86573),(5,910583,237821,222863,216431,89189),(2,952691,476111,455291,222863,20261),(2,972431,910583,233267,222863,20261),
       (5,972431,910583,512579,111431,18443),(2,910583,405221,232853,106031,103421),(5,910583,810443,381077,165527,20261),(2,951557,476111,442271,232853,20261),
       (5,951557,455093,237821,106031,86573),(5,910583,237821,233267,216431,86573),(5,972431,476111,233267,106031,82763),(2,972431,455093,232853,111431,82781),
       (2,972431,951557,455093,111431,20261),(11,951557,455093,237821,103511,89189),(11,910583,476111,237821,222863,41381),(2,952691,455093,237821,222863,41381),
       (13,952691,455093,237821,111431,82763),(2,952691,951557,455291,222863,10343),(5,972431,455093,233267,222863,41381),(2,972431,455291,233267,222863,41381),
       (7,951557,233267,232853,165527,111431),(5,951557,810443,405221,165527,18443),(5,952691,233267,232853,222863,82781),(5,952691,512579,476111,111431,36887),
       (5,951557,455291,233267,106031,89189),(2,910583,442271,216431,106031,103421),(5,952691,811493,405221,165527,18443),(5,910583,442271,216431,106031,103511),
       (5,910583,512579,222863,111431,82763),(2,952691,405221,232853,103511,103421),(5,972431,476111,237821,106031,82781),(2,972431,455291,237821,111431,82763),
       (2,952691,476111,455291,455093,10343),(5,951557,237821,232853,222863,82781),(5,951557,476111,455093,232853,20261),(2,910583,512579,232853,103421,86573)]
      (by decide +kernel)
  have b49 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 1946999842542611015635944323 ≤ p ∧ p < 2207512579517560739023159727 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _
      [(2,952691,951557,237821,222863,20261),(7,951557,512579,222863,216431,41381),(2,951557,512579,216431,111431,82763),(2,952691,476111,455093,232853,20261),
       (5,910583,476111,233267,232853,41381),(5,951557,476111,216431,111431,89189),(2,910583,512579,216431,111431,86573),(2,951557,381077,233267,111431,103421),
       (2,972431,810443,405221,82763,36887),(13,952691,455291,237821,106031,89189),(5,972431,811493,810443,165527,9221),(2,952691,442271,381077,165527,36887),
       (5,972431,951557,455291,455093,5171),(2,951557,455093,237821,232853,41381),(2,972431,910583,237821,232853,20261),(7,952691,455093,237821,232853,41381),
       (13,972431,476111,232853,222863,41381),(2,972431,512579,232853,103511,82763),(2,952691,455093,237821,111431,86573),(5,972431,512579,216431,103421,89189),
       (5,972431,381077,232853,111431,103511),(5,952691,910583,512579,216431,10343),(2,952691,512579,476111,103511,41381),(2,952691,442271,216431,106031,103421),
       (19,910583,811493,381077,86573,41381),(2,951557,512579,455291,442271,10343),(2,972431,952691,951557,222863,5171),(2,951557,476111,232853,111431,86573),
       (2,972431,512579,237821,233267,36887),(2,952691,512579,233267,103511,86573),(2,972431,405221,381077,165527,41381),(2,972431,910583,381077,165527,18443),
       (2,952691,811493,405221,89189,36887),(19,972431,512579,237821,106031,82781),(2,972431,476111,233267,111431,86573),(7,951557,512579,476111,222863,20261),
       (2,952691,512579,233267,222863,41381),(11,951557,442271,233267,103511,103421),(5,910583,442271,381077,82781,82763),(2,952691,405221,381077,86573,82763),
       (2,952691,476111,381077,165527,36887),(5,910583,455291,237821,103511,103421),(2,910583,455291,232853,106031,103511),(5,910583,455291,216431,111431,106031),
       (2,972431,512579,233267,106031,86573),(2,951557,810443,405221,82763,41381),(5,951557,811493,810443,165527,10343),(13,952691,810443,405221,82763,41381),
       (5,951557,811493,455093,82781,36887),(2,952691,455291,405221,165527,36887),(2,910583,811493,165527,106031,82763),(7,952691,381077,216431,165527,82781),
       (7,910583,442271,232853,111431,103421),(2,952691,476111,222863,103511,103421),(5,972431,455291,222863,106031,103511),(5,951557,405221,381077,89189,82763),
       (2,952691,810443,442271,86573,36887),(5,952691,811493,442271,86573,36887),(2,910583,810443,165527,103511,86573),(2,951557,512579,476111,232853,20261),
       (2,952691,810443,232853,165527,36887),(5,972431,476111,216431,106031,103511),(2,952691,442271,237821,106031,103511),(2,952691,951557,381077,86573,36887)]
      (by decide +kernel)
  have b50 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 2207512579517560739023159727 ≤ p ∧ p < 2518413191243312294361420203 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _
      [(5,910583,476111,237821,103511,103421),(2,951557,455093,232853,106031,103511),(2,952691,233267,222863,216431,103421),(5,811493,810443,512579,89189,36887),
       (5,972431,910583,381077,89189,36887),(2,910583,455291,232853,111431,103511),(2,972431,442271,237821,106031,103511),(2,952691,951557,811493,82781,18443),
       (2,910583,442271,237821,111431,106031),(5,972431,952691,165527,89189,82781),(7,952691,455291,381077,165527,41381),(5,972431,476111,222863,106031,103511),
       (2,951557,405221,216431,165527,82781),(2,952691,405221,216431,165527,82763),(2,972431,476111,405221,165527,36887),(5,972431,811493,455291,86573,36887),
       (7,972431,952691,811493,82781,18443),(2,910583,455093,405221,165527,41381),(2,972431,455291,237821,106031,103511),(2,910583,381077,232853,165527,86573),
       (5,952691,381077,222863,165527,86573),(5,972431,952691,381077,89189,36887),(5,952691,455093,233267,111431,103421),(2,811493,810443,476111,405221,9221),
       (2,952691,910583,442271,82781,36887),(7,952691,810443,165527,103421,89189),(2,951557,811493,222863,82781,82763),(2,910583,811493,222863,86573,82781),
       (2,952691,811493,165527,103421,89189),(2,910583,811493,216431,89189,82781),(2,951557,381077,237821,165527,82763),(2,972431,951557,381077,165527,20261),
       (5,972431,455093,233267,111431,103421),(5,952691,233267,232853,222863,103421),(5,952691,442271,405221,381077,18443),(5,972431,810443,165527,111431,82763),
       (2,910583,455291,405221,86573,82781),(2,951557,810443,512579,165527,18443),(5,951557,810443,512579,82781,36887),(2,972431,455093,381077,86573,82763),
       (5,952691,237821,232853,216431,106031),(2,952691,237821,233267,222863,103511),(5,910583,455093,381077,89189,86573),(2,952691,512579,233267,103511,103421),
       (2,952691,810443,405221,106031,36887),(2,972431,810443,455093,82781,41381),(2,951557,810443,405221,381077,10343),(2,951557,405221,233267,165527,82781),
       (2,910583,811493,232853,86573,82763),(5,951557,455093,405221,381077,18443),(5,910583,810443,381077,106031,41381),(2,951557,811493,455093,381077,9221),
       (5,952691,811493,455093,381077,9221),(2,972431,476111,232853,111431,103511),(5,952691,442271,216431,165527,82763),(11,952691,811493,810443,216431,9221),
       (5,972431,910583,165527,103421,82781),(7,910583,810443,455291,405221,9221),(11,951557,455093,405221,86573,82763),(2,972431,951557,810443,82781,20261),
       (2,951557,442271,405221,89189,82763),(2,952691,810443,476111,82763,41381),(2,972431,952691,810443,82763,20261),(2,910583,476111,405221,86573,82781)]
      (by decide +kernel)
  have b51 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 2518413191243312294361420203 ≤ p ∧ p < 2752247918109445721910503423 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _
      [(2,952691,810443,381077,103421,41381),(2,951557,910583,455093,86573,36887),(5,952691,951557,455093,165527,18443),(2,952691,455291,405221,86573,82781),
       (2,972431,811493,810443,476111,4139),(5,972431,811493,216431,89189,82763),(5,910583,455093,381077,216431,36887),(5,972431,811493,455093,381077,9221),
       (2,951557,405221,381077,233267,36887),(2,952691,811493,381077,232853,18443),(7,910583,810443,222863,89189,86573),(5,952691,910583,810443,89189,20261),
       (5,952691,811493,222863,89189,82763),(13,952691,811493,165527,111431,89189),(2,951557,512579,381077,82781,82763),(2,952691,476111,381077,89189,82781),
       (2,972431,951557,810443,165527,10343),(13,952691,951557,165527,103511,82781),(2,952691,910583,216431,165527,41381),(2,972431,952691,811493,165527,10343),
       (11,910583,811493,442271,381077,10343),(5,952691,810443,476111,381077,9221),(13,910583,512579,405221,165527,41381),(5,910583,810443,476111,89189,41381),
       (5,910583,811493,237821,89189,82781),(2,910583,811493,512579,82781,41381),(2,972431,811493,222863,89189,82781),(5,972431,237821,232853,216431,111431),
       (2,972431,237821,233267,232853,103421),(2,910583,811493,476111,405221,9221),(2,952691,810443,237821,86573,82781),(2,972431,811493,232853,86573,82763),
       (2,910583,455291,216431,165527,89189),(2,972431,910583,455291,89189,36887),(5,951557,811493,381077,222863,20261),(2,910583,811493,233267,89189,86573),
       (5,972431,811493,442271,103421,36887),(2,952691,442271,232853,165527,82763),(11,972431,810443,476111,86573,41381),(5,951557,810443,442271,381077,10343),
       (5,952691,455093,216431,165527,86573),(2,951557,811493,405221,233267,18443),(2,910583,476111,442271,381077,18443),(5,952691,910583,442271,381077,9221),
       (17,910583,455093,237821,165527,82763),(7,952691,455291,455093,82781,82763),(5,910583,455291,381077,103511,82781),(2,972431,910583,811493,455291,4139),
       (2,951557,810443,476111,89189,41381),(5,952691,951557,405221,89189,41381),(2,910583,476111,405221,381077,20261),(5,952691,455093,405221,381077,20261),
       (5,951557,910583,381077,222863,18443),(5,951557,910583,476111,89189,36887),(19,951557,455291,381077,222863,36887),(5,952691,810443,405221,216431,20261),
       (7,910583,811493,455291,442271,9221),(2,952691,512579,237821,111431,106031),(13,910583,811493,232853,216431,36887),(2,972431,810443,442271,381077,10343),
       (2,972431,810443,405221,233267,18443),(2,952691,810443,455093,106031,36887),(5,910583,810443,233267,216431,36887),(2,952691,811493,222863,216431,36887)]
      (by decide +kernel)
  have b52 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 2752247918109445721910503423 ≤ p ∧ p < 2952080610363822229993747283 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _
      [(5,972431,910583,442271,381077,9221),(5,951557,442271,381077,233267,36887),(5,951557,455093,232853,165527,82781),(5,951557,910583,810443,381077,5171),
       (2,952691,951557,165527,103421,89189),(7,952691,951557,165527,111431,82781),(2,952691,910583,476111,165527,20261),(11,910583,381077,233267,165527,103421),
       (5,952691,910583,811493,381077,5171),(5,952691,455291,455093,381077,18443),(5,910583,455291,455093,89189,82763),(11,910583,512579,405221,89189,82763),
       (2,952691,810443,165527,106031,103421),(2,910583,810443,442271,232853,18443),(7,952691,810443,455291,216431,18443),(5,972431,811493,455093,106031,36887),
       (2,952691,811493,476111,103511,36887),(2,910583,405221,222863,165527,103511),(2,972431,455291,232853,165527,82763),(5,951557,455093,381077,103421,82763),
       (5,910583,476111,237821,165527,82781),(2,972431,951557,910583,82781,20261),(13,952691,476111,455093,82781,82763),(2,952691,476111,455291,82781,82763),
       (5,910583,455291,442271,381077,20261),(2,972431,810443,232853,89189,86573),(5,951557,405221,381077,233267,41381),(2,952691,455093,381077,232853,36887),
       (13,952691,910583,381077,232853,18443),(2,910583,381077,233267,165527,106031),(2,952691,455291,222863,165527,89189),(2,951557,810443,216431,103511,82763),
       (2,972431,810443,476111,103421,36887),(5,972431,810443,476111,103511,36887),(23,972431,952691,811493,103421,18443),(13,910583,810443,455291,103421,41381),
       (5,951557,810443,455093,111431,36887),(5,952691,810443,405221,111431,41381),(5,910583,455291,405221,232853,36887),(5,910583,810443,222863,106031,82763),
       (2,952691,810443,455093,111431,36887),(5,910583,455093,405221,233267,36887),(5,952691,811493,455093,222863,18443),(2,952691,951557,232853,82781,82763),
       (5,952691,476111,232853,165527,82781),(5,951557,910583,233267,86573,82763),(5,952691,381077,222863,216431,82781),(5,910583,476111,455093,89189,82763),
       (2,972431,455291,222863,165527,89189),(2,972431,811493,216431,103421,82781),(2,952691,910583,512579,89189,36887),(5,952691,910583,442271,103511,36887),
       (2,972431,951557,810443,106031,18443),(5,951557,811493,476111,216431,18443),(5,972431,810443,476111,106031,36887),(2,952691,811493,476111,216431,18443),
       (2,952691,811493,442271,233267,18443),(2,910583,811493,232853,103421,82763),(5,951557,811493,222863,103421,82781),(5,951557,910583,455093,405221,9221),
       (2,951557,910583,455291,405221,9221),(2,972431,811493,405221,111431,41381),(5,972431,810443,455291,111431,36887),(2,910583,810443,476111,455291,9221)]
      (by decide +kernel)
  have b53 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 2952080610363822229993747283 ≤ p ∧ p < 3124081080367646803640388323 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _
      [(2,952691,811493,165527,111431,103511),(5,972431,811493,455093,222863,18443),(2,972431,951557,910583,86573,20261),(5,952691,951557,455093,86573,41381),
       (5,811493,810443,512579,216431,20261),(2,910583,810443,233267,232853,36887),(5,951557,455093,381077,103511,86573),(2,951557,442271,381077,111431,82781),
       (2,952691,476111,455093,86573,82781),(5,972431,952691,405221,381077,10343),(2,972431,952691,233267,82781,82763),(2,972431,476111,455291,381077,18443),
       (2,951557,381077,232853,165527,106031),(2,972431,910583,455093,89189,41381),(5,951557,512579,222863,165527,82781),(5,910583,381077,232853,165527,111431),
       (2,972431,442271,405221,103421,82781),(5,951557,455093,405221,103421,82763),(2,910583,810443,237821,103421,82781),(5,952691,810443,455291,103421,41381),
       (5,972431,810443,165527,111431,103511),(2,972431,910583,810443,103511,20261),(7,952691,455093,405221,103511,82763),(11,972431,455291,455093,405221,18443),
       (5,972431,910583,455291,405221,9221),(2,972431,810443,405221,232853,20261),(5,951557,810443,237821,222863,36887),(2,972431,381077,237821,165527,103421),
       (5,972431,810443,405221,233267,20261),(2,951557,811493,237821,222863,36887),(5,952691,455291,405221,232853,36887),(2,910583,810443,222863,106031,86573),
       (2,972431,476111,455093,86573,82781),(2,952691,405221,222863,165527,106031),(2,910583,810443,237821,233267,36887),(5,952691,811493,237821,222863,36887),
       (2,952691,951557,381077,106031,41381),(2,951557,442271,381077,106031,89189),(2,952691,512579,442271,381077,18443),(2,910583,811493,222863,111431,82763),
       (5,972431,951557,165527,111431,89189),(2,910583,476111,381077,111431,82763),(19,910583,512579,381077,103511,82781),(2,952691,455291,381077,103421,89189),
       (2,972431,810443,216431,103511,86573),(13,952691,811493,216431,106031,86573),(2,951557,811493,232853,103421,82781),(5,952691,405221,232853,165527,103511),
       (5,972431,951557,810443,222863,9221),(5,972431,810443,165527,111431,106031),(2,951557,910583,476111,405221,9221),(7,952691,810443,476111,455093,9221),
       (2,951557,811493,216431,103511,89189),(5,952691,811493,233267,103421,82763),(5,972431,381077,232853,216431,82763),(5,952691,476111,237821,165527,86573),
       (2,972431,455093,381077,106031,86573),(13,952691,442271,381077,233267,41381),(2,951557,512579,232853,165527,82781),(2,972431,455291,381077,103421,89189),
       (2,972431,455093,381077,103511,89189),(7,952691,512579,232853,165527,82781),(31,972431,951557,512579,89189,36887),(2,951557,910583,381077,233267,20261)]
      (by decide +kernel)
  have b54 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 3124081080367646803640388323 ≤ p ∧ p < 3365126559069262188835015259 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _
      [(2,952691,381077,233267,222863,82763),(2,910583,512579,455291,89189,82763),(7,910583,810443,237821,216431,41381),(2,952691,810443,237821,103421,82781),
       (7,972431,810443,455093,216431,20261),(5,972431,951557,811493,103421,20261),(7,910583,476111,405221,103511,86573),(5,972431,910583,476111,405221,9221),
       (5,972431,952691,455291,405221,9221),(5,910583,476111,442271,222863,36887),(2,951557,811493,232853,106031,82763),(2,952691,810443,233267,106031,82781),
       (5,910583,811493,455291,455093,10343),(2,951557,810443,455093,222863,20261),(13,952691,811493,222863,111431,82781),(2,910583,381077,237821,232853,82763),
       (2,972431,910583,381077,232853,20261),(2,910583,381077,237821,216431,89189),(5,972431,951557,811493,512579,4139),(2,972431,455093,442271,405221,20261),
       (5,910583,476111,216431,165527,103511),(2,910583,442271,222863,216431,82781),(2,952691,910583,442271,405221,10343),(2,951557,810443,232853,216431,41381),
       (2,972431,455291,455093,216431,36887),(13,910583,381077,233267,222863,89189),(5,951557,810443,216431,111431,86573),(2,952691,810443,216431,111431,86573),
       (2,952691,810443,476111,106031,41381),(2,952691,476111,405221,106031,82763),(2,951557,455291,405221,222863,41381),(2,910583,455093,222863,165527,106031),
       (2,910583,811493,455291,237821,20261),(5,952691,811493,455291,111431,41381),(7,972431,512579,381077,103421,82763),(5,951557,811493,512579,111431,36887),
       (2,972431,512579,381077,103511,82763),(5,972431,512579,381077,103511,82781),(13,972431,455291,381077,233267,41381),(2,952691,811493,512579,111431,36887),
       (2,910583,811493,512579,233267,18443),(2,952691,512579,233267,165527,86573),(2,952691,951557,512579,381077,9221),(2,951557,455093,442271,103421,82763),
       (2,910583,476111,442271,103421,82763),(2,972431,811493,455291,442271,10343),(5,951557,476111,405221,103421,86573),(7,972431,405221,222863,216431,86573),
       (5,952691,476111,405221,216431,41381),(5,910583,476111,216431,165527,106031),(2,972431,810443,233267,103511,86573),(7,972431,811493,216431,111431,86573),
       (5,952691,455093,222863,165527,103421),(2,972431,455291,455093,405221,20261),(11,951557,810443,232853,111431,82763),(2,910583,455093,233267,165527,103511),
       (5,952691,455291,222863,165527,103511),(5,951557,810443,476111,222863,20261),(2,910583,512579,405221,106031,82763),(2,910583,381077,237821,233267,86573),
       (5,972431,910583,512579,89189,41381),(2,972431,442271,405221,232853,41381),(5,951557,910583,442271,106031,41381),(5,952691,951557,811493,442271,5171)]
      (by decide +kernel)
  have b55 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 3365126559069262188835015259 ≤ p ∧ p < 3586198011707458840538922683 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _
      [(2,952691,442271,233267,165527,103421),(2,972431,952691,811493,216431,10343),(2,951557,455291,455093,103421,82763),(2,951557,512579,405221,103421,82763),
       (2,972431,910583,405221,232853,20261),(2,972431,810443,512579,405221,10343),(17,951557,405221,381077,111431,103421),(5,951557,910583,512579,103421,36887),
       (2,952691,476111,455093,405221,20261),(2,972431,910583,232853,222863,36887),(5,952691,476111,405221,222863,41381),(5,972431,811493,512579,405221,10343),
       (2,972431,811493,232853,103511,89189),(5,951557,910583,455093,233267,18443),(2,972431,810443,233267,103511,89189),(5,972431,811493,455291,233267,20261),
       (5,972431,512579,442271,381077,20261),(2,952691,811493,232853,106031,89189),(2,910583,455093,222863,165527,111431),(2,910583,810443,216431,103511,103421),
       (5,972431,512579,232853,165527,89189),(7,951557,512579,381077,103421,89189),(5,951557,455093,442271,103421,86573),(5,972431,952691,810443,442271,5171),
       (2,972431,442271,233267,165527,103421),(11,951557,810443,476111,455093,10343),(2,972431,455291,405221,232853,41381),(2,951557,910583,232853,103511,82781),
       (5,952691,455093,405221,237821,41381),(2,951557,810443,476111,455291,10343),(2,910583,442271,232853,222863,82763),(2,951557,910583,216431,103421,89189),
       (2,972431,476111,455093,405221,20261),(2,972431,455093,405221,111431,86573),(5,972431,455291,455093,232853,36887),(5,972431,951557,910583,222863,9221),
       (2,972431,952691,455093,111431,36887),(7,972431,512579,405221,232853,36887),(5,952691,951557,232853,222863,36887),(2,951557,405221,381077,111431,106031),
       (2,952691,811493,476111,232853,20261),(7,910583,455291,455093,111431,82781),(17,910583,811493,216431,106031,103421),(2,972431,951557,476111,216431,18443),
       (2,952691,442271,222863,216431,86573),(5,951557,910583,237821,103421,82781),(5,972431,455093,405221,237821,41381),(7,951557,455291,237821,165527,103511),
       (13,910583,442271,237821,222863,82781),(19,972431,910583,455093,216431,20261),(2,972431,910583,222863,216431,41381),(2,972431,910583,455291,216431,20261),
       (5,972431,442271,222863,165527,111431),(5,952691,455291,455093,216431,41381),(11,972431,910583,455093,106031,41381),(2,972431,910583,455291,237821,18443),
       (2,910583,476111,455291,442271,20261),(5,952691,455291,455093,442271,20261),(2,910583,233267,232853,216431,165527),(5,951557,512579,455093,216431,36887),
       (7,952691,910583,232853,106031,82781),(2,952691,811493,476111,237821,20261),(2,952691,910583,233267,106031,82781),(2,910583,455291,222863,216431,89189)]
      (by decide +kernel)
  have b56 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 3586198011707458840538922683 ≤ p ∧ p < 3885037598946403168759560527 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _
      [(2,972431,951557,216431,103421,86573),(5,972431,951557,442271,237821,18443),(2,972431,442271,222863,216431,86573),(7,951557,910583,455093,442271,10343),
       (2,972431,910583,476111,103511,41381),(2,972431,455291,442271,111431,82781),(2,952691,951557,232853,103421,82763),(2,952691,455291,232853,216431,82763),
       (5,972431,405221,237821,233267,82763),(2,972431,951557,222863,106031,82763),(2,951557,442271,233267,165527,111431),(5,910583,476111,233267,216431,82763),
       (2,952691,455093,233267,216431,82763),(5,952691,910583,233267,103421,86573),(7,952691,455291,455093,106031,86573),(2,910583,442271,233267,222863,86573),
       (5,972431,910583,233267,106031,82763),(2,910583,442271,233267,216431,89189),(2,972431,952691,910583,233267,9221),(2,951557,455291,455093,103511,89189),
       (2,972431,910583,455291,222863,20261),(5,910583,405221,237821,232853,89189),(2,972431,405221,232853,222863,89189),(2,951557,811493,216431,106031,103421),
       (2,952691,810443,222863,103511,103421),(5,972431,951557,222863,216431,41381),(2,951557,476111,455093,442271,20261),(2,972431,910583,476111,237821,18443),
       (17,972431,951557,233267,103511,82781),(2,952691,512579,442271,103511,82781),(2,972431,910583,233267,103511,86573),(7,972431,951557,233267,232853,36887),
       (2,910583,381077,232853,222863,103421),(2,910583,455291,233267,232853,82763),(31,951557,455291,222863,216431,89189),(5,910583,455291,233267,232853,82781),
       (2,910583,512579,455291,237821,36887),(2,910583,811493,512579,476111,10343),(2,952691,810443,512579,233267,20261),(2,951557,811493,512579,233267,20261),
       (5,972431,952691,476111,103421,41381),(2,972431,476111,455291,216431,41381),(5,972431,476111,455093,442271,20261),(2,972431,455291,442271,111431,86573),
       (2,972431,476111,455291,103511,86573),(2,972431,512579,442271,103511,82781),(7,952691,811493,222863,106031,103421),(2,952691,476111,232853,216431,82763),
       (2,951557,476111,381077,106031,103421),(5,952691,476111,233267,216431,82763),(5,972431,952691,476111,233267,18443),(2,951557,455291,455093,111431,86573),
       (2,952691,455093,237821,222863,82781),(2,952691,455093,381077,111431,103421),(2,910583,476111,455291,111431,86573),(2,951557,810443,512579,237821,20261),
       (11,952691,512579,476111,405221,20261),(2,951557,512579,476111,222863,36887),(5,952691,405221,222863,216431,103421),(5,972431,952691,910583,442271,5171),
       (2,972431,476111,232853,216431,82763),(11,910583,476111,237821,216431,86573),(7,952691,442271,237821,216431,89189),(2,952691,476111,442271,111431,86573)]
      (by decide +kernel)
  have b57 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 3885037598946403168759560527 ≤ p ∧ p < 4282750352088443212657744619 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _
      [(5,972431,910583,237821,111431,82781),(2,951557,910583,476111,455291,10343),(2,972431,455093,381077,111431,103421),(5,972431,952691,455093,111431,41381),
       (5,951557,512579,232853,165527,103511),(2,951557,910583,232853,111431,86573),(2,910583,512579,232853,216431,82763),(2,951557,512579,216431,165527,111431),
       (2,951557,512579,455093,237821,36887),(2,952691,512579,232853,165527,103511),(2,972431,951557,512579,111431,36887),(2,951557,455093,233267,216431,89189),
       (2,952691,951557,512579,455093,9221),(2,952691,512579,233267,165527,103421),(17,952691,951557,233267,111431,82781),(2,952691,811493,512579,476111,10343),
       (2,910583,476111,233267,216431,89189),(2,910583,512579,381077,106031,103511),(2,972431,455093,405221,106031,103421),(5,972431,952691,237821,103511,86573),
       (5,952691,810443,233267,106031,103511),(2,910583,810443,233267,111431,103421),(7,910583,455093,405221,111431,106031),(2,951557,455291,237821,232853,82763),
       (5,951557,476111,237821,222863,82763),(2,972431,951557,232853,111431,82781),(7,952691,512579,476111,103421,82781),(2,910583,476111,237821,233267,82763),
       (5,910583,455291,237821,233267,86573),(11,910583,442271,237821,233267,89189),(11,951557,381077,233267,222863,106031),(2,972431,810443,232853,106031,103511),
       (2,972431,811493,232853,106031,103421),(2,951557,811493,237821,106031,103511),(2,972431,476111,233267,216431,86573),(2,952691,476111,455093,237821,41381),
       (2,910583,811493,233267,111431,106031),(5,952691,381077,232853,216431,111431),(2,952691,381077,233267,216431,111431),(2,952691,476111,233267,216431,89189),
       (5,910583,512579,237821,222863,82781),(5,972431,455291,232853,222863,89189),(2,972431,910583,512579,222863,20261),(2,952691,405221,237821,216431,103421),
       (5,972431,405221,232853,216431,103511),(2,972431,442271,405221,111431,106031),(5,951557,910583,222863,103511,103421),(2,951557,512579,476111,103421,86573),
       (5,951557,512579,476111,442271,20261),(2,972431,951557,237821,106031,89189),(5,972431,512579,455093,106031,86573),(5,951557,512579,442271,233267,41381),
       (2,952691,381077,237821,233267,103421),(5,972431,455093,442271,103511,103421),(5,952691,910583,512579,232853,20261),(2,951557,512579,455093,106031,89189),
       (2,910583,512579,381077,111431,106031),(2,951557,810443,237821,111431,103421),(13,972431,405221,232853,222863,103511),(2,951557,811493,237821,111431,103511),
       (2,972431,455291,405221,111431,106031),(2,952691,910583,222863,106031,103421),(5,972431,811493,233267,111431,103421),(5,972431,952691,476111,237821,20261)]
      (by decide +kernel)
  have b58 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 4282750352088443212657744619 ≤ p ∧ p < 4925797605138004522616441447 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _
      [(2,972431,951557,232853,111431,89189),(2,952691,512579,455093,232853,41381),(5,951557,910583,810443,82781,36887),(2,951557,442271,222863,216431,106031),
       (2,910583,476111,222863,216431,103421),(17,972431,512579,442271,237821,41381),(5,952691,476111,237821,233267,86573),(5,972431,951557,512579,111431,41381),
       (2,951557,512579,232853,222863,86573),(5,972431,910583,811493,82781,36887),(11,951557,442271,381077,165527,82763),(2,910583,442271,237821,216431,106031),
       (13,952691,442271,381077,165527,82781),(17,910583,442271,237821,222863,103421),(5,952691,910583,237821,103511,103421),(2,952691,512579,455291,111431,89189),
       (2,951557,405221,237821,233267,103511),(5,952691,512579,237821,232853,82763),(2,951557,512579,237821,233267,82781),(2,951557,381077,237821,233267,111431),
       (17,972431,476111,233267,232853,89189),(5,952691,442271,237821,216431,103421),(5,951557,442271,232853,216431,106031),(5,972431,512579,455093,111431,89189),
       (5,972431,455291,442271,111431,103511),(17,951557,455291,381077,165527,82763),(19,951557,455291,233267,216431,103421),(2,951557,910583,381077,82781,82763),
       (5,952691,476111,455291,106031,103511),(2,951557,405221,237821,233267,106031),(2,972431,405221,233267,222863,111431),(2,972431,442271,237821,216431,103511),
       (5,972431,951557,811493,165527,18443),(5,951557,512579,442271,103511,103421),(2,972431,442271,232853,222863,103511),(7,972431,951557,233267,103511,103421),
       (2,972431,476111,455291,106031,103421),(2,972431,455093,442271,111431,106031),(2,951557,910583,811493,89189,36887),(2,952691,910583,233267,111431,103421),
       (2,952691,810443,442271,165527,41381),(7,951557,810443,381077,216431,36887),(5,972431,810443,405221,89189,82763),(5,951557,811493,222863,165527,82763),
       (2,972431,512579,442271,103511,103421),(11,910583,442271,237821,232853,106031),(5,951557,512579,442271,106031,103421),(5,951557,910583,381077,86573,82781),
       (5,951557,910583,237821,111431,103511),(2,952691,910583,237821,111431,103511),(2,952691,455291,237821,222863,103511),(2,952691,512579,455291,103511,103421),
       (5,952691,910583,233267,111431,106031),(2,910583,455093,405221,165527,86573),(2,952691,810443,455291,82781,82763),(2,952691,810443,405221,89189,86573),
       (5,972431,442271,233267,232853,103421),(5,972431,952691,237821,106031,103421),(2,811493,810443,476111,89189,86573),(5,910583,811493,222863,165527,89189),
       (7,952691,455093,232853,216431,111431),(5,951557,910583,381077,89189,82781),(7,910583,512579,233267,216431,103511),(5,951557,810443,232853,165527,82763)]
      (by decide +kernel)
  have b59 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 4925797605138004522616441447 ≤ p ∧ p < 5670222361228174139477860187 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _
      [(5,951557,810443,222863,165527,86573),(7,952691,811493,222863,165527,86573),(7,952691,455291,405221,381077,36887),(2,951557,455291,237821,233267,103421),
       (5,952691,476111,237821,222863,103421),(2,910583,476111,237821,216431,111431),(2,910583,512579,232853,216431,106031),(2,952691,233267,232853,222863,216431),
       (5,952691,455093,233267,232853,106031),(5,972431,442271,405221,165527,86573),(7,972431,952691,442271,165527,36887),(5,910583,476111,233267,222863,111431),
       (2,951557,476111,405221,165527,82781),(11,972431,811493,232853,165527,82763),(2,951557,442271,405221,165527,89189),(5,910583,405221,381077,216431,82763),
       (2,910583,811493,442271,381077,20261),(2,972431,952691,381077,86573,82781),(2,952691,810443,381077,233267,36887),(5,951557,476111,237821,222863,106031),
       (13,952691,512579,442271,111431,106031),(2,951557,512579,455093,111431,103421),(5,972431,810443,455093,86573,82763),(11,972431,811493,381077,233267,36887),
       (2,910583,810443,455093,89189,86573),(5,910583,810443,381077,111431,82781),(2,972431,455093,237821,232853,106031),(17,972431,512579,455291,111431,103511),
       (11,910583,237821,233267,232853,222863),(2,951557,810443,455093,405221,18443),(7,910583,810443,405221,106031,82781),(13,952691,910583,810443,405221,9221),
       (5,951557,910583,811493,405221,9221),(2,951557,811493,455291,405221,18443),(2,972431,811493,810443,222863,18443),(2,972431,810443,476111,381077,18443),
       (5,972431,910583,810443,89189,41381),(5,972431,811493,455093,89189,82781),(7,910583,811493,455093,216431,36887),(7,951557,442271,405221,381077,41381),
       (2,952691,811493,405221,232853,36887),(2,811493,810443,476111,233267,36887),(2,951557,512579,405221,165527,82781),(2,951557,476111,405221,165527,89189),
       (5,952691,811493,455093,381077,20261),(5,972431,512579,381077,165527,86573),(5,972431,455291,237821,232853,111431),(5,972431,811493,405221,103421,82781),
       (2,951557,910583,442271,86573,82781),(5,951557,442271,381077,165527,103511),(2,910583,810443,381077,237821,41381),(2,972431,810443,455093,381077,20261),
       (2,952691,910583,222863,165527,86573),(5,972431,811493,512579,82781,82763),(7,951557,810443,512579,381077,18443),(5,952691,512579,405221,381077,36887),
       (2,910583,442271,405221,165527,103511),(2,972431,476111,233267,232853,111431),(5,910583,810443,476111,216431,36887),(5,952691,811493,455093,216431,36887),
       (2,952691,811493,455291,216431,36887),(2,952691,476111,442271,381077,36887),(5,910583,811493,455291,455093,18443),(13,952691,910583,455291,86573,82781)]
      (by decide +kernel)
  have b60 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 5670222361228174139477860187 ≤ p ∧ p < 6298475987574478904638441799 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _
      [(2,952691,810443,381077,232853,41381),(2,972431,512579,237821,216431,111431),(2,951557,810443,405221,106031,86573),(2,951557,810443,405221,111431,82781),
       (2,811493,810443,512579,103421,82781),(5,972431,455291,455093,165527,86573),(5,972431,910583,381077,103421,82763),(7,811493,810443,476111,455291,20261),
       (2,972431,910583,442271,89189,82763),(2,972431,455291,381077,165527,103511),(5,972431,910583,381077,103511,82781),(2,952691,951557,811493,381077,10343),
       (2,952691,951557,455093,381077,18443),(2,972431,405221,381077,233267,82781),(5,951557,811493,512579,89189,82781),(2,952691,811493,442271,103511,82763),
       (2,972431,442271,381077,216431,82763),(2,952691,811493,476111,216431,36887),(11,951557,910583,810443,405221,10343),(2,972431,810443,455093,405221,20261),
       (2,910583,811493,810443,476111,10343),(2,972431,910583,405221,222863,36887),(2,972431,951557,233267,165527,82763),(7,910583,442271,381077,232853,82763),
       (11,952691,512579,442271,165527,82763),(2,952691,910583,381077,103421,86573),(2,811493,810443,512579,476111,18443),(11,910583,442271,381077,222863,86573),
       (2,952691,442271,381077,165527,111431),(2,910583,512579,455291,381077,36887),(5,972431,811493,442271,103511,82781),(2,951557,810443,476111,442271,18443),
       (5,951557,810443,455093,103421,82781),(2,952691,810443,455291,103421,82763),(2,952691,910583,405221,103421,82781),(11,910583,442271,405221,222863,82781),
       (5,951557,811493,455291,103511,82763),(2,972431,476111,455291,165527,86573),(5,972431,455093,381077,216431,82763),(2,951557,810443,455291,233267,36887),
       (2,951557,512579,455291,165527,82763),(5,910583,381077,237821,222863,165527),(2,910583,512579,381077,165527,103511),(2,910583,455093,381077,233267,82781),
       (2,951557,810443,442271,103421,86573),(5,951557,442271,405221,216431,82763),(2,972431,811493,455291,103421,82781),(2,972431,811493,455291,103511,82763),
       (5,972431,811493,455291,103511,82781),(2,972431,512579,237821,233267,111431),(2,952691,811493,232853,165527,103421),(5,972431,810443,222863,165527,106031),
       (2,910583,810443,442271,106031,89189),(2,972431,952691,811493,111431,36887),(5,811493,810443,512579,106031,86573),(2,951557,442271,381077,216431,89189),
       (11,951557,442271,381077,233267,82763),(7,972431,455093,381077,222863,82763),(5,972431,952691,455093,89189,82763),(2,972431,811493,232853,165527,103421),
       (5,951557,810443,455291,442271,20261),(2,972431,810443,222863,216431,82781),(2,952691,811493,237821,165527,103421),(2,910583,811493,237821,216431,82781)]
      (by decide +kernel)
  have b61 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 6298475987574478904638441799 ≤ p ∧ p < 6690744727841509252256374403 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _
      [(7,952691,810443,476111,103511,82763),(2,952691,442271,405221,222863,82763),(5,951557,811493,442271,111431,82763),(5,951557,811493,476111,103511,82763),
       (5,952691,810443,381077,103511,103421),(5,910583,405221,381077,216431,103511),(2,951557,811493,455291,442271,20261),(2,972431,910583,810443,476111,9221),
       (23,972431,810443,476111,455291,18443),(5,951557,810443,232853,165527,106031),(2,972431,811493,455093,106031,82781),(17,910583,811493,476111,442271,20261),
       (2,952691,811493,455093,442271,20261),(2,951557,811493,442271,103511,89189),(5,951557,810443,476111,232853,36887),(5,952691,811493,232853,165527,106031),
       (2,952691,951557,810443,233267,18443),(2,951557,810443,222863,165527,111431),(2,910583,811493,810443,512579,10343),(2,910583,810443,233267,222863,82781),
       (2,951557,455291,381077,232853,82763),(2,951557,910583,381077,111431,86573),(5,952691,455291,381077,232853,82763),(7,952691,951557,476111,89189,82763),
       (2,952691,455291,381077,232853,82781),(2,910583,476111,381077,233267,82763),(2,972431,512579,455291,381077,36887),(5,972431,951557,810443,103511,41381),
       (5,972431,810443,476111,103421,82781),(5,972431,442271,405221,222863,82781),(2,972431,811493,455093,216431,41381),(2,972431,811493,381077,103511,103421),
       (5,972431,811493,442271,111431,82781),(5,972431,811493,476111,103511,82781),(5,952691,951557,476111,405221,18443),(7,952691,810443,476111,106031,82763),
       (2,952691,810443,476111,106031,82781),(5,951557,810443,455291,111431,82781),(5,972431,810443,222863,165527,111431),(2,910583,455093,405221,222863,86573),
       (5,910583,810443,512579,103511,82763),(2,952691,810443,455093,103421,89189),(5,910583,811493,237821,165527,111431),(2,951557,910583,405221,103511,89189),
       (11,952691,810443,455291,111431,82763),(2,972431,910583,512579,86573,82763),(2,972431,951557,455291,89189,86573),(23,910583,512579,442271,381077,41381),
       (2,951557,910583,442271,103511,82763),(2,951557,405221,237821,216431,165527),(5,951557,442271,405221,232853,82781),(5,951557,810443,442271,111431,86573),
       (2,951557,811493,476111,216431,41381),(2,952691,810443,476111,442271,20261),(2,952691,811493,237821,216431,82781),(5,972431,910583,405221,111431,82781),
       (5,910583,455291,222863,216431,165527),(13,951557,910583,455291,455093,18443),(2,951557,405221,232853,222863,165527),(17,972431,910583,811493,111431,41381),
       (7,910583,810443,233267,232853,82781),(2,952691,811493,512579,455291,18443),(5,951557,455291,381077,232853,86573),(2,952691,455291,381077,232853,86573)]
      (by decide +kernel)
  have b62 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 6690744727841509252256374403 ≤ p ∧ p < 7211261396690348604577269647 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _
      [(2,951557,810443,405221,103511,103421),(7,972431,811493,442271,111431,86573),(2,952691,476111,455093,442271,36887),(2,951557,405221,381077,216431,106031),
       (2,951557,811493,476111,106031,86573),(13,952691,811493,476111,106031,86573),(2,951557,810443,455291,232853,41381),(2,972431,810443,232853,222863,82763),
       (7,951557,476111,405221,165527,111431),(5,952691,405221,237821,222863,165527),(2,952691,810443,512579,103421,82763),(5,952691,512579,405221,165527,103421),
       (7,952691,810443,237821,222863,82781),(13,952691,810443,476111,455093,20261),(2,952691,811493,455291,232853,41381),(2,952691,951557,910583,222863,18443),
       (2,952691,811493,476111,455093,20261),(11,952691,811493,476111,222863,41381),(5,972431,512579,381077,216431,82781),(5,952691,512579,442271,381077,41381),
       (5,951557,455291,381077,232853,89189),(5,951557,910583,442271,103511,86573),(7,910583,476111,442271,216431,82763),(5,952691,476111,405221,216431,86573),
       (2,952691,951557,476111,216431,36887),(2,972431,952691,951557,106031,36887),(5,972431,405221,237821,222863,165527),(2,972431,910583,405221,232853,41381),
       (7,972431,810443,237821,222863,82781),(2,910583,476111,405221,237821,82781),(5,972431,910583,476111,405221,20261),(5,972431,952691,405221,111431,82781),
       (5,972431,952691,455291,405221,20261),(5,952691,810443,512579,106031,82763),(2,972431,442271,381077,237821,89189),(5,952691,811493,381077,111431,106031),
       (5,952691,810443,455093,111431,89189),(5,972431,951557,442271,103421,82763),(11,952691,455093,381077,237821,89189),(7,972431,910583,512579,89189,86573),
       (2,952691,951557,442271,106031,82763),(2,972431,810443,455093,237821,41381),(5,972431,810443,455291,237821,41381),(5,952691,910583,237821,165527,103421),
       (5,910583,455093,442271,232853,82763),(17,910583,455291,442271,232853,82781),(5,952691,951557,910583,103511,41381),(2,952691,455291,442271,222863,82781),
       (5,972431,810443,233267,232853,82781),(2,972431,810443,512579,237821,36887),(5,972431,810443,512579,106031,82763),(2,952691,951557,405221,233267,41381),
       (2,952691,810443,476111,111431,86573),(2,952691,811493,476111,232853,41381),(2,972431,811493,232853,216431,89189),(5,910583,476111,405221,233267,86573),
       (11,952691,476111,405221,216431,89189),(13,972431,811493,512579,237821,36887),(2,952691,476111,405221,233267,82763),(2,972431,476111,381077,232853,86573),
       (2,951557,811493,233267,222863,89189),(2,951557,512579,381077,232853,82763),(2,952691,951557,512579,89189,86573),(5,951557,512579,381077,233267,82763)]
      (by decide +kernel)
  have b63 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 7211261396690348604577269647 ≤ p ∧ p < 7740273979187186146239268679 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _
      [(5,952691,810443,405221,111431,103421),(5,972431,951557,455291,103421,82763),(2,972431,951557,455093,103511,82781),(2,952691,810443,405221,111431,103511),
       (2,952691,442271,232853,222863,165527),(5,951557,910583,455291,106031,86573),(5,952691,476111,222863,216431,165527),(7,952691,512579,442271,405221,41381),
       (2,972431,952691,811493,237821,20261),(2,972431,952691,951557,222863,18443),(5,910583,455093,381077,216431,106031),(2,952691,951557,476111,455291,18443),
       (5,972431,952691,910583,233267,18443),(2,951557,810443,512579,103421,89189),(2,910583,405221,381077,232853,111431),(5,952691,810443,237821,222863,89189),
       (2,952691,512579,405221,165527,111431),(2,951557,811493,512579,103511,89189),(2,952691,811493,237821,222863,89189),(2,952691,455093,405221,233267,89189),
       (5,951557,512579,381077,237821,82781),(2,972431,512579,381077,232853,82781),(5,972431,476111,405221,237821,82763),(5,951557,476111,455093,216431,82763),
       (13,972431,910583,232853,216431,82781),(5,952691,951557,476111,103421,82763),(5,910583,512579,442271,216431,82763),(2,972431,951557,233267,165527,103511),
       (7,972431,455291,233267,216431,165527),(2,952691,910583,442271,233267,41381),(5,951557,811493,237821,233267,86573),(2,952691,951557,233267,165527,106031),
       (2,952691,951557,476111,233267,36887),(17,972431,455291,455093,222863,82781),(5,972431,810443,512579,455093,20261),(2,972431,810443,442271,103511,103421),
       (2,910583,455291,381077,222863,106031),(2,951557,811493,442271,106031,103421),(5,952691,811493,512579,106031,89189),(5,910583,455291,455093,222863,89189),
       (5,952691,910583,405221,103511,103421),(17,910583,811493,476111,103511,103421),(2,952691,811493,455093,103511,103421),(2,910583,811493,442271,111431,103511),
       (5,972431,952691,455093,216431,41381),(5,972431,952691,442271,111431,82763),(2,972431,952691,442271,111431,82781),(11,952691,951557,233267,216431,82781),
       (2,952691,910583,476111,106031,86573),(2,951557,476111,455291,222863,82763),(2,952691,951557,455093,222863,41381),(5,910583,455093,381077,216431,111431),
       (5,952691,910583,381077,111431,103421),(2,910583,476111,442271,222863,89189),(2,910583,476111,455291,233267,82781),(7,951557,810443,512579,476111,20261),
       (2,952691,810443,512579,111431,86573),(2,952691,811493,222863,216431,103511),(2,972431,951557,232853,216431,82781),(23,952691,811493,455093,106031,103511),
       (2,972431,476111,405221,237821,86573),(5,972431,951557,222863,216431,86573),(5,951557,512579,442271,216431,82781),(7,952691,910583,237821,216431,86573)]
      (by decide +kernel)
  have b64 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 7740273979187186146239268679 ≤ p ∧ p < 8406189394788211697329087223 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _
      [(13,972431,952691,455093,106031,86573),(13,952691,951557,442271,233267,41381),(5,972431,952691,476111,106031,82763),(2,972431,952691,455291,106031,86573),
       (2,910583,810443,455291,111431,103421),(2,952691,910583,455093,237821,41381),(13,952691,951557,910583,455093,10343),(5,952691,476111,455291,455093,41381),
       (11,951557,405221,381077,237821,111431),(5,972431,512579,405221,222863,86573),(13,952691,951557,222863,216431,89189),(2,952691,951557,512579,455291,18443),
       (5,951557,455093,442271,237821,86573),(2,951557,810443,222863,216431,106031),(7,972431,455291,442271,232853,86573),(2,952691,455093,442271,237821,86573),
       (5,972431,952691,442271,232853,41381),(5,972431,442271,381077,232853,103511),(2,972431,442271,381077,233267,103511),(2,910583,811493,232853,222863,103421),
       (2,951557,455093,237821,233267,165527),(2,951557,910583,237821,216431,89189),(5,951557,512579,455291,216431,82781),(2,952691,512579,455093,216431,82763),
       (2,952691,951557,476111,103421,89189),(5,972431,910583,233267,232853,82781),(2,910583,455093,381077,237821,106031),(5,952691,476111,381077,222863,103421),
       (2,952691,476111,455291,222863,86573),(2,951557,455093,442271,233267,89189),(2,972431,952691,512579,455093,18443),(2,972431,952691,910583,233267,20261),
       (5,972431,810443,442271,111431,103511),(2,952691,810443,381077,165527,82763),(2,952691,455291,405221,216431,106031),(5,951557,811493,476111,106031,103511),
       (5,951557,811493,455093,111431,103421),(5,951557,476111,455291,237821,82763),(2,952691,455291,455093,237821,86573),(5,952691,476111,455291,237821,82781),
       (5,910583,811493,232853,222863,106031),(5,972431,476111,381077,222863,103421),(2,972431,476111,455291,222863,86573),(2,972431,952691,476111,222863,41381),
       (5,972431,952691,476111,111431,82763),(2,972431,952691,476111,103511,89189),(2,952691,512579,232853,216431,165527),(5,972431,951557,512579,232853,36887),
       (5,910583,811493,810443,82781,82763),(2,910583,455291,442271,216431,103421),(2,910583,455093,442271,216431,103511),(2,952691,811493,237821,216431,103421),
       (5,972431,811493,476111,106031,103421),(5,951557,810443,455093,111431,106031),(2,910583,810443,233267,232853,103511),(2,910583,476111,405221,222863,106031),
       (2,910583,811493,476111,111431,106031),(2,952691,811493,455291,111431,106031),(2,952691,476111,381077,232853,103421),(2,952691,951557,237821,233267,82781),
       (5,951557,512579,381077,216431,103511),(5,972431,951557,233267,216431,89189),(11,951557,455291,455093,237821,89189),(2,972431,910583,442271,103511,103421)]
      (by decide +kernel)
  have b65 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 8406189394788211697329087223 ≤ p ∧ p < 9427125954780212465056291079 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _
      [(5,952691,442271,405221,237821,103511),(5,910583,455291,442271,216431,106031),(5,951557,810443,476111,111431,103421),(2,951557,455093,405221,216431,111431),
       (2,972431,455291,405221,222863,106031),(11,951557,810443,232853,222863,106031),(2,951557,476111,442271,237821,89189),(5,972431,512579,455093,216431,86573),
       (2,952691,512579,455291,232853,82763),(2,910583,512579,381077,216431,111431),(7,952691,512579,455093,233267,82781),(5,952691,910583,810443,165527,36887),
       (5,910583,442271,405221,237821,111431),(2,972431,455093,405221,233267,103421),(2,951557,910583,455291,106031,103511),(2,972431,476111,455093,237821,86573),
       (7,972431,512579,442271,237821,82781),(2,952691,811493,233267,232853,103421),(19,972431,476111,442271,237821,89189),(2,952691,512579,442271,233267,86573),
       (7,972431,951557,512579,222863,41381),(2,972431,951557,512579,111431,82763),(2,910583,512579,381077,237821,103421),(11,972431,512579,455291,233267,82763),
       (2,972431,952691,476111,111431,89189),(5,910583,476111,442271,216431,106031),(2,910583,476111,455291,216431,103421),(5,952691,455291,455093,216431,103421),
       (5,952691,476111,405221,232853,103511),(2,952691,811493,237821,232853,103511),(7,951557,442271,405221,233267,111431),(2,972431,381077,237821,232853,216431),
       (2,910583,455093,405221,237821,111431),(5,951557,512579,455093,232853,86573),(5,952691,512579,455291,232853,86573),(2,951557,512579,476111,233267,82763),
       (2,972431,952691,512579,106031,89189),(7,952691,951557,811493,165527,36887),(2,972431,951557,455093,103511,103421),(5,972431,455291,455093,216431,103421),
       (7,972431,455093,442271,222863,103421),(7,910583,455093,442271,237821,103511),(2,972431,910583,442271,111431,103421),(5,972431,910583,442271,111431,103511),
       (5,972431,442271,405221,232853,111431),(2,972431,811493,237821,233267,103421),(2,952691,910583,233267,216431,103421),(13,951557,476111,405221,233267,106031),
       (2,951557,455291,405221,232853,111431),(5,952691,455093,405221,233267,111431),(5,910583,811493,237821,233267,111431),(13,972431,512579,237821,232853,165527),
       (2,972431,512579,455093,232853,86573),(5,910583,512579,476111,237821,86573),(5,972431,951557,512579,476111,20261),(2,910583,811493,455291,165527,82763),
       (5,951557,476111,455093,216431,103511),(2,972431,455291,455093,216431,106031),(5,952691,455093,442271,233267,103421),(5,972431,910583,233267,216431,103511),
       (2,952691,810443,233267,232853,111431),(5,972431,512579,442271,237821,89189),(5,951557,512579,455093,237821,89189),(5,972431,512579,455291,232853,89189)]
      (by decide +kernel)
  have b66 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 9427125954780212465056291079 ≤ p ∧ p < 10959190446037392261483865367 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _
      [(7,910583,512579,381077,237821,111431),(2,972431,910583,237821,216431,103511),(2,952691,455291,455093,232853,103421),(2,952691,910583,476111,111431,103421),
       (13,910583,476111,442271,222863,111431),(5,910583,512579,442271,222863,103511),(13,952691,810443,237821,232853,111431),(5,972431,810443,442271,165527,82763),
       (5,972431,811493,233267,232853,111431),(5,951557,810443,455093,165527,82763),(5,972431,455093,442271,237821,103511),(5,952691,476111,442271,232853,103421),
       (2,972431,951557,381077,165527,82781),(2,910583,476111,442271,237821,106031),(2,972431,476111,455093,216431,106031),(2,910583,442271,237821,233267,216431),
       (5,972431,476111,442271,222863,106031),(5,910583,476111,455291,237821,103421),(2,972431,910583,476111,111431,103421),(5,972431,952691,455093,111431,103421),
       (5,952691,455291,455093,237821,103511),(2,952691,512579,405221,237821,103421),(2,952691,910583,233267,232853,103511),(2,952691,455291,455093,233267,106031),
       (2,951557,811493,442271,165527,86573),(2,972431,810443,455093,165527,82763),(5,952691,476111,442271,237821,103421),(2,951557,910583,405221,381077,36887),
       (2,910583,810443,476111,381077,36887),(2,952691,910583,237821,216431,111431),(5,952691,910583,237821,233267,103421),(2,951557,476111,455291,233267,103511),
       (17,811493,810443,455291,455093,36887),(5,951557,810443,455291,165527,86573),(2,952691,811493,455093,165527,86573),(5,972431,811493,405221,381077,41381),
       (2,972431,910583,810443,381077,18443),(5,952691,455093,233267,232853,216431),(5,910583,512579,476111,222863,103511),(5,951557,811493,810443,222863,36887),
       (2,910583,811493,512579,165527,82763),(5,910583,442271,237821,233267,232853),(2,952691,476111,237821,222863,216431),(2,951557,476111,442271,233267,111431),
       (5,972431,952691,476111,111431,106031),(2,951557,910583,512579,111431,106031),(2,910583,512579,455093,222863,111431),(7,972431,952691,405221,381077,36887),
       (2,972431,512579,476111,216431,103421),(2,972431,512579,442271,233267,103421),(2,951557,512579,442271,233267,106031),(5,952691,512579,442271,233267,106031),
       (2,951557,476111,455093,232853,111431),(2,951557,512579,442271,222863,111431),(7,951557,811493,810443,103511,82763),(2,910583,811493,810443,103421,86573),
       (2,972431,811493,455093,405221,36887),(2,952691,811493,810443,233267,36887),(2,910583,811493,381077,233267,82781),(2,951557,476111,455093,237821,111431),
       (13,972431,910583,237821,232853,111431),(2,972431,952691,237821,222863,111431),(2,952691,512579,455291,237821,103511),(2,910583,810443,455093,442271,36887)]
      (by decide +kernel)
  have b67 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 10959190446037392261483865367 ≤ p ∧ p < 12621021757516254874955243903 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _
      [(5,972431,512579,455291,233267,103511),(17,811493,810443,455291,442271,41381),(2,972431,811493,810443,233267,36887),(5,910583,811493,810443,103511,89189),
       (5,910583,810443,381077,222863,89189),(2,951557,476111,237821,232853,222863),(2,972431,810443,405221,165527,106031),(5,951557,811493,405221,216431,82781),
       (2,952691,512579,455291,237821,106031),(5,952691,512579,442271,233267,111431),(5,951557,910583,442271,165527,89189),(5,972431,455291,405221,381077,82763),
       (11,951557,405221,381077,232853,165527),(2,951557,811493,381077,232853,82781),(2,952691,810443,381077,233267,82763),(2,972431,810443,405221,216431,82763),
       (5,972431,910583,810443,216431,36887),(2,972431,910583,811493,216431,36887),(2,910583,811493,476111,442271,36887),(2,952691,442271,381077,216431,165527),
       (2,951557,512579,476111,222863,111431),(5,910583,810443,405221,216431,89189),(2,952691,811493,405221,222863,82781),(2,952691,910583,811493,405221,20261),
       (2,910583,811493,405221,233267,82781),(13,951557,476111,405221,381077,82781),(5,951557,811493,381077,237821,82763),(5,972431,810443,455291,442271,36887),
       (2,952691,512579,476111,237821,106031),(5,972431,512579,476111,233267,106031),(2,811493,810443,455291,237821,82781),(5,972431,811493,405221,165527,111431),
       (2,951557,811493,512579,405221,36887),(2,972431,952691,910583,381077,18443),(5,972431,810443,442271,165527,103511),(2,952691,455291,405221,381077,89189),
       (2,972431,512579,237821,233267,216431),(2,910583,810443,476111,165527,103421),(11,952691,910583,810443,103421,82781),(2,952691,810443,405221,232853,82781),
       (5,951557,910583,810443,232853,36887),(11,972431,951557,476111,165527,82781),(13,951557,811493,405221,216431,89189),(5,952691,951557,811493,222863,36887),
       (2,952691,455093,442271,381077,82781),(5,951557,811493,442271,216431,82763),(11,910583,811493,455291,442271,41381),(2,952691,811493,405221,237821,82763),
       (2,951557,910583,811493,106031,82781),(11,972431,910583,811493,232853,36887),(5,951557,476111,381077,216431,165527),(5,951557,442271,381077,233267,165527),
       (17,910583,455093,405221,222863,165527),(5,910583,810443,455093,222863,82781),(5,910583,810443,455291,165527,111431),(5,910583,811493,455093,222863,82763),
       (2,972431,910583,476111,165527,89189),(2,952691,512579,405221,381077,82781),(2,972431,811493,381077,233267,89189),(11,951557,810443,455093,216431,82763),
       (2,910583,810443,476111,216431,82781),(2,972431,951557,810443,455291,18443),(5,910583,811493,442271,232853,82763),(7,952691,910583,811493,442271,20261)]
      (by decide +kernel)
  have b68 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 12621021757516254874955243903 ≤ p ∧ p < 14140168788616043382489181439 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _
      [(5,952691,951557,810443,232853,36887),(2,972431,811493,405221,222863,89189),(11,951557,476111,381077,222863,165527),(5,952691,951557,381077,165527,111431),
       (2,951557,910583,381077,216431,89189),(5,951557,455291,381077,233267,165527),(7,952691,811493,442271,216431,86573),(5,972431,910583,405221,216431,82781),
       (5,972431,951557,810443,232853,36887),(2,952691,951557,810443,106031,82763),(7,952691,951557,405221,165527,106031),(2,910583,810443,455093,232853,82781),
       (2,951557,811493,455093,165527,111431),(2,952691,910583,405221,165527,111431),(2,972431,952691,512579,165527,82781),(2,972431,910583,381077,233267,82763),
       (2,952691,810443,237821,216431,165527),(11,951557,810443,442271,216431,89189),(5,951557,910583,455093,405221,41381),(2,910583,811493,455093,237821,82763),
       (2,910583,476111,455291,405221,82763),(5,910583,455291,405221,381077,103511),(7,951557,810443,405221,237821,89189),(7,972431,910583,811493,455291,20261),
       (5,972431,811493,810443,512579,20261),(11,811493,810443,455291,216431,103421),(2,951557,442271,405221,237821,165527),(2,972431,810443,476111,216431,82781),
       (2,952691,951557,455291,442271,36887),(5,952691,910583,455093,165527,103421),(2,951557,810443,455291,232853,82781),(2,910583,810443,476111,232853,82763),
       (2,952691,455093,405221,232853,165527),(2,952691,910583,405221,232853,82781),(2,910583,810443,381077,216431,111431),(2,951557,811493,455291,222863,86573),
       (2,910583,455093,405221,381077,106031),(2,951557,811493,455291,216431,89189),(5,951557,811493,455291,233267,82763),(2,972431,811493,233267,222863,165527),
       (2,972431,455291,455093,381077,89189),(7,972431,811493,442271,237821,82763),(2,972431,811493,442271,237821,82781),(2,972431,951557,910583,442271,18443),
       (13,972431,952691,910583,442271,18443),(2,951557,910583,405221,237821,82763),(5,972431,951557,810443,111431,82781),(5,952691,951557,455093,405221,41381),
       (5,952691,455093,405221,381077,103421),(2,972431,811493,455291,232853,82781),(2,972431,910583,405221,233267,82763),(2,972431,455291,405221,233267,165527),
       (5,910583,442271,405221,381077,111431),(2,811493,810443,512579,237821,86573),(11,952691,810443,512579,165527,106031),(5,972431,512579,442271,381077,82781),
       (2,910583,811493,455291,232853,89189),(2,952691,811493,455093,222863,89189),(5,952691,476111,455291,381077,89189),(5,972431,910583,381077,233267,89189),
       (5,951557,811493,442271,237821,86573),(2,972431,810443,455093,237821,82781),(2,910583,455291,442271,232853,165527),(5,972431,910583,222863,216431,165527)]
      (by decide +kernel)
  have b69 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 14140168788616043382489181439 ≤ p ∧ p < 15924017289293589231564961367 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _
      [(13,972431,811493,455093,237821,82781),(2,952691,455093,442271,222863,165527),(13,972431,455291,442271,405221,89189),(2,972431,910583,476111,455093,36887),
       (2,951557,810443,476111,232853,82781),(2,951557,810443,455093,233267,86573),(2,952691,951557,405221,233267,82781),(5,952691,811493,381077,216431,111431),
       (2,952691,810443,405221,222863,103511),(17,910583,811493,405221,216431,111431),(7,952691,910583,455093,442271,41381),(5,952691,455291,455093,442271,82781),
       (2,952691,811493,476111,237821,82781),(5,972431,811493,381077,216431,111431),(11,972431,811493,442271,233267,89189),(5,910583,476111,455291,222863,165527),
       (5,951557,810443,381077,222863,111431),(2,952691,512579,476111,381077,82763),(2,972431,952691,910583,106031,82781),(13,951557,811493,476111,232853,86573),
       (2,972431,910583,455093,222863,82763),(5,972431,810443,455291,232853,89189),(5,972431,951557,381077,237821,89189),(11,952691,810443,405221,232853,103511),
       (5,972431,951557,442271,222863,82781),(5,952691,811493,405221,216431,111431),(11,972431,952691,442271,222863,82763),(2,952691,910583,476111,442271,41381),
       (7,952691,810443,476111,237821,86573),(2,972431,952691,951557,233267,36887),(2,951557,455291,455093,232853,165527),(17,951557,910583,455291,232853,82763),
       (2,972431,910583,232853,222863,165527),(17,951557,910583,455291,216431,89189),(2,951557,811493,512579,232853,82763),(2,910583,455093,442271,405221,103421),
       (11,910583,455093,442271,405221,103511),(2,972431,951557,455093,442271,41381),(2,952691,910583,810443,106031,103421),(2,910583,811493,455291,216431,106031),
       (5,952691,951557,442271,216431,89189),(2,951557,910583,476111,455093,41381),(2,972431,910583,476111,222863,82781),(2,972431,952691,910583,455291,20261),
       (17,951557,810443,512579,476111,41381),(2,951557,910583,455093,222863,89189),(2,952691,810443,442271,222863,103421),(11,972431,910583,811493,106031,103421),
       (19,952691,811493,442271,222863,103421),(2,951557,910583,442271,237821,86573),(5,972431,951557,442271,222863,86573),(5,910583,442271,381077,237821,216431),
       (2,952691,811493,405221,237821,106031),(13,951557,476111,442271,381077,103511),(11,972431,476111,442271,233267,165527),(2,972431,951557,455291,455093,41381),
       (2,972431,910583,455291,237821,82763),(2,972431,455291,455093,381077,103421),(2,972431,910583,476111,455291,41381),(2,952691,951557,910583,232853,41381),
       (5,952691,951557,512579,165527,103421),(2,952691,951557,455291,232853,82781),(2,951557,455093,381077,222863,216431),(19,952691,910583,476111,232853,82781)]
      (by decide +kernel)
  have b70 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 15924017289293589231564961367 ≤ p ∧ p < 17546995413279288958282259807 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _
      [(5,910583,455291,381077,232853,216431),(5,951557,910583,455291,233267,86573),(7,951557,405221,381077,233267,232853),(5,952691,512579,405221,381077,106031),
       (2,952691,951557,810443,106031,103511),(2,952691,951557,811493,106031,103421),(2,951557,910583,810443,111431,103511),(2,951557,810443,405221,232853,111431),
       (2,952691,811493,405221,232853,111431),(2,811493,810443,512579,216431,111431),(5,972431,952691,455291,232853,82781),(5,972431,455093,381077,222863,216431),
       (7,972431,910583,455093,233267,86573),(5,951557,405221,381077,237821,233267),(5,952691,910583,381077,232853,106031),(2,951557,910583,512579,222863,82763),
       (11,952691,910583,512579,165527,111431),(5,951557,810443,442271,232853,103511),(2,952691,810443,442271,232853,103511),(2,972431,811493,455291,216431,106031),
       (2,972431,910583,810443,111431,103421),(2,910583,811493,455291,237821,103421),(2,972431,952691,455093,237821,82781),(2,952691,811493,405221,237821,111431),
       (5,972431,455093,442271,381077,111431),(2,972431,476111,455291,442271,89189),(2,952691,910583,811493,111431,106031),(7,972431,951557,233267,232853,165527),
       (5,972431,910583,381077,232853,106031),(5,952691,476111,455093,381077,106031),(2,910583,512579,455291,237821,165527),(2,951557,910583,455291,237821,89189),
       (2,972431,910583,455093,232853,89189),(2,951557,476111,455291,455093,89189),(2,972431,910583,476111,222863,89189),(2,951557,512579,405221,381077,111431),
       (5,952691,512579,405221,381077,111431),(5,972431,811493,476111,216431,103421),(2,952691,811493,442271,237821,103421),(5,972431,810443,442271,233267,103511),
       (2,951557,811493,442271,232853,106031),(7,951557,810443,455093,232853,103421),(2,951557,810443,455093,232853,103511),(5,952691,951557,810443,111431,103421),
       (2,952691,810443,455291,232853,103511),(5,910583,811493,512579,216431,103421),(5,952691,951557,512579,442271,41381),(2,972431,476111,381077,222863,216431),
       (2,972431,910583,476111,233267,86573),(5,972431,455291,455093,381077,111431),(13,910583,476111,381077,232853,222863),(2,951557,810443,455291,237821,103421),
       (5,951557,811493,455093,237821,103511),(2,910583,811493,476111,237821,103421),(2,972431,910583,405221,216431,111431),(5,972431,810443,455291,216431,111431),
       (2,972431,810443,455093,233267,103511),(5,972431,951557,811493,111431,103511),(2,972431,951557,442271,237821,89189),(2,972431,952691,455093,237821,86573),
       (7,972431,952691,442271,237821,89189),(7,910583,811493,455093,233267,111431),(5,972431,952691,512579,222863,82763),(5,952691,455291,381077,237821,222863)]
      (by decide +kernel)
  have b71 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 17546995413279288958282259807 ≤ p ∧ p < 20756517640879742273712505187 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _
      [(5,972431,910583,442271,216431,103511),(5,952691,811493,810443,381077,36887),(2,951557,810443,476111,216431,111431),(5,972431,810443,233267,222863,216431),
       (2,952691,810443,476111,233267,103421),(5,972431,952691,810443,111431,106031),(7,952691,811493,442271,232853,111431),(2,952691,951557,476111,237821,86573),
       (2,972431,951557,381077,237821,106031),(5,910583,512579,455093,405221,103511),(5,972431,951557,512579,455291,41381),(2,910583,811493,512579,222863,106031),
       (5,951557,512579,381077,222863,216431),(2,910583,476111,455291,442271,103421),(13,972431,810443,476111,232853,103421),(5,910583,476111,455291,442271,103511),
       (2,972431,952691,405221,232853,103421),(5,972431,810443,476111,216431,111431),(2,952691,810443,476111,237821,103511),(5,972431,810443,442271,233267,111431),
       (5,951557,810443,233267,232853,216431),(2,951557,910583,405221,232853,111431),(5,951557,512579,476111,237821,165527),(2,951557,910583,442271,232853,103421),
       (2,952691,951557,455093,216431,103421),(2,952691,910583,442271,233267,103421),(5,910583,476111,455291,442271,106031),(5,951557,455093,405221,237821,222863),
       (2,951557,512579,455093,405221,103511),(5,951557,512579,455291,405221,103511),(5,972431,810443,455291,233267,111431),(2,972431,951557,455093,216431,103421),
       (5,972431,952691,442271,222863,103511),(5,951557,910583,442271,232853,106031),(2,972431,512579,442271,405221,106031),(5,972431,811493,476111,237821,106031),
       (2,952691,910583,455093,233267,103511),(5,952691,910583,455291,233267,103511),(2,910583,811493,237821,233267,232853),(5,951557,811493,512579,233267,103511),
       (7,952691,476111,381077,237821,233267),(2,952691,910583,442271,237821,106031),(5,952691,476111,455291,442271,106031),(2,972431,455291,455093,222863,216431),
       (2,972431,952691,910583,111431,103421),(2,952691,910583,455291,237821,103511),(2,951557,455291,405221,237821,233267),(5,951557,512579,442271,405221,111431),
       (5,952691,476111,405221,237821,222863),(2,951557,811493,512579,237821,103511),(5,951557,811493,512579,233267,106031),(2,972431,476111,455093,442271,106031),
       (5,952691,951557,442271,232853,106031),(2,972431,476111,455291,455093,103511),(7,951557,910583,512579,216431,103421),(5,951557,910583,442271,232853,111431),
       (2,972431,512579,442271,405221,111431),(2,952691,910583,455291,237821,106031),(2,910583,811493,810443,455291,36887),(13,972431,512579,381077,237821,222863),
       (5,952691,455291,455093,237821,216431),(2,910583,455291,442271,237821,233267),(2,952691,910583,476111,232853,106031),(5,952691,910583,476111,233267,106031)]
      (by decide +kernel)
  have b72 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 20756517640879742273712505187 ≤ p ∧ p < 25726127958822711837792236579 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _
      [(2,972431,455291,442271,237821,222863),(5,972431,476111,455291,442271,111431),(13,972431,512579,405221,237821,216431),(2,910583,476111,442271,233267,232853),
       (5,951557,910583,455291,237821,111431),(7,951557,512579,455291,455093,103511),(2,952691,811493,810443,405221,41381),(2,910583,811493,810443,165527,106031),
       (2,952691,910583,811493,810443,18443),(5,952691,910583,811493,405221,36887),(2,910583,455093,405221,381077,165527),(5,972431,951557,512579,216431,103421),
       (5,972431,951557,442271,232853,111431),(2,972431,476111,455291,232853,216431),(5,952691,476111,455093,237821,216431),(2,972431,952691,512579,216431,103421),
       (2,952691,512579,476111,442271,103421),(5,952691,951557,476111,232853,106031),(2,952691,951557,512579,216431,106031),(5,951557,476111,455291,232853,222863),
       (2,910583,512579,455291,232853,216431),(7,951557,512579,455291,455093,106031),(2,952691,910583,476111,232853,111431),(2,972431,811493,810443,405221,41381),
       (7,952691,442271,405221,381077,165527),(2,910583,512579,455291,455093,111431),(2,952691,810443,381077,222863,165527),(2,951557,512579,476111,442271,106031),
       (11,952691,476111,455093,237821,222863),(2,951557,512579,476111,455291,103511),(2,952691,951557,512579,222863,106031),(5,952691,910583,405221,381077,82763),
       (2,910583,811493,455291,381077,86573),(5,952691,476111,442271,237821,232853),(7,951557,476111,442271,237821,233267),(2,972431,476111,455291,237821,222863),
       (2,811493,810443,476111,216431,165527),(11,972431,951557,512579,232853,103511),(2,972431,810443,405221,216431,165527),(5,952691,810443,442271,405221,82781),
       (2,952691,951557,512579,222863,111431),(7,811493,810443,455291,232853,165527),(2,951557,811493,405221,222863,165527),(5,952691,951557,512579,237821,106031),
       (5,972431,512579,455093,232853,222863),(5,951557,910583,811493,405221,41381),(7,952691,910583,811493,455093,36887),(13,972431,951557,910583,381077,36887),
       (5,910583,512579,405221,381077,165527),(2,952691,512579,476111,237821,216431),(2,952691,512579,476111,232853,222863),(7,972431,952691,951557,165527,82781),
       (2,972431,910583,810443,165527,103421),(2,910583,455291,442271,405221,165527),(5,972431,811493,810443,232853,82763),(2,951557,811493,455093,405221,86573),
       (5,972431,811493,810443,222863,86573),(13,952691,811493,810443,476111,41381),(5,910583,810443,512579,381077,86573),(2,952691,811493,512579,381077,82781),
       (2,972431,512579,455093,237821,232853),(2,972431,952691,810443,455093,36887),(2,972431,952691,810443,165527,103421),(5,951557,810443,455291,442271,82781)]
      (by decide +kernel)
  have b73 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 25726127958822711837792236579 ≤ p ∧ p < 30182363036613596388331982999 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _
      [(2,951557,811493,455093,442271,82763),(13,952691,810443,455093,442271,82781),(5,910583,811493,442271,237821,165527),(5,951557,810443,455093,222863,165527),
       (2,951557,810443,455291,222863,165527),(2,972431,810443,455093,405221,89189),(5,952691,910583,810443,222863,82763),(2,951557,910583,811493,222863,82781),
       (5,910583,810443,455291,233267,165527),(2,910583,811493,476111,222863,165527),(11,811493,810443,476111,405221,103511),(2,972431,810443,455291,442271,82781),
       (2,972431,512579,476111,237821,233267),(5,952691,810443,476111,216431,165527),(5,910583,476111,455093,405221,165527),(2,910583,811493,455291,455093,86573),
       (5,910583,811493,455291,381077,103511),(2,972431,910583,476111,381077,82763),(5,952691,951557,442271,405221,82763),(11,972431,810443,455291,455093,82781),
       (13,910583,810443,455093,381077,106031),(2,952691,951557,381077,237821,165527),(5,952691,910583,476111,381077,86573),(7,910583,810443,512579,405221,89189),
       (5,972431,951557,810443,442271,41381),(2,972431,952691,810443,442271,41381),(2,972431,810443,455291,232853,165527),(2,952691,951557,810443,455093,41381),
       (2,972431,952691,405221,222863,165527),(5,951557,811493,476111,455093,82781),(2,910583,810443,476111,381077,103511),(11,952691,910583,811493,476111,41381),
       (5,972431,910583,811493,233267,82781),(5,972431,952691,442271,381077,89189),(2,910583,512579,476111,381077,165527),(5,972431,810443,455093,237821,165527),
       (2,972431,951557,811493,455291,41381),(5,972431,810443,455093,381077,103511),(5,972431,810443,455093,442271,89189),(2,972431,811493,476111,455093,82781),
       (2,910583,810443,381077,233267,216431),(2,910583,811493,512579,455093,82781),(5,910583,811493,810443,232853,103511),(2,910583,476111,455093,442271,165527),
       (11,910583,811493,810443,233267,103421),(2,952691,951557,405221,237821,165527),(5,951557,512579,442271,405221,165527),(2,952691,951557,405221,381077,103511),
       (5,951557,811493,455093,405221,103511),(7,910583,811493,476111,405221,103511),(2,811493,810443,476111,455291,103511),(11,972431,811493,476111,455291,86573),
       (2,910583,811493,810443,233267,106031),(2,951557,811493,381077,233267,216431),(5,952691,811493,476111,381077,106031),(5,951557,455093,405221,381077,222863),
       (11,952691,512579,455093,405221,165527),(2,952691,951557,455291,405221,89189),(2,952691,455093,405221,381077,222863),(2,952691,810443,455291,381077,111431),
       (2,952691,910583,811493,237821,89189),(2,972431,952691,512579,381077,82763),(2,972431,810443,455093,405221,103421),(5,951557,810443,455291,405221,106031)]
      (by decide +kernel)
  have b74 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 30182363036613596388331982999 ≤ p ∧ p < 34190674247353071087767744699 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _
      [(13,972431,952691,951557,165527,103421),(2,972431,951557,455291,216431,165527),(2,951557,811493,810443,233267,103421),(7,972431,951557,811493,232853,86573),
       (5,972431,951557,810443,233267,86573),(5,972431,810443,476111,455093,89189),(2,972431,810443,455291,381077,111431),(2,972431,811493,512579,455093,82781),
       (2,952691,811493,512579,233267,165527),(7,910583,811493,512579,455291,89189),(11,972431,810443,455093,405221,106031),(5,972431,910583,512579,381077,89189),
       (2,952691,910583,442271,381077,106031),(2,951557,910583,476111,455291,82763),(2,952691,951557,910583,455093,41381),(5,972431,952691,455291,222863,165527),
       (2,952691,910583,476111,455291,82781),(5,952691,455093,405221,381077,232853),(5,951557,811493,512579,381077,103421),(2,952691,810443,512579,455291,86573),
       (2,910583,811493,381077,237821,233267),(13,952691,810443,405221,232853,216431),(2,951557,811493,810443,237821,106031),(5,972431,951557,910583,216431,86573),
       (7,952691,811493,810443,237821,106031),(2,972431,951557,442271,233267,165527),(2,811493,810443,512579,455093,103421),(5,951557,811493,455093,405221,111431),
       (5,811493,810443,512579,455291,103421),(5,972431,951557,910583,455291,41381),(11,972431,952691,910583,455093,41381),(2,972431,810443,476111,381077,111431),
       (2,951557,810443,455093,442271,103421),(2,951557,910583,442271,405221,103421),(5,972431,951557,455291,442271,86573),(11,972431,810443,455093,405221,111431),
       (5,972431,455093,405221,381077,237821),(13,972431,910583,512579,216431,165527),(5,951557,811493,810443,233267,111431),(7,972431,952691,455291,233267,165527),
       (2,952691,476111,405221,381077,232853),(5,972431,910583,512579,405221,89189),(5,972431,810443,405221,237821,216431),(2,952691,810443,455093,442271,106031),
       (2,910583,811493,476111,442271,106031),(2,952691,810443,455291,455093,103511),(2,972431,951557,455291,455093,86573),(2,972431,952691,910583,237821,82763),
       (2,972431,951557,455093,442271,89189),(5,972431,910583,476111,381077,103421),(2,972431,910583,476111,455291,86573),(17,972431,951557,455291,381077,103511),
       (5,972431,811493,405221,233267,222863),(2,952691,910583,512579,455093,82763),(2,952691,810443,512579,381077,111431),(2,951557,811493,512579,476111,89189),
       (2,951557,910583,810443,232853,103421),(2,951557,910583,455093,405221,106031),(5,951557,810443,455291,455093,106031),(7,952691,810443,455291,222863,216431),
       (2,951557,810443,405221,233267,232853),(2,952691,951557,910583,237821,86573),(2,972431,952691,476111,232853,165527),(7,952691,951557,442271,381077,111431)]
      (by decide +kernel)
  have b75 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 34190674247353071087767744699 ≤ p ∧ p < 40657585129382913600367583759 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _
      [(2,972431,512579,455291,455093,165527),(5,972431,910583,455093,381077,111431),(2,972431,810443,512579,381077,111431),(5,972431,455093,442271,405221,216431),
       (5,972431,952691,442271,405221,103421),(2,972431,455291,442271,405221,216431),(2,952691,811493,476111,442271,106031),(13,952691,455093,442271,405221,222863),
       (2,952691,810443,405221,237821,232853),(5,951557,910583,811493,233267,106031),(2,972431,455291,442271,381077,233267),(2,952691,512579,405221,381077,232853),
       (5,972431,952691,455291,405221,103421),(2,951557,810443,455093,232853,216431),(2,910583,810443,442271,233267,232853),(5,952691,951557,811493,216431,111431),
       (11,972431,952691,810443,222863,106031),(2,910583,811493,476111,233267,216431),(2,952691,811493,476111,455291,106031),(2,951557,455291,455093,405221,222863),
       (5,811493,810443,512579,237821,222863),(2,972431,951557,512579,455291,82763),(5,972431,476111,455093,381077,222863),(5,951557,910583,455093,442271,103511),
       (2,952691,910583,455291,442271,103421),(5,952691,910583,405221,237821,216431),(2,910583,810443,442271,237821,233267),(5,972431,952691,810443,216431,111431),
       (5,910583,810443,512579,455291,106031),(7,910583,810443,476111,233267,222863),(2,910583,811493,512579,455291,106031),(5,811493,810443,512579,233267,232853),
       (2,972431,951557,810443,237821,103421),(5,972431,910583,405221,237821,216431),(2,972431,810443,442271,237821,222863),(2,951557,910583,442271,222863,216431),
       (2,972431,952691,811493,237821,103421),(13,972431,952691,811493,232853,106031),(5,951557,455291,455093,405221,232853),(13,951557,810443,512579,455291,103421),
       (5,951557,476111,455291,405221,222863),(5,952691,810443,476111,455291,111431),(5,951557,811493,476111,455291,111431),(7,972431,951557,512579,455291,86573),
       (5,951557,512579,455291,381077,222863),(2,910583,476111,455093,442271,216431),(2,910583,512579,455291,381077,233267),(2,972431,951557,811493,237821,106031),
       (5,972431,951557,512579,381077,106031),(2,972431,910583,455291,455093,106031),(2,972431,951557,405221,232853,222863),(5,952691,951557,512579,405221,103511),
       (2,952691,951557,811493,237821,111431),(5,972431,811493,512579,455093,106031),(5,952691,811493,455291,237821,233267),(5,952691,476111,455291,442271,216431),
       (5,972431,910583,455291,442271,111431),(5,952691,476111,455291,405221,237821),(2,952691,951557,910583,216431,111431),(5,952691,811493,512579,232853,216431),
       (11,951557,910583,512579,405221,111431),(5,972431,951557,512579,381077,111431),(2,972431,952691,476111,442271,103421),(7,951557,910583,512579,442271,103421)]
      (by decide +kernel)
  have b76 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 40657585129382913600367583759 ≤ p ∧ p < 57951902614507937660209367687 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _
      [(13,952691,455291,455093,442271,232853),(2,951557,910583,512579,442271,103511),(5,972431,952691,910583,233267,103511),(5,951557,512579,442271,405221,233267),
       (5,972431,811493,476111,233267,232853),(2,972431,811493,512579,233267,216431),(5,952691,910583,455093,232853,222863),(2,951557,810443,512579,233267,222863),
       (2,972431,910583,442271,237821,222863),(2,952691,951557,455093,237821,216431),(5,972431,951557,910583,237821,106031),(2,952691,476111,455291,442271,232853),
       (2,972431,952691,455093,233267,216431),(7,952691,910583,455093,233267,232853),(5,952691,910583,476111,233267,222863),(7,972431,910583,455093,233267,232853),
       (2,972431,910583,512579,455093,106031),(2,951557,512579,476111,405221,232853),(2,952691,951557,442271,237821,232853),(2,972431,951557,512579,455291,103511),
       (5,972431,952691,476111,455291,111431),(11,952691,512579,476111,405221,237821),(7,972431,811493,512579,237821,233267),(5,972431,910583,810443,381077,82781),
       (7,951557,512579,455291,442271,232853),(2,972431,910583,512579,232853,216431),(2,951557,512579,455291,442271,233267),(2,972431,952691,455291,233267,232853),
       (2,972431,811493,810443,216431,165527),(7,910583,512579,476111,442271,233267),(5,910583,811493,810443,442271,86573),(7,972431,952691,512579,442271,111431),
       (17,952691,951557,512579,455093,111431),(5,952691,810443,455093,405221,165527),(13,811493,810443,476111,455093,165527),(2,952691,512579,455291,455093,233267),
       (2,952691,951557,910583,810443,36887),(5,952691,811493,476111,405221,165527),(2,910583,811493,405221,381077,216431),(2,951557,910583,810443,216431,165527),
       (7,910583,811493,455291,455093,165527),(5,972431,811493,512579,381077,165527),(2,952691,951557,512579,237821,232853),(2,972431,910583,811493,216431,165527),
       (5,951557,810443,455291,455093,165527),(2,951557,910583,811493,455291,82781),(5,952691,811493,810443,381077,111431),(5,972431,811493,455291,455093,165527),
       (2,951557,910583,811493,232853,165527),(5,972431,811493,810443,381077,111431),(2,972431,952691,811493,442271,82763),(2,951557,910583,810443,476111,82763),
       (2,951557,910583,810443,381077,103421),(2,952691,910583,476111,405221,165527),(2,952691,810443,405221,381077,232853),(5,952691,910583,811493,381077,103511),
       (5,952691,811493,442271,381077,216431),(13,972431,951557,810443,455093,82763),(5,972431,951557,810443,455291,82781),(19,972431,952691,810443,455291,82763),
       (2,952691,910583,810443,381077,106031),(2,811493,810443,455291,405221,237821),(2,972431,952691,810443,232853,165527),(2,972431,951557,811493,232853,165527)]
      (by decide +kernel)
  have b77 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 57951902614507937660209367687 ≤ p ∧ p < 79577757649166349120383816363 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _
      [(5,951557,811493,512579,442271,165527),(5,972431,952691,811493,232853,165527),(5,910583,811493,476111,381077,216431),(2,952691,951557,811493,442271,89189),
       (29,972431,951557,810443,442271,89189),(2,951557,455291,442271,405221,381077),(5,972431,811493,442271,381077,222863),(2,952691,951557,910583,442271,82763),
       (2,952691,951557,811493,476111,86573),(2,910583,810443,442271,405221,233267),(23,972431,910583,811493,405221,106031),(2,972431,811493,455093,405221,216431),
       (2,972431,951557,811493,405221,103511),(5,951557,811493,810443,476111,106031),(2,951557,811493,810443,455093,111431),(2,952691,810443,455291,405221,222863),
       (2,951557,910583,811493,405221,111431),(2,910583,810443,455291,405221,233267),(5,952691,810443,455291,381077,237821),(2,972431,952691,811493,512579,82763),
       (7,952691,910583,810443,442271,103511),(5,951557,910583,811493,442271,103511),(11,972431,910583,811493,405221,111431),(5,951557,811493,810443,233267,222863),
       (2,910583,811493,810443,512579,106031),(5,951557,811493,476111,381077,232853),(5,972431,811493,442271,405221,233267),(2,951557,910583,811493,455093,103511),
       (2,951557,810443,455291,405221,232853),(2,972431,951557,910583,476111,82763),(2,811493,810443,476111,455291,233267),(23,951557,810443,512579,381077,222863),
       (2,910583,811493,476111,442271,216431),(2,972431,811493,455291,405221,232853),(5,972431,952691,811493,405221,111431),(2,972431,951557,811493,512579,89189),
       (5,951557,910583,455291,405221,216431),(5,951557,910583,811493,442271,111431),(11,952691,811493,455291,455093,216431),(2,952691,910583,811493,476111,103511),
       (2,811493,810443,512579,476111,216431),(5,972431,952691,951557,442271,89189),(2,972431,951557,810443,455093,103421),(2,951557,810443,476111,405221,237821),
       (7,952691,910583,810443,476111,106031),(2,951557,910583,455093,405221,222863),(2,910583,810443,476111,455093,222863),(2,952691,910583,455291,405221,222863),
       (5,972431,455291,455093,442271,405221),(2,972431,951557,810443,222863,216431),(2,952691,951557,810443,442271,111431),(2,952691,910583,476111,405221,216431),
       (2,952691,811493,455291,442271,233267),(5,972431,951557,442271,381077,233267),(5,972431,910583,455291,381077,237821),(5,972431,811493,455093,442271,233267),
       (5,952691,910583,810443,512579,103511),(5,952691,951557,910583,442271,103421),(2,910583,811493,512579,455291,222863),(2,972431,952691,476111,405221,216431),
       (5,972431,910583,455291,405221,237821),(2,951557,811493,476111,455291,232853),(5,952691,811493,512579,455093,216431),(5,972431,951557,910583,455093,103511)]
      (by decide +kernel)
  have b78 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 79577757649166349120383816363 ≤ p ∧ p < 138737832627090641286196527419 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _
      [(2,972431,810443,512579,455093,216431),(13,972431,811493,476111,455291,232853),(2,972431,952691,476111,405221,222863),(5,910583,810443,512579,476111,222863),
       (2,972431,810443,476111,455291,237821),(5,952691,951557,455291,455093,216431),(2,951557,910583,476111,442271,222863),(2,952691,951557,910583,442271,111431),
       (2,952691,951557,810443,237821,232853),(5,972431,952691,455291,442271,222863),(2,951557,811493,512579,442271,237821),(7,952691,951557,512579,405221,222863),
       (5,951557,811493,512579,455291,233267),(5,972431,811493,810443,405221,165527),(5,972431,951557,455291,442271,232853),(2,972431,512579,476111,455291,405221),
       (2,952691,951557,910583,512579,103511),(5,952691,951557,512579,405221,233267),(5,952691,951557,476111,442271,232853),(2,972431,952691,512579,405221,233267),
       (5,972431,951557,476111,442271,232853),(2,972431,952691,476111,442271,232853),(5,972431,952691,951557,232853,222863),(2,972431,952691,910583,233267,232853),
       (7,952691,951557,810443,381077,165527),(2,952691,951557,476111,455093,237821),(11,951557,512579,476111,455093,442271),(2,972431,910583,512579,442271,232853),
       (2,972431,952691,951557,512579,103511),(5,952691,910583,512579,455093,232853),(31,952691,910583,512579,455291,233267),(2,972431,952691,951557,512579,106031),
       (7,972431,952691,512579,476111,216431),(2,972431,951557,512579,455093,237821),(2,952691,951557,512579,476111,233267),(2,951557,811493,810443,381077,216431),
       (13,811493,810443,455291,442271,405221),(5,972431,910583,810443,455291,165527),(2,972431,910583,811493,455291,165527),(5,952691,810443,455291,405221,381077),
       (7,952691,811493,810443,405221,216431),(17,910583,811493,810443,405221,233267),(2,972431,952691,811493,455291,165527),(2,952691,951557,910583,811493,86573),
       (2,952691,810443,455291,442271,381077),(2,952691,811493,810443,442271,216431),(2,952691,910583,455093,405221,381077),(2,910583,811493,810443,442271,233267),
       (2,952691,810443,476111,442271,381077),(2,951557,810443,455093,442271,405221),(11,952691,810443,455093,442271,405221),(19,910583,811493,476111,442271,405221),
       (5,972431,811493,476111,442271,381077),(13,951557,811493,810443,455291,222863),(2,952691,811493,476111,455093,381077),(5,952691,951557,810443,405221,216431),
       (2,910583,811493,512579,455093,381077),(2,952691,810443,476111,442271,405221),(2,952691,811493,810443,455291,233267),(2,972431,810443,476111,442271,405221),
       (7,972431,952691,811493,405221,222863),(2,972431,910583,811493,442271,216431),(2,951557,910583,811493,455093,216431),(11,952691,910583,810443,455291,216431)]
      (by decide +kernel)
  have b79 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 138737832627090641286196527419 ≤ p ∧ p < 1267650600228229401496703205376 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _
      [(2,952691,910583,811493,455291,216431),(2,910583,811493,512579,455093,405221),(2,972431,951557,810443,405221,232853),(2,972431,910583,811493,455291,216431),
       (2,951557,910583,476111,455093,381077),(2,952691,811493,810443,512579,222863),(2,910583,811493,810443,512579,233267),(2,951557,811493,476111,455093,442271),
       (11,952691,951557,476111,455291,381077),(5,972431,951557,811493,476111,216431),(5,952691,951557,810443,455291,232853),(2,952691,951557,910583,442271,216431),
       (11,951557,910583,512579,442271,405221),(2,972431,952691,910583,405221,233267),(2,910583,810443,512579,476111,455093),(5,952691,910583,476111,455291,442271),
       (5,952691,951557,810443,476111,237821),(2,951557,810443,512579,476111,442271),(5,952691,910583,811493,512579,232853),(19,951557,910583,811493,512579,233267),
       (11,972431,952691,910583,455291,222863),(2,972431,910583,810443,512579,232853),(2,952691,910583,810443,512579,237821),(2,952691,810443,512579,476111,455093),
       (5,952691,951557,910583,442271,237821),(2,952691,951557,810443,512579,233267),(5,972431,951557,512579,476111,405221),(2,972431,952691,910583,476111,232853),
       (2,972431,951557,512579,455291,442271),(5,972431,952691,910583,512579,222863),(2,972431,811493,810443,405221,381077),(7,910583,811493,810443,476111,381077),
       (2,952691,910583,811493,405221,381077),(5,952691,811493,810443,455291,381077),(5,972431,952691,810443,405221,381077),(2,952691,910583,810443,442271,405221),
       (17,952691,910583,811493,442271,405221),(2,952691,951557,810443,455093,381077),(5,972431,951557,811493,810443,216431),(2,952691,811493,810443,476111,442271),
       (5,972431,811493,810443,512579,405221),(5,972431,952691,811493,476111,381077),(2,972431,951557,810443,455093,405221),(2,972431,811493,810443,476111,455291),
       (2,972431,952691,811493,455093,405221),(2,910583,811493,810443,512579,476111),(2,952691,951557,810443,455291,442271),(17,972431,952691,910583,810443,216431),
       (2,952691,951557,811493,455093,442271),(5,952691,951557,811493,476111,442271),(5,972431,951557,910583,455291,405221),(5,972431,952691,951557,811493,222863),
       (2,972431,952691,910583,476111,405221),(2,972431,951557,910583,455291,442271),(5,972431,951557,910583,455291,455093),(7,972431,951557,811493,512579,455291),
       (5,952691,951557,910583,476111,455093),(2,972431,951557,811493,810443,405221),(2,972431,952691,910583,810443,381077),(2,972431,951557,910583,811493,381077),
       (2,952691,951557,910583,810443,442271),(2,972431,952691,951557,810443,442271),(5,972431,952691,951557,910583,405221),(2,972431,952691,951557,810443,512579)]
      (by decide +kernel)
  have m0 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 100000000000000000000000000 ≤ p ∧ p < 117871285744622832584296643 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b0 b1
  have m1 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 117871285744622832584296643 ≤ p ∧ p < 133145612874225525110967383 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b2 b3
  have m2 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 133145612874225525110967383 ≤ p ∧ p < 144585069994138942685365319 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b4 b5
  have m3 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 144585069994138942685365319 ≤ p ∧ p < 156953869174131224547096299 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b6 b7
  have m4 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 156953869174131224547096299 ≤ p ∧ p < 169278360767022399337466699 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b8 b9
  have m5 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 169278360767022399337466699 ≤ p ∧ p < 190078525288578608446878467 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b10 b11
  have m6 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 190078525288578608446878467 ≤ p ∧ p < 214009786502380512835530803 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b12 b13
  have m7 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 214009786502380512835530803 ≤ p ∧ p < 248015951666972821074748199 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b14 b15
  have m8 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 248015951666972821074748199 ≤ p ∧ p < 279223108933638621570980663 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b16 b17
  have m9 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 279223108933638621570980663 ≤ p ∧ p < 306069652829332878012377003 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b18 b19
  have m10 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 306069652829332878012377003 ≤ p ∧ p < 330609921931832956808334263 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b20 b21
  have m11 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 330609921931832956808334263 ≤ p ∧ p < 360519666750659302318206563 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b22 b23
  have m12 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 360519666750659302318206563 ≤ p ∧ p < 393806200064490412069555967 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b24 b25
  have m13 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 393806200064490412069555967 ≤ p ∧ p < 442886870118841674897903839 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b26 b27
  have m14 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 442886870118841674897903839 ≤ p ∧ p < 528233718560414784928121039 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b28 b29
  have m15 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 528233718560414784928121039 ≤ p ∧ p < 617696612972803019867767547 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b30 b31
  have m16 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 617696612972803019867767547 ≤ p ∧ p < 677563776996669001009436219 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b32 b33
  have m17 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 677563776996669001009436219 ≤ p ∧ p < 753452677522930958824437419 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b34 b35
  have m18 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 753452677522930958824437419 ≤ p ∧ p < 840958249983592425872360687 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b36 b37
  have m19 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 840958249983592425872360687 ≤ p ∧ p < 959129840892007468642942583 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b38 b39
  have m20 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 959129840892007468642942583 ≤ p ∧ p < 1197387349179364618298224427 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b40 b41
  have m21 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 1197387349179364618298224427 ≤ p ∧ p < 1412879082121089394653381803 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b42 b43
  have m22 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 1412879082121089394653381803 ≤ p ∧ p < 1607604563228686613402393903 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b44 b45
  have m23 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 1607604563228686613402393903 ≤ p ∧ p < 1811158729512927685378030799 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b46 b47
  have m24 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 1811158729512927685378030799 ≤ p ∧ p < 2207512579517560739023159727 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b48 b49
  have m25 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 2207512579517560739023159727 ≤ p ∧ p < 2752247918109445721910503423 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b50 b51
  have m26 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 2752247918109445721910503423 ≤ p ∧ p < 3124081080367646803640388323 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b52 b53
  have m27 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 3124081080367646803640388323 ≤ p ∧ p < 3586198011707458840538922683 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b54 b55
  have m28 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 3586198011707458840538922683 ≤ p ∧ p < 4282750352088443212657744619 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b56 b57
  have m29 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 4282750352088443212657744619 ≤ p ∧ p < 5670222361228174139477860187 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b58 b59
  have m30 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 5670222361228174139477860187 ≤ p ∧ p < 6690744727841509252256374403 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b60 b61
  have m31 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 6690744727841509252256374403 ≤ p ∧ p < 7740273979187186146239268679 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b62 b63
  have m32 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 7740273979187186146239268679 ≤ p ∧ p < 9427125954780212465056291079 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b64 b65
  have m33 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 9427125954780212465056291079 ≤ p ∧ p < 12621021757516254874955243903 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b66 b67
  have m34 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 12621021757516254874955243903 ≤ p ∧ p < 15924017289293589231564961367 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b68 b69
  have m35 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 15924017289293589231564961367 ≤ p ∧ p < 20756517640879742273712505187 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b70 b71
  have m36 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 20756517640879742273712505187 ≤ p ∧ p < 30182363036613596388331982999 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b72 b73
  have m37 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 30182363036613596388331982999 ≤ p ∧ p < 40657585129382913600367583759 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b74 b75
  have m38 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 40657585129382913600367583759 ≤ p ∧ p < 79577757649166349120383816363 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b76 b77
  have m39 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 79577757649166349120383816363 ≤ p ∧ p < 1267650600228229401496703205376 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b78 b79
  have m40 : ∃ P : Finset ℕ, P.card = 256 ∧ ∀ p ∈ P, 100000000000000000000000000 ≤ p ∧ p < 133145612874225525110967383 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m0 m1
  have m41 : ∃ P : Finset ℕ, P.card = 256 ∧ ∀ p ∈ P, 133145612874225525110967383 ≤ p ∧ p < 156953869174131224547096299 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m2 m3
  have m42 : ∃ P : Finset ℕ, P.card = 256 ∧ ∀ p ∈ P, 156953869174131224547096299 ≤ p ∧ p < 190078525288578608446878467 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m4 m5
  have m43 : ∃ P : Finset ℕ, P.card = 256 ∧ ∀ p ∈ P, 190078525288578608446878467 ≤ p ∧ p < 248015951666972821074748199 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m6 m7
  have m44 : ∃ P : Finset ℕ, P.card = 256 ∧ ∀ p ∈ P, 248015951666972821074748199 ≤ p ∧ p < 306069652829332878012377003 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m8 m9
  have m45 : ∃ P : Finset ℕ, P.card = 256 ∧ ∀ p ∈ P, 306069652829332878012377003 ≤ p ∧ p < 360519666750659302318206563 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m10 m11
  have m46 : ∃ P : Finset ℕ, P.card = 256 ∧ ∀ p ∈ P, 360519666750659302318206563 ≤ p ∧ p < 442886870118841674897903839 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m12 m13
  have m47 : ∃ P : Finset ℕ, P.card = 256 ∧ ∀ p ∈ P, 442886870118841674897903839 ≤ p ∧ p < 617696612972803019867767547 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m14 m15
  have m48 : ∃ P : Finset ℕ, P.card = 256 ∧ ∀ p ∈ P, 617696612972803019867767547 ≤ p ∧ p < 753452677522930958824437419 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m16 m17
  have m49 : ∃ P : Finset ℕ, P.card = 256 ∧ ∀ p ∈ P, 753452677522930958824437419 ≤ p ∧ p < 959129840892007468642942583 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m18 m19
  have m50 : ∃ P : Finset ℕ, P.card = 256 ∧ ∀ p ∈ P, 959129840892007468642942583 ≤ p ∧ p < 1412879082121089394653381803 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m20 m21
  have m51 : ∃ P : Finset ℕ, P.card = 256 ∧ ∀ p ∈ P, 1412879082121089394653381803 ≤ p ∧ p < 1811158729512927685378030799 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m22 m23
  have m52 : ∃ P : Finset ℕ, P.card = 256 ∧ ∀ p ∈ P, 1811158729512927685378030799 ≤ p ∧ p < 2752247918109445721910503423 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m24 m25
  have m53 : ∃ P : Finset ℕ, P.card = 256 ∧ ∀ p ∈ P, 2752247918109445721910503423 ≤ p ∧ p < 3586198011707458840538922683 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m26 m27
  have m54 : ∃ P : Finset ℕ, P.card = 256 ∧ ∀ p ∈ P, 3586198011707458840538922683 ≤ p ∧ p < 5670222361228174139477860187 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m28 m29
  have m55 : ∃ P : Finset ℕ, P.card = 256 ∧ ∀ p ∈ P, 5670222361228174139477860187 ≤ p ∧ p < 7740273979187186146239268679 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m30 m31
  have m56 : ∃ P : Finset ℕ, P.card = 256 ∧ ∀ p ∈ P, 7740273979187186146239268679 ≤ p ∧ p < 12621021757516254874955243903 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m32 m33
  have m57 : ∃ P : Finset ℕ, P.card = 256 ∧ ∀ p ∈ P, 12621021757516254874955243903 ≤ p ∧ p < 20756517640879742273712505187 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m34 m35
  have m58 : ∃ P : Finset ℕ, P.card = 256 ∧ ∀ p ∈ P, 20756517640879742273712505187 ≤ p ∧ p < 40657585129382913600367583759 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m36 m37
  have m59 : ∃ P : Finset ℕ, P.card = 256 ∧ ∀ p ∈ P, 40657585129382913600367583759 ≤ p ∧ p < 1267650600228229401496703205376 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m38 m39
  have m60 : ∃ P : Finset ℕ, P.card = 512 ∧ ∀ p ∈ P, 100000000000000000000000000 ≤ p ∧ p < 156953869174131224547096299 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m40 m41
  have m61 : ∃ P : Finset ℕ, P.card = 512 ∧ ∀ p ∈ P, 156953869174131224547096299 ≤ p ∧ p < 248015951666972821074748199 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m42 m43
  have m62 : ∃ P : Finset ℕ, P.card = 512 ∧ ∀ p ∈ P, 248015951666972821074748199 ≤ p ∧ p < 360519666750659302318206563 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m44 m45
  have m63 : ∃ P : Finset ℕ, P.card = 512 ∧ ∀ p ∈ P, 360519666750659302318206563 ≤ p ∧ p < 617696612972803019867767547 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m46 m47
  have m64 : ∃ P : Finset ℕ, P.card = 512 ∧ ∀ p ∈ P, 617696612972803019867767547 ≤ p ∧ p < 959129840892007468642942583 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m48 m49
  have m65 : ∃ P : Finset ℕ, P.card = 512 ∧ ∀ p ∈ P, 959129840892007468642942583 ≤ p ∧ p < 1811158729512927685378030799 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m50 m51
  have m66 : ∃ P : Finset ℕ, P.card = 512 ∧ ∀ p ∈ P, 1811158729512927685378030799 ≤ p ∧ p < 3586198011707458840538922683 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m52 m53
  have m67 : ∃ P : Finset ℕ, P.card = 512 ∧ ∀ p ∈ P, 3586198011707458840538922683 ≤ p ∧ p < 7740273979187186146239268679 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m54 m55
  have m68 : ∃ P : Finset ℕ, P.card = 512 ∧ ∀ p ∈ P, 7740273979187186146239268679 ≤ p ∧ p < 20756517640879742273712505187 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m56 m57
  have m69 : ∃ P : Finset ℕ, P.card = 512 ∧ ∀ p ∈ P, 20756517640879742273712505187 ≤ p ∧ p < 1267650600228229401496703205376 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m58 m59
  have m70 : ∃ P : Finset ℕ, P.card = 1024 ∧ ∀ p ∈ P, 100000000000000000000000000 ≤ p ∧ p < 248015951666972821074748199 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m60 m61
  have m71 : ∃ P : Finset ℕ, P.card = 1024 ∧ ∀ p ∈ P, 248015951666972821074748199 ≤ p ∧ p < 617696612972803019867767547 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m62 m63
  have m72 : ∃ P : Finset ℕ, P.card = 1024 ∧ ∀ p ∈ P, 617696612972803019867767547 ≤ p ∧ p < 1811158729512927685378030799 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m64 m65
  have m73 : ∃ P : Finset ℕ, P.card = 1024 ∧ ∀ p ∈ P, 1811158729512927685378030799 ≤ p ∧ p < 7740273979187186146239268679 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m66 m67
  have m74 : ∃ P : Finset ℕ, P.card = 1024 ∧ ∀ p ∈ P, 7740273979187186146239268679 ≤ p ∧ p < 1267650600228229401496703205376 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m68 m69
  have m75 : ∃ P : Finset ℕ, P.card = 2048 ∧ ∀ p ∈ P, 100000000000000000000000000 ≤ p ∧ p < 617696612972803019867767547 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m70 m71
  have m76 : ∃ P : Finset ℕ, P.card = 2048 ∧ ∀ p ∈ P, 617696612972803019867767547 ≤ p ∧ p < 7740273979187186146239268679 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m72 m73
  have m77 : ∃ P : Finset ℕ, P.card = 4096 ∧ ∀ p ∈ P, 100000000000000000000000000 ≤ p ∧ p < 7740273979187186146239268679 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m75 m76
  have m78 : ∃ P : Finset ℕ, P.card = 5120 ∧ ∀ p ∈ P, 100000000000000000000000000 ≤ p ∧ p < 1267650600228229401496703205376 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m77 m74
  exact m78

end Supply

/-- Uniform in the cutoff X. -/
theorem density_bound {C X : ℕ} (hX : 0 < X) (hC : C ≤ 10^133090) :
    C * ((Icc 1 X).filter fun m =>
      406243367493841979793895954534636025425559608633637293738832341731362624742298325872806776451902486663286021491825599539182945271492445886715200395343320588797926081396575791865631764567287135655578755165 ∣ m ∧
      ((range (4*m+2)).filter fun p : ℕ =>
        p.Prime ∧ Odd p ∧ p-1 ∣ 4*m ∧ Nat.Coprime p (4*m/(p-1))).card ≤ 1).card < X := by
  obtain ⟨P,pc,hp⟩ := Supply.pool
  refine Rate.small hX hC P pc (fun p h => ⟨(hp p h).2.2.1,(hp p h).1⟩)
    _ (filter_subset _ _) ?_
  intro m hm
  obtain ⟨mem,hd,few⟩ := mem_filter.mp hm
  exact (card_le_card (Forced.missing (mem_Icc.mp mem).1 hd P
    (fun p h => (hp p h).2.2))).trans few



theorem forced_size {m : ℕ} (hm : 0 < m) (hd : 406243367493841979793895954534636025425559608633637293738832341731362624742298325872806776451902486663286021491825599539182945271492445886715200395343320588797926081396575791865631764567287135655578755165 ∣ m) :
    10 ^ (26 * (5120 - ((range (4*m+2)).filter fun p : ℕ =>
      p.Prime ∧ Odd p ∧ p-1 ∣ 4*m ∧ Nat.Coprime p (4*m/(p-1))).card)) ≤ m := by
  obtain ⟨P,pc,hp⟩ := Supply.pool
  rw [← pc, pow_mul]
  exact Forced.many hm hd P (fun p h => (hp p h).2.2) (fun p h => (hp p h).1)

theorem large {m : ℕ} (hm : 0 < m) (hd : 406243367493841979793895954534636025425559608633637293738832341731362624742298325872806776451902486663286021491825599539182945271492445886715200395343320588797926081396575791865631764567287135655578755165 ∣ m)
    (bad : ¬ ∃ a b : ℕ, a ≠ b ∧ IsTodaPrime m a ∧ IsTodaPrime m b) :
    10^133094 ≤ m := by
  have few := (OMA.R_arxiv_2511_19744_R3.card_le_one_iff_no_pair hm).mpr bad
  exact le_trans (pow_le_pow_right₀ (by decide : 1 ≤ (10 : ℕ)) (show (133094 : ℕ) ≤ 26 * (5120 - _) from (Nat.mul_le_mul_left 26 (Nat.sub_le_sub_left few 5120))))
    (forced_size hm hd)

theorem pointwise (one : H1) (two : H2) (k : ℕ) (hk : 0 < k) :
    let M : ℕ := 406243367493841979793895954534636025425559608633637293738832341731362624742298325872806776451902486663286021491825599539182945271492445886715200395343320588797926081396575791865631764567287135655578755165
    ∃ a b : ℕ, a ≠ b ∧ IsTodaPrime (M*k) a ∧ IsTodaPrime (M*k) b := by
  let M : ℕ := 406243367493841979793895954534636025425559608633637293738832341731362624742298325872806776451902486663286021491825599539182945271492445886715200395343320588797926081396575791865631764567287135655578755165
  have hm : 0 < M := by decide
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have pos := Nat.mul_pos hm hk
    by_contra bad
    have big := large pos (dvd_mul_right M k) bad
    have gt : 1 < k := by
      by_contra! h
      have low : M < 10^133094 := (show M < 10^210 by decide).trans_le
        (pow_le_pow_right₀ (by decide : 1 ≤ (10 : ℕ)) (by decide : 210 ≤ 133094))
      exact low.not_ge (big.trans (by simpa using Nat.mul_le_mul_left M h))
    have prev (i : ℕ) (hi : 0 < i) (lt : i < k) :
        ∃ a b : ℕ, a ≠ b ∧ IsTodaPrime (M*i) a ∧ IsTodaPrime (M*i) b := ih i lt hi
    have drop (r : ℕ) (hr : r.Prime) (div : r ∣ k) : IsTodaPrime (M*(k/r)) r := by
      have hi := Nat.div_pos (Nat.le_of_dvd hk div) hr.pos
      have step := Desc.lose (Nat.mul_pos hm hi) hr (prev _ hi (Nat.div_lt_self hk hr.one_lt))
      rw [mul_assoc, Nat.div_mul_cancel div] at step
      exact (step bad).1
    obtain ⟨odd,sq,cop,fac⟩ := Fresh.restrict hm hk drop Desc.not_dvd
    by_cases three : 3 ∣ k
    · obtain ⟨p,hp,pred⟩ := Smallest.seed Desc.lose Desc.not_dvd hm gt prev bad
      obtain ⟨t,dt,rfl⟩ := Divisors.index hp.1 hp.2.1 pred
      have skip := Desc.not_dvd hp
      have lt : 1 < t := by
        have ne : 2*t+1 ≠ 3 := fun e => skip (e.symm ▸ dvd_mul_of_dvd_right three M)
        have := hp.1.two_le
        omega
      obtain ⟨d,dvd,ne,pr,no⟩ := two t dt lt hp.1 k odd sq cop fac big three skip
      exact bad ⟨_,_, by omega, hp, Divisors.candidate pos dvd pr no⟩
    · obtain ⟨d,dvd,gt,pr,no⟩ := one k odd sq cop fac big three
      have nt : ¬ 3 ∣ M*k := fun e =>
        (Nat.prime_three.dvd_mul.mp e).elim (by decide : ¬ 3 ∣ M) three
      have p3 : IsTodaPrime (M*k) 3 :=
        Divisors.candidate pos (one_dvd _) Nat.prime_three nt
      exact bad ⟨_,_, by omega, p3, Divisors.candidate pos dvd pr no⟩

namespace Three
open Supply

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem from_rows (M : ℕ) (Q : List ℕ) (hq : ∀ q ∈ Q, Nat.Prime q)
    (l u n : ℕ) (R : List (ℕ × ℕ × ℕ × ℕ × ℕ))
    (ok :
      let v := fun r : ℕ × ℕ × ℕ × ℕ × ℕ =>
        4 * r.2.1 * r.2.2.1 * r.2.2.2.1 * r.2.2.2.2 + 1
      R.length = n ∧ (R.map v).IsChain (· < ·) ∧
      (R.map v).all (fun p => decide (l ≤ p ∧ p < u)) = true ∧
      R.all (fun r =>
        let p := v r
        let a := r.1
        let f := [2,r.2.1,r.2.2.1,r.2.2.2.1,r.2.2.2.2]
        let z := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1%p)
          (fun _ g i => let x := g (i/2); x*x*a^(i%2)%p) 62
        decide (1 < p ∧ p < 2^62 ∧ p%2 = 1 ∧ p-1 ∣ 4*M ∧ p-1 ∣ f.prod^2) &&
          f.all (fun q => Q.contains q) && z (p-1) == 1 &&
          f.all (fun q => z ((p-1)/q) != 1)) = true) :
    ∃ P : Finset ℕ, P.card = n ∧ ∀ p ∈ P, l ≤ p ∧ p < u ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := by
  let v := fun r : ℕ × ℕ × ℕ × ℕ × ℕ =>
    4 * r.2.1 * r.2.2.1 * r.2.2.2.1 * r.2.2.2.2 + 1
  obtain ⟨len,chain,bnd,all⟩ := ok
  have eq : n = (R.map v).length := by rw [List.length_map,len]
  rw [eq]
  apply Assemble.of_list (R.map v)
  · intro p hp
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
    have chk := List.all_eq_true.mp all r hr
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at chk
    obtain ⟨⟨⟨⟨hlt,hub,odd,dvd,fact⟩,qs⟩,prime⟩,proper⟩ := chk
    refine ⟨?_,Nat.odd_iff.mpr odd,dvd⟩
    apply lower_lucas (v r) 62 r.1 [2,r.2.1,r.2.2.1,r.2.2.2.1,r.2.2.2.2]
    · intro q h
      exact hq _ (List.contains_iff_mem.mp (List.all_eq_true.mp qs _ h))
    · exact ⟨hlt,hub,fact,prime,proper⟩
  · refine ⟨chain, fun p hp => ?_⟩
    exact of_decide_eq_true (List.all_eq_true.mp bnd p hp)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem pool :
    ∃ P : Finset ℕ, P.card = 8192 ∧ ∀ p ∈ P, 10000000000000000 ≤ p ∧ p < 4611686018427387904 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*727991791087211312789015422315817550099873243266027612335569076022700465396313397062968553441064420384550501786313799276749783642052155382564799589974762986727067048308401778077891667102171615651997294402329200758044312600305395169911642471746361873642717947 := by
  let M : ℕ := 727991791087211312789015422315817550099873243266027612335569076022700465396313397062968553441064420384550501786313799276749783642052155382564799589974762986727067048308401778077891667102171615651997294402329200758044312600305395169911642471746361873642717947
  let Q : List ℕ := [2,3,7,13,29,43,53,59,79,107,157,173,317,347,349,547,643,709,743,827,1039,1093,1487,1499,2083,2213,2237,2423,2437,2837,2999,3319,3613,4157,4373,4397,4583,4603,4957,5279,6163,6637,6709,7717,8243,8269,8747,8923,9203,9323,9749,10267,10559,10739,11579,12413,14533,14879,16487,16693,17989,18149,18413,19319,19853,20533,21503,23159,24943,25253,26557,27067,27967,29077,29759,30103]
  have hq : ∀ q ∈ Q, Nat.Prime q := by
    intro q hq
    simp only [Q,List.mem_cons,List.not_mem_nil,or_false] at hq
    repeat' first | subst q | rcases hq with rfl | hq
    all_goals norm_num
  -- Each row gives the witness and four zero-based indices into Q.
  let expand := fun r : ℕ × ℕ × ℕ × ℕ × ℕ =>
    (r.1,Q.getD r.2.1 0,Q.getD r.2.2.1 0,Q.getD r.2.2.2.1 0,Q.getD r.2.2.2.2 0)
  have b0 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 10000000000000000 ≤ p ∧ p < 10184306900082989 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,73,64,55,14),(2,56,48,43,27),(2,74,67,41,15),(2,57,46,35,34),
       (2,59,49,41,27),(2,66,64,45,17),(2,58,54,46,23),(2,67,57,30,27),
       (2,71,61,49,15),(2,67,66,37,21),(2,67,56,54,16),(2,74,68,66,10),
       (2,63,53,38,28),(2,55,53,43,28),(3,74,54,51,17),(2,72,69,65,11),
       (2,57,53,52,22),(2,70,58,43,18),(2,54,47,39,37),(2,61,57,33,26),
       (2,71,68,66,11),(2,70,44,43,22),(2,56,54,40,27),(2,69,55,43,20),
       (2,65,58,31,26),(2,71,65,45,15),(2,65,58,38,23),(2,72,69,51,13),
       (2,75,61,56,12),(2,61,56,36,24),(2,60,48,36,31),(2,71,56,40,20),
       (2,75,57,46,16),(2,74,43,38,25),(2,75,63,55,14),(2,65,58,54,16),
       (2,62,45,36,32),(2,70,67,38,19),(2,61,56,46,21),(2,73,61,34,21),
       (2,70,64,46,15),(2,53,42,41,39),(2,65,60,48,18),(2,74,55,48,18),
       (2,57,55,48,22),(2,68,45,44,22),(2,74,67,42,15),(2,62,53,39,27),
       (2,63,47,41,25),(2,60,44,43,25),(2,74,58,57,13),(2,72,68,27,23),
       (2,54,51,46,28),(2,52,46,45,31),(2,53,50,42,32),(2,63,46,40,28),
       (2,73,65,29,23),(2,61,49,40,28),(2,65,55,42,22),(2,66,57,56,15),
       (2,75,44,32,29),(2,54,53,40,31),(2,63,52,35,29),(2,69,68,54,14)])
      (by decide +kernel)
  have b1 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 10184306900082989 ≤ p ∧ p < 10433017272134453 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,68,61,46,16),(2,73,71,49,13),(2,65,64,30,24),(2,74,61,57,12),
       (2,73,45,34,27),(2,60,56,47,21),(2,61,48,37,31),(2,61,46,43,24),
       (2,73,47,35,26),(2,57,55,41,24),(2,64,53,32,31),(2,69,52,37,24),
       (2,73,57,29,24),(2,75,55,37,22),(2,49,47,42,36),(2,75,71,61,11),
       (2,71,58,43,18),(2,62,56,48,20),(2,56,46,37,34),(2,64,49,41,24),
       (2,60,40,39,34),(2,67,56,53,17),(2,74,63,30,22),(2,68,57,50,17),
       (2,54,53,49,25),(2,59,51,39,29),(2,66,63,33,22),(2,74,42,39,28),
       (2,71,49,37,25),(2,63,56,35,24),(2,66,62,46,18),(2,66,62,34,22),
       (2,58,51,36,31),(2,54,45,40,34),(2,72,57,46,17),(2,56,50,46,24),
       (2,59,43,36,34),(2,58,46,38,32),(2,74,69,33,19),(2,66,46,36,30),
       (2,65,62,37,22),(2,69,64,57,13),(2,73,57,49,16),(2,68,53,49,20),
       (2,75,71,62,11),(2,72,65,45,15),(2,68,65,56,14),(2,63,50,48,23),
       (2,75,46,41,22),(2,73,68,51,14),(2,69,52,47,21),(2,47,44,43,36),
       (2,59,53,34,31),(2,61,47,41,27),(2,50,46,40,38),(2,50,46,41,37),
       (2,53,45,42,34),(2,60,46,36,32),(2,51,46,41,34),(2,63,43,40,29),
       (2,71,70,31,21),(2,69,51,48,21),(2,66,63,60,14),(2,67,43,35,31)])
      (by decide +kernel)
  have b2 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 10433017272134453 ≤ p ∧ p < 10621573013859989 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,67,49,38,28),(2,67,51,38,25),(2,65,59,48,19),(2,75,67,39,17),
       (2,45,43,41,40),(2,67,45,40,25),(2,70,53,35,24),(2,63,43,39,31),
       (2,73,70,50,13),(2,57,52,37,32),(2,55,54,34,33),(2,64,63,36,22),
       (2,59,52,42,25),(2,73,63,26,24),(2,59,51,37,31),(2,47,45,43,37),
       (2,69,60,39,21),(2,70,43,39,27),(2,58,46,34,33),(2,53,47,44,31),
       (2,74,46,33,27),(2,60,52,37,30),(2,63,47,36,31),(2,57,46,36,35),
       (2,50,45,40,39),(2,64,60,31,25),(2,64,58,43,20),(2,59,44,39,32),
       (2,74,73,63,10),(2,68,67,33,21),(2,66,60,52,16),(2,69,51,33,28),
       (2,62,57,37,24),(2,70,61,28,26),(2,66,63,47,17),(2,72,60,58,12),
       (2,73,58,39,20),(2,55,45,40,33),(2,62,46,42,28),(2,69,59,30,24),
       (2,67,53,34,27),(2,57,51,43,26),(2,70,50,37,25),(2,75,45,34,27),
       (2,64,58,50,19),(2,71,63,27,24),(2,69,51,37,25),(2,69,51,49,21),
       (2,62,47,41,27),(2,75,72,61,11),(2,64,53,34,29),(2,68,54,35,24),
       (3,72,44,43,22),(2,65,57,33,24),(2,70,61,41,19),(2,68,54,40,22),
       (2,70,62,32,23),(2,62,60,32,25),(2,70,56,36,23),(2,60,56,36,25),
       (2,58,53,39,29),(2,73,41,36,30),(2,66,52,39,25),(2,75,67,37,19)])
      (by decide +kernel)
  have b3 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 10621573013859989 ≤ p ∧ p < 10787690232862013 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,65,54,36,28),(2,72,57,43,19),(2,61,57,35,26),(2,67,61,47,17),
       (2,73,69,28,22),(2,71,54,51,19),(2,72,51,47,20),(2,67,55,47,20),
       (2,70,50,37,26),(2,69,58,40,20),(2,67,50,39,26),(2,54,52,50,26),
       (2,60,53,37,30),(2,52,48,45,31),(2,56,50,41,29),(2,66,61,48,18),
       (2,74,60,42,18),(2,74,46,36,26),(2,55,52,48,25),(2,69,59,54,15),
       (2,63,42,38,33),(2,66,60,53,16),(2,58,56,37,27),(2,57,47,37,34),
       (2,66,60,50,17),(2,50,47,42,36),(2,63,52,34,30),(2,62,43,41,29),
       (2,64,50,41,24),(2,73,72,25,22),(2,48,46,42,38),(2,61,49,39,30),
       (2,74,73,47,13),(2,64,62,42,21),(2,55,52,40,31),(2,57,45,38,35),
       (2,56,55,38,30),(2,73,69,28,23),(2,66,61,29,27),(2,68,46,45,22),
       (2,49,46,41,38),(2,74,73,29,21),(2,58,55,46,23),(2,69,60,29,24),
       (2,57,47,37,35),(2,67,41,40,29),(2,73,63,46,15),(2,66,64,61,13),
       (2,71,50,49,21),(2,74,70,50,14),(2,58,51,35,32),(2,75,50,40,22),
       (2,73,61,40,19),(2,72,52,34,24),(2,74,47,33,28),(2,71,52,31,29),
       (2,66,50,40,24),(2,60,48,42,27),(2,59,48,39,31),(2,69,55,45,20),
       (2,68,53,48,21),(2,48,45,42,39),(2,57,50,47,24),(2,56,49,41,30)])
      (by decide +kernel)
  have b4 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 10787690232862013 ≤ p ∧ p < 10957360441202237 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,73,42,41,24),(2,74,73,64,10),(2,73,45,37,28),(2,66,61,31,24),
       (2,71,62,32,23),(2,54,51,49,28),(2,71,49,35,28),(2,72,52,35,24),
       (2,67,57,39,22),(2,62,59,55,17),(2,63,51,40,25),(2,55,43,40,36),
       (2,75,58,28,26),(2,74,49,47,21),(2,68,42,41,28),(2,65,58,32,25),
       (2,56,55,42,26),(2,74,69,27,22),(2,75,63,26,24),(2,64,61,32,24),
       (2,53,48,45,31),(2,72,71,51,14),(2,71,56,41,20),(2,71,54,33,24),
       (2,60,59,45,21),(2,55,53,48,25),(2,71,63,57,14),(2,50,49,45,32),
       (2,66,63,35,22),(2,63,48,37,31),(2,66,42,41,29),(2,69,64,27,26),
       (2,62,60,54,17),(2,63,53,46,23),(2,72,70,52,13),(2,69,57,50,18),
       (2,74,47,32,29),(2,73,72,52,12),(2,67,40,39,32),(2,72,58,28,27),
       (2,63,47,34,32),(2,75,58,41,19),(2,75,60,37,21),(2,67,65,43,18),
       (2,59,53,36,31),(2,72,61,32,22),(2,64,53,39,27),(2,75,68,27,23),
       (2,72,71,27,22),(2,68,59,34,23),(2,69,57,30,27),(2,49,45,42,39),
       (2,54,50,39,36),(2,70,57,50,17),(2,51,46,41,36),(2,75,71,26,23),
       (2,74,69,35,19),(2,53,44,42,37),(2,74,47,37,26),(2,63,51,40,26),
       (2,47,46,41,39),(2,58,45,44,28),(2,71,48,39,24),(2,65,63,53,16)])
      (by decide +kernel)
  have b5 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 10957360441202237 ≤ p ∧ p < 11139503828126117 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,55,48,41,32),(2,74,61,56,14),(2,72,50,42,23),(2,65,48,34,31),
       (2,70,65,37,21),(2,65,47,39,29),(2,64,48,40,28),(2,73,49,33,28),
       (2,58,46,36,33),(2,68,64,42,19),(2,56,47,46,27),(2,53,52,42,32),
       (2,66,57,45,20),(2,74,63,37,20),(2,63,61,52,18),(2,72,53,35,24),
       (2,72,53,40,22),(2,75,58,42,19),(2,72,66,40,18),(2,67,60,49,17),
       (2,57,42,41,33),(2,59,57,38,26),(2,71,43,35,30),(2,72,63,49,15),
       (2,74,42,37,30),(2,70,63,32,22),(2,51,50,41,33),(2,67,49,39,27),
       (2,72,50,33,28),(2,67,57,43,20),(2,75,62,42,18),(2,53,49,48,30),
       (2,68,59,30,25),(2,70,61,43,18),(2,63,54,44,23),(2,58,56,52,21),
       (2,66,53,32,31),(2,60,59,55,18),(2,62,48,42,28),(2,60,41,39,35),
       (2,67,62,46,18),(2,73,38,35,34),(2,62,54,36,29),(2,63,47,41,27),
       (2,70,67,44,15),(2,74,46,35,27),(2,68,60,33,22),(2,65,48,41,25),
       (2,75,55,38,23),(2,74,51,46,20),(2,61,52,50,22),(2,71,48,37,27),
       (2,74,68,39,17),(2,74,62,56,14),(2,64,41,37,36),(2,54,46,45,31),
       (2,58,44,40,31),(2,64,49,40,28),(2,66,58,52,18),(2,74,61,38,20),
       (2,67,55,34,25),(2,64,63,41,21),(2,71,66,46,15),(2,66,47,34,31)])
      (by decide +kernel)
  have b6 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 11139503828126117 ≤ p ∧ p < 11348689523742317 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,73,59,47,16),(2,59,46,39,32),(2,64,63,30,27),(2,67,62,35,22),
       (2,65,62,47,19),(2,73,46,38,25),(2,70,41,39,30),(2,65,54,53,21),
       (2,70,56,46,19),(2,72,56,36,23),(2,75,72,25,23),(2,55,50,39,34),
       (2,72,51,35,25),(2,57,49,36,35),(2,61,58,56,16),(2,61,51,42,26),
       (2,66,65,61,14),(2,70,52,42,22),(2,56,50,47,25),(2,59,52,35,32),
       (3,67,46,41,24),(2,57,48,40,31),(2,58,53,52,23),(2,72,56,41,20),
       (2,58,53,39,30),(2,58,41,40,33),(2,53,48,40,37),(2,58,49,44,25),
       (2,75,66,55,14),(2,49,47,43,34),(2,74,50,34,25),(2,65,62,38,23),
       (2,62,51,38,30),(2,62,57,55,19),(2,71,49,37,27),(2,74,70,51,13),
       (2,70,54,35,24),(2,70,66,31,22),(2,64,62,49,19),(2,62,61,43,21),
       (2,71,52,41,22),(2,70,52,48,21),(2,71,47,39,25),(2,65,57,40,23),
       (2,54,52,39,34),(2,68,48,45,22),(2,62,57,56,17),(2,63,56,42,23),
       (2,51,49,42,35),(2,63,56,48,21),(2,68,57,53,17),(2,61,45,41,29),
       (2,70,48,43,23),(2,69,57,32,24),(2,72,53,31,29),(2,73,50,42,22),
       (2,51,47,42,37),(2,60,58,36,24),(2,61,47,40,29),(2,66,63,44,19),
       (2,59,53,34,32),(2,66,64,30,25),(2,70,67,56,12),(2,73,45,33,29)])
      (by decide +kernel)
  have b7 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 11348689523742317 ≤ p ∧ p < 11553001478891429 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,53,52,51,28),(2,67,63,29,26),(2,62,59,40,23),(2,69,68,44,15),
       (2,66,51,39,28),(2,53,49,40,37),(2,70,52,33,28),(2,73,66,34,20),
       (2,70,49,43,22),(2,59,48,45,26),(2,66,58,43,20),(2,73,53,34,24),
       (2,70,61,28,27),(2,73,71,34,19),(2,70,66,42,18),(2,70,63,42,19),
       (2,62,45,43,27),(2,57,45,43,30),(2,69,60,50,16),(2,68,62,46,17),
       (2,71,56,50,18),(2,71,68,43,15),(2,68,54,41,22),(2,75,55,51,18),
       (2,54,45,44,32),(2,75,48,37,26),(2,71,55,51,19),(2,68,52,32,30),
       (2,53,47,44,32),(2,63,47,36,32),(2,71,60,45,17),(2,65,56,54,19),
       (2,64,58,52,19),(2,66,58,50,19),(2,67,45,40,27),(2,58,55,49,23),
       (2,61,50,41,28),(2,73,63,40,19),(2,58,41,39,38),(2,75,58,39,21),
       (2,66,64,30,26),(2,59,56,39,26),(2,57,54,37,32),(2,57,52,44,25),
       (2,72,40,37,32),(2,75,72,36,18),(2,70,53,48,21),(2,64,62,39,22),
       (2,64,59,33,24),(2,73,43,39,27),(2,51,44,43,35),(2,64,41,38,35),
       (2,66,63,31,24),(2,66,41,37,34),(2,75,51,33,26),(2,69,54,35,26),
       (2,71,39,37,34),(2,69,68,35,20),(2,60,59,37,24),(2,66,47,42,26),
       (2,60,49,44,24),(2,56,45,41,32),(2,69,59,37,22),(2,64,60,32,26)])
      (by decide +kernel)
  have b8 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 11553001478891429 ≤ p ∧ p < 11749237948520309 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,73,71,42,15),(2,70,53,50,20),(2,70,53,33,28),(2,62,53,50,23),
       (2,66,45,42,27),(2,68,67,36,21),(2,70,58,49,17),(2,63,44,34,33),
       (2,75,61,44,16),(2,75,43,33,30),(2,73,61,41,19),(2,69,46,34,30),
       (2,58,57,39,26),(2,69,43,38,30),(2,75,43,35,29),(2,57,46,40,32),
       (2,66,50,41,24),(2,62,56,32,30),(2,71,61,28,27),(2,75,70,41,15),
       (2,64,42,38,35),(2,53,43,41,39),(2,66,42,37,34),(2,72,50,34,28),
       (2,67,61,31,24),(2,70,59,34,23),(2,69,55,47,20),(2,72,49,37,27),
       (2,68,64,53,15),(2,74,67,43,15),(2,63,54,46,22),(2,64,55,39,26),
       (2,67,61,49,18),(2,62,45,37,33),(2,73,64,27,24),(2,64,43,42,29),
       (2,64,62,53,18),(2,62,44,35,34),(2,55,52,40,32),(2,73,62,28,26),
       (2,64,63,48,19),(2,75,50,31,30),(2,65,40,39,34),(2,66,59,57,15),
       (2,60,59,35,25),(2,64,56,50,20),(2,74,64,26,25),(2,61,56,38,26),
       (2,70,64,42,19),(2,75,73,63,11),(2,65,53,47,22),(2,53,48,47,31),
       (2,65,63,47,19),(2,60,59,47,21),(2,75,70,52,13),(2,73,52,36,24),
       (2,60,49,40,29),(2,59,58,50,21),(2,75,62,59,12),(2,68,60,35,22),
       (2,75,60,38,21),(2,68,47,35,30),(2,75,60,27,26),(2,74,65,35,21)])
      (by decide +kernel)
  have b9 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 11749237948520309 ≤ p ∧ p < 12018876355191437 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,73,49,32,30),(2,73,57,55,15),(2,73,62,41,19),(2,68,43,37,31),
       (2,52,49,45,32),(2,61,60,44,21),(2,70,67,46,15),(2,66,45,36,32),
       (2,71,53,33,28),(2,55,43,42,36),(2,67,56,32,27),(2,67,51,45,23),
       (2,74,41,40,27),(2,61,47,46,24),(2,60,58,31,30),(2,63,45,40,30),
       (2,72,59,47,17),(2,70,68,30,22),(2,61,55,34,30),(2,57,52,43,28),
       (2,70,47,35,29),(2,62,49,45,24),(2,54,52,39,36),(2,65,57,49,20),
       (2,58,47,37,34),(2,75,71,35,19),(2,72,62,58,14),(2,70,63,52,15),
       (2,74,44,38,28),(2,69,43,36,31),(2,58,55,50,22),(2,57,44,39,36),
       (2,57,54,45,24),(2,74,69,32,21),(2,62,40,39,38),(2,57,46,38,37),
       (2,70,59,30,26),(2,64,57,33,27),(2,66,52,34,30),(2,69,40,37,33),
       (2,56,42,40,38),(2,73,49,39,24),(2,58,42,40,34),(2,67,53,32,31),
       (2,72,43,41,24),(2,58,50,47,24),(2,57,45,39,37),(2,75,71,42,15),
       (2,64,46,45,24),(2,68,51,39,25),(2,75,41,39,29),(2,71,53,37,26),
       (2,64,57,36,25),(2,58,54,52,22),(2,73,45,33,30),(2,54,47,41,34),
       (2,75,61,41,19),(2,74,43,37,29),(2,74,68,54,14),(2,63,43,42,30),
       (2,60,52,34,32),(2,75,48,32,30),(2,55,50,46,29),(2,69,61,34,23)])
      (by decide +kernel)
  have b10 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 12018876355191437 ≤ p ∧ p < 12247129795549997 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,74,63,58,12),(2,70,52,35,28),(2,66,63,46,19),(2,65,50,33,32),
       (2,72,64,32,23),(2,67,57,52,19),(2,75,73,33,19),(2,59,56,34,29),
       (2,71,60,33,22),(2,59,52,43,25),(2,74,69,67,11),(2,66,62,48,19),
       (2,66,63,41,21),(2,61,58,33,27),(2,61,44,36,35),(2,51,45,43,37),
       (2,72,43,42,24),(2,57,51,47,25),(2,73,63,32,22),(2,57,46,39,35),
       (2,55,49,48,29),(2,60,58,49,21),(2,54,52,44,30),(2,68,60,40,21),
       (2,73,70,68,10),(2,69,58,30,27),(2,61,56,43,22),(2,53,47,46,32),
       (2,56,53,49,24),(2,74,58,33,22),(2,67,47,41,25),(2,73,61,58,14),
       (2,65,48,41,27),(2,70,53,34,28),(2,74,51,41,23),(2,65,53,40,26),
       (2,65,45,38,32),(2,48,46,44,36),(2,74,51,31,30),(2,75,57,55,15),
       (2,74,48,36,27),(2,72,57,30,28),(2,53,51,41,33),(2,63,60,32,27),
       (2,60,45,40,31),(2,65,53,37,30),(2,60,59,36,25),(2,49,48,43,37),
       (2,74,51,42,22),(2,67,52,33,30),(2,66,65,53,16),(2,67,66,44,18),
       (2,67,52,35,29),(2,58,42,41,33),(2,68,44,42,25),(2,73,72,32,20),
       (2,68,59,42,21),(2,71,60,29,25),(2,64,60,44,20),(2,73,64,44,16),
       (2,71,55,34,24),(2,73,56,50,18),(2,65,55,38,27),(2,59,53,43,25)])
      (by decide +kernel)
  have b11 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 12247129795549997 ≤ p ∧ p < 12510886695228917 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,69,65,28,27),(2,54,49,40,37),(2,71,52,35,28),(2,74,53,37,24),
       (2,59,50,41,29),(2,70,62,50,16),(2,56,54,46,24),(2,74,72,52,14),
       (2,66,57,37,24),(2,58,54,43,24),(2,69,62,51,16),(2,51,49,43,33),
       (2,73,56,30,27),(2,75,69,54,14),(2,62,49,38,32),(2,73,65,38,20),
       (2,73,56,51,17),(2,60,55,40,26),(2,72,65,27,25),(2,73,63,39,20),
       (2,59,52,40,29),(2,61,55,48,22),(2,68,60,29,27),(2,67,47,40,27),
       (2,65,45,34,33),(2,68,55,42,22),(2,57,49,42,31),(2,73,62,39,21),
       (2,71,47,39,27),(2,59,48,42,30),(2,62,59,42,23),(2,75,53,48,20),
       (2,66,64,50,18),(2,72,53,37,26),(2,70,66,32,23),(2,75,57,53,16),
       (2,67,60,31,26),(2,66,46,38,31),(2,67,60,38,23),(2,66,58,52,19),
       (2,75,57,29,28),(2,63,50,38,31),(2,71,66,50,15),(2,73,53,41,23),
       (2,61,55,48,23),(2,68,60,49,18),(2,66,59,33,24),(2,67,56,40,23),
       (2,73,49,43,22),(2,71,61,54,15),(2,74,49,37,28),(2,67,45,42,27),
       (2,50,49,44,33),(2,55,43,40,39),(2,62,49,34,33),(2,70,56,31,28),
       (2,59,43,42,32),(2,71,59,31,24),(2,66,43,41,29),(2,67,59,32,26),
       (2,62,48,44,26),(2,66,63,32,24),(2,59,51,44,25),(2,62,47,42,29)])
      (by decide +kernel)
  have b12 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 12510886695228917 ≤ p ∧ p < 12742014931471517 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,72,55,44,21),(2,73,58,48,17),(2,70,65,47,16),(2,53,52,48,30),
       (2,59,49,42,30),(2,63,50,37,32),(2,63,58,35,26),(2,69,58,32,24),
       (2,71,63,49,16),(2,74,73,28,22),(2,60,49,43,27),(2,68,64,54,15),
       (2,70,67,49,15),(2,71,70,39,19),(2,69,68,42,18),(2,74,64,45,16),
       (2,60,57,53,21),(2,54,47,41,36),(2,57,54,44,25),(2,67,64,48,18),
       (2,62,52,41,28),(2,72,52,34,28),(2,61,54,39,29),(2,61,55,42,24),
       (2,70,60,35,23),(2,55,53,50,27),(2,63,42,39,37),(2,75,63,32,23),
       (2,65,59,33,25),(2,75,59,29,25),(2,67,50,49,23),(2,71,62,54,15),
       (2,60,48,39,32),(2,72,70,29,23),(2,71,67,56,13),(2,73,57,30,28),
       (2,65,50,34,32),(2,73,61,49,16),(2,62,49,44,26),(2,74,45,39,28),
       (2,62,60,46,21),(2,75,67,34,20),(2,69,57,43,21),(2,71,50,38,27),
       (2,75,63,28,26),(2,64,59,57,16),(2,74,69,43,15),(2,65,60,45,20),
       (2,68,55,32,29),(2,75,56,41,21),(2,68,62,50,17),(2,58,52,44,25),
       (2,55,49,45,31),(2,70,65,59,14),(2,67,57,55,18),(2,65,56,35,27),
       (2,52,47,43,34),(2,71,64,48,16),(2,75,50,32,30),(2,59,56,46,23),
       (2,73,59,34,23),(2,67,66,62,13),(2,63,59,41,22),(2,67,64,49,18)])
      (by decide +kernel)
  have b13 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 12742014931471517 ≤ p ∧ p < 13022874414076133 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,59,51,47,24),(2,53,48,47,32),(2,61,52,37,32),(2,72,66,44,16),
       (2,61,58,35,27),(2,69,42,41,29),(2,72,56,39,22),(2,61,58,51,20),
       (2,74,54,47,20),(2,72,54,41,22),(2,75,52,48,21),(2,73,72,55,12),
       (2,64,41,39,37),(2,57,43,42,33),(2,68,54,38,26),(2,66,50,37,31),
       (2,59,57,55,20),(2,58,56,47,23),(2,72,49,45,22),(2,58,47,38,35),
       (2,63,44,36,35),(2,56,54,39,32),(2,63,59,31,30),(2,69,64,40,20),
       (2,69,68,49,15),(2,64,54,49,23),(2,71,57,55,16),(2,72,62,60,13),
       (2,75,53,31,30),(2,70,51,39,26),(2,69,63,51,16),(2,50,46,44,36),
       (2,60,43,39,35),(2,72,65,51,15),(2,65,61,33,24),(2,71,54,37,26),
       (2,67,65,52,16),(2,75,61,29,24),(2,75,71,40,16),(2,70,58,47,19),
       (2,62,57,33,29),(2,55,53,42,32),(2,64,43,37,36),(2,61,48,46,25),
       (2,73,60,33,22),(2,74,58,35,23),(2,50,48,44,34),(2,75,45,36,29),
       (2,75,46,45,22),(2,73,39,37,36),(2,65,44,37,33),(2,61,53,37,32),
       (2,69,42,37,33),(2,71,53,37,27),(2,63,59,48,21),(2,74,46,33,30),
       (2,71,49,39,28),(2,57,56,33,32),(2,63,46,35,34),(2,70,63,54,15),
       (2,68,60,50,18),(2,63,61,47,20),(2,70,58,31,26),(2,64,60,34,24)])
      (by decide +kernel)
  have b14 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 13022874414076133 ≤ p ∧ p < 13363209506580797 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,70,60,36,22),(2,64,53,37,31),(2,68,46,40,27),(2,69,64,34,22),
       (2,62,61,34,26),(2,62,47,41,30),(2,69,68,57,14),(2,73,61,46,17),
       (2,62,50,44,25),(2,75,39,38,33),(2,75,68,39,19),(2,73,58,45,19),
       (2,60,52,43,26),(2,70,40,36,34),(2,75,68,40,17),(2,69,65,54,15),
       (2,72,64,48,16),(2,75,41,38,31),(2,62,56,45,22),(2,66,61,43,21),
       (2,59,55,35,32),(2,63,49,35,33),(2,62,46,40,31),(2,67,65,64,14),
       (2,67,61,52,18),(2,63,62,47,20),(2,70,45,40,28),(2,70,66,52,15),
       (2,73,63,53,15),(2,62,45,38,34),(2,66,63,56,15),(2,62,47,42,30),
       (2,71,43,39,30),(2,70,60,49,18),(2,72,70,30,22),(2,75,53,32,29),
       (2,66,59,40,23),(2,62,56,45,23),(2,70,67,28,25),(2,73,56,39,22),
       (2,73,47,39,27),(2,75,67,36,20),(2,56,51,40,32),(2,64,45,37,35),
       (2,61,59,38,25),(2,61,60,37,25),(2,56,52,38,34),(2,56,46,39,38),
       (2,66,55,33,30),(2,75,56,48,19),(2,64,56,52,21),(2,59,48,38,34),
       (2,62,59,32,30),(2,60,48,42,30),(2,71,44,40,27),(2,62,60,48,21),
       (2,75,67,34,21),(2,73,64,52,15),(2,73,59,36,23),(2,74,54,34,25),
       (2,67,57,34,25),(2,69,63,48,18),(2,53,46,43,37),(2,68,59,43,20)])
      (by decide +kernel)
  have b15 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 13363209506580797 ≤ p ∧ p < 13597671650944853 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,71,58,52,17),(2,70,62,45,19),(2,60,56,39,27),(2,68,67,59,13),
       (2,74,68,44,15),(2,61,48,36,34),(2,67,59,33,24),(2,66,45,41,29),
       (2,63,55,42,24),(2,58,50,49,26),(2,69,60,47,19),(2,70,67,28,26),
       (2,60,55,33,32),(2,74,65,41,19),(2,72,53,36,28),(2,73,69,35,20),
       (2,74,58,48,18),(2,62,60,33,28),(2,61,54,53,22),(2,58,57,48,22),
       (2,61,58,51,21),(2,63,57,39,25),(2,62,57,44,22),(2,75,42,37,32),
       (2,72,70,45,15),(2,69,56,35,24),(2,54,47,40,39),(2,75,50,43,22),
       (2,66,50,43,24),(2,60,59,51,21),(2,67,64,42,21),(2,63,56,38,27),
       (2,68,42,36,35),(2,58,49,39,33),(2,69,41,37,34),(2,62,54,52,23),
       (2,62,60,49,21),(2,62,54,39,30),(2,68,67,44,17),(2,63,56,54,20),
       (2,66,64,39,23),(2,69,63,49,18),(2,62,59,39,24),(2,72,59,50,18),
       (2,69,60,54,16),(2,70,51,34,29),(2,61,55,40,28),(2,71,62,52,16),
       (2,74,46,36,29),(2,67,56,42,23),(2,56,48,47,29),(2,52,50,41,38),
       (2,60,41,40,37),(2,50,48,44,36),(2,68,64,37,22),(2,57,52,50,25),
       (2,73,71,55,13),(2,66,57,34,27),(2,64,52,41,28),(2,72,59,30,27),
       (2,62,60,32,29),(2,75,55,46,20),(2,69,50,48,23),(2,71,58,53,17)])
      (by decide +kernel)
  have b16 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 13597671650944853 ≤ p ∧ p < 13815705693945437 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,73,60,46,18),(2,56,47,46,30),(2,72,58,47,19),(2,73,47,34,30),
       (2,69,50,41,24),(2,65,58,48,21),(2,63,46,36,35),(2,63,46,45,28),
       (2,75,62,45,18),(2,57,55,44,26),(2,71,69,42,18),(2,73,66,28,26),
       (2,67,56,50,20),(2,65,51,41,28),(2,70,54,38,26),(2,75,57,53,17),
       (2,55,48,45,32),(2,69,50,49,22),(2,64,60,48,20),(2,65,61,40,22),
       (2,74,60,43,19),(2,69,64,36,22),(2,68,64,37,23),(2,72,43,39,30),
       (2,71,66,53,15),(2,74,50,33,29),(2,75,55,35,24),(2,58,49,40,32),
       (2,68,42,40,31),(2,70,66,49,16),(2,59,57,40,26),(2,74,55,47,20),
       (2,70,42,35,34),(2,55,49,47,31),(2,75,69,44,15),(2,69,67,45,17),
       (2,68,45,37,32),(2,70,54,53,20),(2,62,55,40,28),(2,57,55,47,24),
       (2,75,63,28,27),(2,70,54,36,28),(2,65,60,33,26),(2,71,46,34,31),
       (2,63,59,34,28),(2,58,51,50,24),(2,72,60,48,18),(2,71,67,41,19),
       (2,74,64,59,14),(2,62,61,56,17),(2,69,64,36,23),(2,72,61,55,15),
       (2,68,61,53,17),(2,71,69,27,24),(2,67,56,32,29),(2,54,51,41,34),
       (2,62,61,38,24),(2,75,49,45,22),(2,72,54,34,28),(2,56,55,37,33),
       (2,61,47,46,28),(2,75,55,40,23),(2,73,60,51,16),(2,63,47,45,27)])
      (by decide +kernel)
  have b17 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 13815705693945437 ≤ p ∧ p < 14055532564925597 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,72,67,50,15),(2,70,57,32,27),(2,62,49,36,35),(2,63,62,35,25),
       (2,75,62,30,24),(2,65,62,35,24),(2,60,50,47,25),(2,58,53,46,26),
       (2,53,47,45,34),(2,61,57,40,24),(2,75,60,40,20),(2,66,41,39,37),
       (2,65,51,38,31),(2,69,53,39,27),(2,75,54,31,30),(2,67,44,34,33),
       (2,75,69,35,20),(2,57,55,43,28),(2,72,66,52,15),(2,75,59,31,24),
       (2,62,50,46,25),(2,66,59,49,20),(2,71,46,41,25),(2,52,51,43,33),
       (2,51,49,45,35),(2,55,53,48,29),(2,53,50,42,38),(2,71,49,37,30),
       (2,55,54,42,32),(2,72,69,31,22),(2,75,63,49,16),(2,63,49,46,25),
       (2,67,54,46,22),(2,68,49,42,26),(2,59,48,38,36),(2,59,49,48,28),
       (2,69,42,38,33),(2,68,48,36,31),(2,65,48,40,30),(2,68,49,33,32),
       (2,74,54,36,25),(2,61,54,37,32),(2,71,54,37,27),(2,74,67,56,14),
       (2,63,62,35,26),(2,68,66,48,17),(2,66,43,37,36),(2,75,59,42,20),
       (2,66,63,43,21),(2,71,64,48,17),(2,54,51,42,35),(2,56,46,41,33),
       (2,72,50,39,28),(2,75,56,43,20),(2,49,48,41,40),(2,61,47,38,34),
       (2,75,62,54,15),(2,64,54,37,31),(2,62,50,46,26),(2,67,58,33,25),
       (2,70,55,50,21),(2,64,48,35,34),(2,56,50,45,30),(2,60,52,45,26)])
      (by decide +kernel)
  have b18 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 14055532564925597 ≤ p ∧ p < 14340312594109589 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,65,55,40,26),(2,75,67,56,13),(2,71,65,47,17),(2,62,57,40,24),
       (2,75,60,46,18),(2,68,60,52,18),(2,67,59,34,24),(2,58,48,39,35),
       (2,68,47,39,30),(2,63,49,46,26),(2,56,51,50,27),(2,59,44,40,33),
       (2,61,60,56,18),(2,66,53,37,31),(2,65,43,40,32),(2,64,63,33,25),
       (2,65,64,33,24),(2,70,45,43,24),(2,70,50,40,25),(2,62,46,39,33),
       (2,53,51,43,33),(2,73,58,47,19),(2,63,59,38,25),(2,58,50,41,31),
       (2,62,53,38,32),(2,68,59,30,29),(2,66,60,40,22),(2,56,46,42,33),
       (2,70,63,50,17),(2,75,53,52,20),(2,68,57,46,21),(2,67,47,44,24),
       (2,75,72,29,22),(2,66,57,36,27),(2,68,53,47,22),(2,57,54,49,25),
       (2,62,59,43,23),(2,75,65,61,12),(2,75,71,39,19),(2,64,49,35,34),
       (2,74,61,35,23),(2,72,71,41,17),(2,74,48,46,22),(2,70,67,59,13),
       (2,62,57,46,22),(2,64,47,42,30),(2,73,60,36,22),(2,55,54,46,29),
       (2,58,53,36,35),(2,66,44,36,35),(2,55,49,42,37),(2,74,69,42,17),
       (2,74,55,34,25),(2,65,46,41,30),(2,70,51,34,30),(2,64,56,45,23),
       (2,70,66,50,16),(2,73,51,32,31),(2,60,57,47,23),(2,70,61,38,23),
       (2,69,67,44,18),(2,64,49,46,25),(2,74,61,30,25),(2,48,47,45,39)])
      (by decide +kernel)
  have b19 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 14340312594109589 ≤ p ∧ p < 14583171973366589 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,62,52,44,26),(2,69,62,49,19),(2,68,63,54,16),(2,75,68,37,20),
       (2,75,46,40,25),(2,58,52,49,25),(2,68,57,49,20),(2,71,54,43,22),
       (2,72,49,33,31),(2,62,50,36,34),(2,63,59,53,20),(2,74,46,41,24),
       (2,66,61,55,18),(2,72,68,57,13),(2,63,55,40,28),(2,74,67,58,12),
       (2,74,55,47,21),(2,61,52,43,28),(2,67,53,50,22),(2,62,51,39,32),
       (2,73,60,41,20),(2,67,64,52,18),(2,73,66,39,21),(2,60,48,38,35),
       (2,68,67,30,24),(2,73,61,45,19),(2,71,66,46,17),(2,57,45,42,34),
       (2,73,66,52,15),(2,73,53,43,23),(2,69,54,44,23),(2,61,58,38,28),
       (2,66,56,43,23),(2,65,46,37,34),(2,71,48,34,31),(2,55,50,45,32),
       (2,56,51,42,32),(2,70,66,54,15),(2,68,64,30,28),(2,71,68,27,25),
       (2,54,52,47,31),(2,74,47,40,25),(2,73,69,31,22),(2,71,54,43,23),
       (2,71,56,55,18),(2,71,57,44,21),(2,70,48,42,25),(2,49,47,45,39),
       (2,69,64,50,18),(2,65,60,35,26),(2,70,48,38,30),(2,75,71,30,22),
       (2,75,50,45,23),(2,71,50,40,26),(2,54,50,47,32),(2,51,50,45,35),
       (2,70,67,48,16),(2,64,50,43,28),(2,62,58,32,31),(2,61,59,56,19),
       (2,66,62,33,25),(2,61,55,41,28),(2,58,56,36,31),(2,75,63,50,16)])
      (by decide +kernel)
  have b20 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 14583171973366589 ≤ p ∧ p < 14846759299788173 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,73,44,36,31),(2,62,53,44,26),(2,60,58,45,22),(2,73,50,39,28),
       (2,71,64,52,16),(2,73,61,29,28),(2,75,51,39,26),(2,69,59,33,24),
       (2,60,57,40,25),(2,54,46,44,34),(2,59,49,45,29),(2,54,48,44,33),
       (2,52,51,49,32),(2,67,50,41,28),(2,70,45,37,32),(2,60,56,49,23),
       (2,66,53,39,30),(2,63,54,42,28),(2,70,65,30,26),(2,71,45,42,28),
       (2,65,62,49,20),(2,67,52,39,29),(2,68,57,41,22),(2,65,50,45,25),
       (2,55,52,49,30),(2,74,47,37,30),(2,53,51,48,32),(2,62,58,38,28),
       (2,70,48,42,26),(2,70,53,39,28),(2,67,44,35,34),(2,67,48,45,24),
       (2,56,49,40,35),(2,74,56,51,19),(2,72,51,39,27),(2,71,41,40,31),
       (2,75,72,39,19),(2,72,70,26,25),(2,75,57,54,17),(2,71,61,52,17),
       (2,65,61,41,22),(2,73,68,56,14),(2,61,51,47,25),(2,70,49,38,30),
       (2,64,62,33,27),(2,74,70,26,24),(2,64,57,35,29),(2,68,67,43,19),
       (2,65,56,44,23),(2,57,55,44,27),(2,66,55,41,24),(2,60,57,33,31),
       (2,62,61,57,18),(2,62,50,48,26),(2,69,57,35,26),(2,67,59,46,21),
       (2,73,62,53,16),(2,59,51,50,25),(2,74,71,70,11),(2,65,46,38,33),
       (2,64,55,40,28),(2,73,62,29,28),(2,67,46,35,33),(2,63,46,39,33)])
      (by decide +kernel)
  have b21 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 14846759299788173 ≤ p ∧ p < 15112114593554477 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,64,63,34,25),(2,74,40,37,35),(2,75,54,34,28),(2,57,50,43,31),
       (2,68,65,41,21),(2,50,49,41,40),(2,68,55,38,27),(2,55,51,41,35),
       (2,72,55,35,28),(2,65,60,33,27),(2,64,56,55,20),(2,75,56,30,29),
       (2,63,46,41,31),(2,65,58,39,24),(2,70,66,48,17),(2,69,52,49,23),
       (2,75,44,33,32),(2,56,48,42,33),(2,75,53,52,21),(2,68,48,42,27),
       (2,72,51,36,29),(2,74,73,68,11),(2,59,58,55,21),(2,74,58,48,19),
       (2,72,63,50,17),(2,54,47,45,34),(2,74,68,48,15),(2,71,48,42,26),
       (2,72,61,38,22),(2,74,68,27,24),(2,74,55,36,25),(2,71,49,42,25),
       (2,52,49,45,37),(2,66,60,49,20),(2,75,66,59,13),(2,62,58,44,23),
       (2,65,58,38,26),(2,67,50,37,32),(2,72,66,30,24),(2,54,51,46,32),
       (2,62,42,41,36),(2,55,51,42,35),(2,62,55,38,31),(2,73,50,47,22),
       (2,63,50,44,27),(2,73,48,38,29),(2,62,52,46,25),(2,60,57,38,29),
       (2,70,56,47,21),(2,65,53,43,25),(2,52,49,48,33),(2,72,70,56,14),
       (2,61,49,40,32),(2,64,56,37,29),(2,63,62,34,27),(2,72,64,52,16),
       (2,53,50,44,34),(2,63,50,36,34),(2,65,61,50,20),(2,73,52,45,22),
       (2,67,42,39,37),(2,75,61,50,17),(2,65,54,35,32),(2,52,46,41,40)])
      (by decide +kernel)
  have b22 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 15112114593554477 ≤ p ∧ p < 15349391413124933 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,59,57,36,31),(2,62,59,45,22),(2,72,56,33,26),(2,57,56,40,29),
       (2,73,46,38,30),(2,74,70,46,15),(2,55,53,40,37),(2,70,55,43,22),
       (2,57,45,42,36),(2,70,53,47,22),(2,75,65,63,12),(2,56,46,44,32),
       (2,65,63,36,24),(2,74,51,45,23),(2,57,44,42,37),(2,51,47,42,40),
       (2,69,65,30,28),(2,66,46,45,28),(2,66,51,44,24),(2,65,60,55,19),
       (2,71,69,42,19),(2,52,47,46,37),(2,57,54,41,31),(2,58,51,48,28),
       (2,71,43,34,33),(2,67,61,45,21),(2,59,58,37,30),(2,75,67,28,26),
       (2,65,48,42,30),(3,58,45,42,33),(2,57,55,48,26),(2,72,67,53,15),
       (2,56,52,45,30),(2,53,50,46,33),(2,73,60,51,17),(2,74,42,39,32),
       (2,69,65,31,25),(2,74,57,54,18),(2,59,48,45,30),(2,64,46,39,33),
       (2,66,51,43,26),(2,72,57,35,24),(2,73,46,42,26),(2,72,55,39,24),
       (2,67,47,40,30),(2,65,61,32,29),(2,58,52,39,33),(2,59,46,39,38),
       (2,59,53,46,28),(2,68,57,37,26),(2,67,51,41,27),(2,69,67,35,22),
       (2,72,69,32,23),(2,72,48,38,30),(2,61,56,34,31),(2,57,49,48,30),
       (2,74,65,50,16),(2,64,52,35,33),(2,55,52,50,30),(2,68,54,47,22),
       (2,70,47,41,28),(2,50,49,48,36),(2,58,52,41,31),(2,65,61,37,26)])
      (by decide +kernel)
  have b23 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 15349391413124933 ≤ p ∧ p < 15611518185287093 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,65,50,48,24),(2,65,64,31,29),(2,61,51,38,33),(2,66,53,37,32),
       (2,59,56,39,30),(2,75,71,57,12),(2,65,49,44,28),(2,66,41,40,34),
       (2,58,54,45,28),(2,66,60,31,30),(2,53,49,46,35),(2,75,65,33,23),
       (2,69,65,38,23),(2,70,61,32,25),(2,67,45,37,34),(2,68,60,45,20),
       (2,75,63,47,18),(2,69,45,40,30),(2,66,47,42,30),(2,69,59,35,24),
       (2,71,68,58,13),(2,72,48,42,26),(2,70,60,31,28),(2,65,54,42,27),
       (2,56,54,51,26),(2,62,61,60,16),(2,48,45,44,40),(2,67,49,38,32),
       (2,56,53,45,30),(2,74,71,35,21),(2,69,51,40,27),(2,70,64,31,25),
       (2,75,49,37,30),(2,75,59,49,19),(2,54,48,46,33),(2,63,56,37,30),
       (2,56,50,44,31),(2,67,64,43,21),(2,69,43,41,30),(2,75,65,60,14),
       (2,75,74,55,14),(2,72,67,49,16),(2,59,54,44,28),(2,62,58,39,27),
       (2,75,56,53,19),(2,71,55,43,23),(2,71,67,46,17),(2,67,48,44,25),
       (2,58,54,48,25),(2,66,42,40,34),(2,75,54,53,20),(2,66,60,42,23),
       (2,73,59,43,20),(2,57,54,49,27),(2,69,63,53,18),(2,72,49,40,27),
       (2,67,46,35,34),(2,73,71,26,25),(2,64,52,47,24),(2,62,46,39,36),
       (2,68,65,48,19),(2,51,49,43,39),(2,74,70,31,22),(2,63,53,43,28)])
      (by decide +kernel)
  have b24 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 15611518185287093 ≤ p ∧ p < 15955066000583189 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,73,66,60,13),(2,60,55,40,29),(2,73,48,35,31),(2,51,50,47,34),
       (2,61,54,47,24),(2,61,48,44,29),(2,70,63,53,17),(2,61,59,55,20),
       (2,56,50,41,33),(2,75,46,42,25),(2,60,52,38,33),(2,70,64,31,26),
       (2,73,51,34,30),(2,61,56,41,26),(2,49,45,44,40),(2,52,50,45,37),
       (2,68,61,33,24),(2,68,44,39,32),(2,72,66,48,17),(2,64,53,44,26),
       (2,69,66,50,18),(2,74,58,43,20),(2,68,53,41,25),(2,65,56,35,30),
       (2,61,47,39,37),(2,57,49,40,37),(2,62,55,54,22),(2,71,48,34,32),
       (2,58,49,43,31),(2,52,50,43,38),(2,60,59,34,30),(2,58,53,40,32),
       (2,74,60,38,22),(2,57,45,43,33),(2,69,68,50,16),(2,58,57,53,23),
       (2,57,53,44,30),(2,54,51,48,32),(2,68,67,37,22),(2,67,64,54,18),
       (2,57,56,45,25),(2,72,51,48,23),(2,49,48,46,39),(2,73,65,30,25),
       (2,62,59,55,20),(2,65,60,59,16),(2,66,60,32,29),(2,74,67,61,12),
       (2,55,54,48,30),(2,60,47,44,30),(2,75,58,32,25),(2,61,53,48,25),
       (2,72,59,30,29),(2,60,54,39,32),(2,67,63,53,19),(2,70,57,42,23),
       (2,52,48,41,40),(2,74,62,41,21),(2,68,53,41,26),(2,72,40,39,34),
       (2,74,64,40,21),(2,69,45,39,32),(2,64,60,53,20),(2,68,47,38,32)])
      (by decide +kernel)
  have b25 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 15955066000583189 ≤ p ∧ p < 16244906545099109 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,74,73,25,24),(2,69,68,54,15),(2,69,68,61,14),(2,63,51,42,30),
       (2,75,58,31,27),(2,69,58,37,24),(2,62,47,39,37),(2,68,46,45,25),
       (2,64,50,49,25),(2,73,48,40,27),(2,62,50,42,31),(2,67,52,42,28),
       (2,69,67,48,18),(2,72,40,39,35),(2,54,51,49,32),(2,59,52,49,28),
       (2,55,47,45,34),(2,75,46,36,31),(2,68,57,56,18),(2,71,57,31,30),
       (2,64,43,39,38),(2,70,58,35,24),(2,61,56,36,31),(2,75,61,31,25),
       (2,62,49,44,29),(2,68,66,52,17),(2,70,54,37,29),(2,59,58,35,31),
       (2,71,47,37,32),(2,63,57,49,23),(2,73,53,39,28),(2,52,48,42,40),
       (2,55,54,49,30),(2,61,59,47,22),(2,66,56,39,28),(2,73,65,40,21),
       (2,75,67,39,21),(2,65,61,56,18),(2,68,50,36,32),(2,65,62,50,21),
       (2,65,50,37,34),(2,75,64,63,14),(2,74,70,49,15),(2,73,60,49,19),
       (2,75,57,44,21),(2,59,57,42,27),(2,74,64,48,18),(2,58,53,38,37),
       (2,66,51,45,25),(2,75,48,35,31),(2,69,67,31,24),(2,64,61,51,21),
       (2,60,58,40,25),(2,74,68,28,26),(2,65,64,61,15),(2,70,48,36,32),
       (2,60,52,46,28),(2,71,57,42,23),(2,53,49,48,35),(2,75,51,46,23),
       (2,62,52,49,26),(2,64,51,41,30),(2,72,61,32,25),(2,69,62,52,19)])
      (by decide +kernel)
  have b26 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 16244906545099109 ≤ p ∧ p < 16562774628145973 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,74,64,29,27),(2,62,48,41,32),(2,64,63,34,27),(2,57,43,42,39),
       (2,60,51,41,31),(2,70,57,37,26),(2,75,48,41,25),(2,54,50,44,34),
       (2,68,57,52,20),(2,67,58,51,20),(2,60,53,37,36),(2,75,51,35,30),
       (2,69,67,42,20),(2,61,57,56,20),(2,66,55,37,31),(2,54,49,44,36),
       (2,74,59,54,17),(2,63,60,53,21),(2,73,66,48,17),(2,66,62,56,17),
       (2,64,58,33,30),(2,66,60,57,17),(2,73,65,48,18),(2,69,59,49,20),
       (2,53,51,47,33),(2,71,45,35,33),(2,65,48,38,34),(2,65,55,41,27),
       (2,75,71,37,21),(2,66,49,40,31),(2,75,74,40,18),(2,71,57,37,25),
       (2,73,51,36,30),(2,68,47,44,26),(2,62,60,45,23),(2,73,58,44,20),
       (2,61,50,39,35),(2,62,48,42,32),(2,57,49,47,31),(2,58,53,39,35),
       (2,63,52,45,28),(2,59,48,47,30),(2,57,55,42,31),(2,60,54,47,25),
       (2,68,57,38,26),(2,57,51,40,34),(2,70,56,51,20),(2,59,53,51,26),
       (2,74,57,33,26),(2,74,64,42,20),(2,60,51,48,27),(2,75,48,38,30),
       (2,74,65,63,14),(2,74,52,46,23),(2,59,54,46,28),(2,56,49,41,36),
       (2,75,49,41,25),(2,70,59,33,26),(2,68,60,33,25),(2,65,64,50,20),
       (2,73,46,42,27),(2,65,52,39,32),(2,68,58,48,21),(2,69,60,34,24)])
      (by decide +kernel)
  have b27 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 16562774628145973 ≤ p ∧ p < 16897219536107909 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,74,72,31,23),(2,66,46,41,31),(2,65,60,37,28),(2,65,57,55,21),
       (2,62,61,34,29),(2,60,54,41,30),(2,55,51,40,39),(2,67,63,47,20),
       (2,54,49,46,35),(2,62,49,39,36),(2,66,64,35,25),(2,53,47,46,38),
       (2,49,46,45,40),(2,66,65,31,29),(2,63,54,47,24),(2,66,57,36,29),
       (2,66,57,46,22),(2,67,41,40,35),(2,72,66,64,14),(2,71,56,34,27),
       (2,72,40,39,36),(2,67,56,45,23),(2,69,57,36,27),(2,62,58,36,30),
       (2,68,63,33,24),(2,56,54,45,30),(2,67,59,56,18),(2,57,45,43,35),
       (2,56,53,47,30),(2,59,56,54,22),(2,58,53,52,26),(2,68,61,40,23),
       (2,53,47,45,39),(2,74,66,35,22),(2,55,44,41,40),(2,70,69,60,13),
       (2,72,58,46,20),(2,72,62,57,15),(2,74,53,34,30),(2,68,54,34,31),
       (2,67,45,43,29),(2,73,60,43,20),(2,70,66,31,25),(2,67,62,35,26),
       (2,75,71,38,20),(2,71,52,41,25),(2,64,51,38,33),(2,66,64,60,15),
       (2,59,48,44,31),(2,69,45,37,34),(2,68,62,35,24),(2,60,56,53,23),
       (2,70,67,37,22),(2,66,59,53,21),(2,75,66,65,12),(2,57,55,38,37),
       (2,74,63,42,21),(2,73,58,55,17),(2,69,65,57,15),(2,55,53,52,30),
       (2,61,52,41,31),(2,75,53,37,29),(2,72,53,38,29),(2,58,57,54,22)])
      (by decide +kernel)
  have b28 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 16897219536107909 ≤ p ∧ p < 17272632576413597 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,64,52,36,35),(2,73,48,34,32),(2,75,40,38,37),(2,73,59,52,19),
       (2,64,54,44,26),(2,74,57,54,19),(2,64,63,57,18),(2,51,50,48,37),
       (2,60,48,40,33),(2,59,57,43,25),(2,70,60,53,19),(2,71,50,41,27),
       (2,74,70,32,22),(2,75,65,36,23),(2,66,49,46,27),(2,60,53,52,24),
       (2,70,66,54,16),(2,71,60,52,19),(2,66,60,39,24),(2,74,59,44,20),
       (2,68,49,45,25),(2,74,54,44,23),(2,58,57,54,23),(2,68,67,38,22),
       (2,75,65,64,13),(2,61,59,38,29),(2,72,44,40,30),(2,73,71,38,21),
       (2,50,48,43,40),(2,61,52,40,32),(2,74,56,41,22),(2,75,49,36,31),
       (2,71,69,30,24),(2,69,59,50,20),(2,67,48,36,34),(2,64,49,39,34),
       (2,73,66,45,19),(2,70,65,52,18),(2,63,53,49,25),(2,70,65,39,22),
       (2,68,56,39,26),(2,70,62,32,27),(2,67,58,37,28),(2,53,52,44,36),
       (2,57,49,42,37),(2,67,58,51,21),(2,73,56,36,25),(2,71,60,32,28),
       (2,68,64,33,24),(2,62,54,36,35),(2,74,51,38,29),(2,72,47,45,24),
       (2,62,47,39,38),(2,69,45,38,33),(2,62,56,41,27),(2,58,48,40,37),
       (2,73,53,40,26),(2,75,74,35,21),(2,72,59,55,18),(2,56,53,41,33),
       (2,72,41,39,35),(2,75,55,52,21),(2,73,47,37,32),(2,64,58,35,30)])
      (by decide +kernel)
  have b29 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 17272632576413597 ≤ p ∧ p < 17611767888932069 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,54,50,43,38),(2,74,52,36,30),(2,57,47,40,39),(2,75,68,61,12),
       (2,71,66,31,26),(2,70,47,44,25),(2,75,59,54,18),(2,71,54,33,31),
       (2,67,62,36,25),(2,71,59,54,19),(2,74,63,32,24),(2,63,46,43,31),
       (2,64,49,44,29),(2,71,67,50,17),(2,74,52,48,23),(2,68,66,32,26),
       (2,61,54,49,25),(2,65,50,38,34),(2,51,50,46,38),(2,74,67,61,13),
       (2,63,57,56,20),(2,60,46,41,33),(2,72,59,33,26),(2,73,65,51,17),
       (2,73,48,42,27),(2,60,57,42,27),(2,56,48,40,39),(2,68,53,42,27),
       (2,75,67,30,24),(2,65,58,39,28),(2,58,52,51,28),(2,67,44,38,37),
       (2,53,49,44,39),(2,70,58,31,30),(2,54,48,41,40),(2,67,48,40,31),
       (2,63,49,42,32),(2,70,58,42,22),(2,75,61,32,25),(2,74,43,42,29),
       (2,63,50,39,35),(2,75,70,43,17),(2,57,56,37,35),(2,67,62,55,19),
       (2,70,61,46,20),(2,74,56,50,20),(2,65,50,43,29),(2,62,61,34,30),
       (2,75,68,62,12),(2,56,55,39,37),(2,59,50,40,34),(2,73,45,44,25),
       (2,74,69,62,12),(2,60,59,50,23),(2,69,66,31,28),(2,68,54,36,31),
       (2,58,53,46,29),(2,70,68,30,25),(2,73,54,37,29),(2,74,47,36,32),
       (2,66,57,36,30),(2,63,60,54,21),(2,63,52,50,25),(2,69,67,32,24)])
      (by decide +kernel)
  have b30 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 17611767888932069 ≤ p ∧ p < 18001533156285629 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,61,45,42,34),(2,54,48,42,40),(2,74,54,39,27),(2,72,69,60,13),
       (2,69,46,44,27),(2,68,60,35,26),(2,75,67,61,14),(2,71,57,38,25),
       (2,75,57,41,22),(2,62,55,46,25),(2,66,63,35,27),(2,48,47,46,40),
       (2,75,63,53,17),(2,64,48,42,32),(2,58,53,51,28),(2,65,49,43,30),
       (2,68,50,46,24),(2,70,46,39,32),(2,64,59,47,23),(2,70,69,49,17),
       (2,54,49,47,37),(2,62,51,45,29),(2,69,61,34,25),(2,75,63,51,18),
       (2,53,51,46,37),(2,66,65,42,23),(2,69,58,51,20),(2,74,64,32,24),
       (2,75,41,40,32),(2,68,62,49,20),(2,66,59,45,23),(2,69,64,53,19),
       (2,56,46,41,39),(2,70,52,35,32),(2,65,59,36,29),(2,52,44,43,41),
       (2,57,51,41,35),(2,59,53,51,27),(2,59,48,46,31),(2,74,66,42,20),
       (2,59,52,47,29),(2,70,68,40,21),(2,75,66,37,23),(2,63,54,44,27),
       (2,65,56,39,29),(2,57,49,47,32),(2,53,50,49,36),(2,67,64,35,25),
       (2,72,49,44,24),(2,57,55,42,32),(2,73,56,34,27),(2,65,61,56,19),
       (2,73,41,39,35),(2,64,52,51,24),(2,73,51,40,28),(2,74,41,38,36),
       (2,70,54,35,31),(2,72,41,39,36),(2,59,55,38,34),(2,69,59,34,28),
       (2,68,50,40,30),(2,71,57,36,28),(2,64,58,36,30),(2,75,65,51,17)])
      (by decide +kernel)
  have b31 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 18001533156285629 ≤ p ∧ p < 18360867158788373 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,68,64,46,20),(2,61,56,43,25),(2,57,47,43,35),(2,63,51,38,36),
       (2,71,46,42,29),(2,74,70,60,12),(2,67,58,39,26),(2,69,67,49,19),
       (2,63,55,43,28),(2,54,47,45,39),(2,60,59,40,28),(2,67,46,42,31),
       (2,71,70,60,14),(2,66,61,60,16),(2,75,72,27,25),(2,62,59,41,25),
       (2,70,64,44,20),(2,68,55,35,31),(2,74,54,34,30),(2,68,56,33,30),
       (2,75,73,57,13),(2,58,44,42,38),(2,64,60,54,21),(2,75,46,44,24),
       (2,75,74,27,24),(2,58,57,44,26),(2,71,63,33,24),(2,60,48,44,31),
       (2,72,62,55,17),(2,65,42,41,38),(2,60,54,38,35),(2,59,45,41,38),
       (2,72,52,51,23),(2,68,52,43,26),(2,68,50,43,27),(2,65,50,38,36),
       (2,74,45,40,30),(2,67,65,57,16),(2,66,52,36,34),(2,49,47,44,41),
       (2,68,47,40,31),(2,72,59,47,21),(2,62,57,37,32),(2,75,57,37,25),
       (2,74,55,44,23),(2,72,57,52,20),(2,63,50,42,32),(2,58,52,46,30),
       (2,69,60,48,21),(2,73,66,30,28),(2,63,53,41,31),(2,70,57,43,23),
       (2,69,45,43,29),(2,55,48,46,36),(2,69,66,43,21),(2,73,45,36,33),
       (2,67,60,39,24),(2,71,59,36,25),(2,57,55,46,29),(2,73,58,46,21),
       (2,64,56,35,32),(2,68,58,37,27),(2,69,67,52,18),(2,60,53,50,28)])
      (by decide +kernel)
  have b32 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 18360867158788373 ≤ p ∧ p < 18686461401462797 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,63,57,53,22),(2,67,56,40,25),(2,69,42,40,35),(2,52,51,48,37),
       (2,68,66,44,20),(2,53,52,50,33),(2,66,55,54,22),(2,63,61,34,30),
       (2,62,54,50,25),(2,71,64,44,20),(2,74,69,44,18),(2,55,50,45,37),
       (2,65,60,35,29),(2,71,48,45,26),(2,68,67,55,16),(2,73,57,34,28),
       (2,63,55,35,34),(2,69,64,33,25),(2,69,61,33,27),(2,70,44,37,36),
       (2,68,67,32,25),(2,61,44,42,37),(2,59,56,36,33),(2,66,52,48,25),
       (2,63,53,48,27),(2,66,48,44,29),(2,70,56,32,31),(2,68,65,45,21),
       (2,55,50,46,34),(2,55,54,53,30),(2,65,63,61,16),(2,74,71,58,14),
       (2,62,58,37,31),(2,61,55,48,26),(2,68,50,39,32),(2,71,69,52,16),
       (2,63,55,46,25),(2,69,57,44,23),(2,73,58,49,20),(2,71,66,55,16),
       (2,57,51,41,36),(2,70,69,64,14),(2,74,43,37,35),(2,69,64,47,20),
       (2,56,53,44,32),(2,68,55,33,32),(2,75,60,45,20),(2,66,53,36,35),
       (2,54,52,45,37),(2,66,60,54,20),(2,73,59,37,24),(2,73,46,45,25),
       (2,75,43,36,34),(2,62,60,38,29),(2,68,49,45,27),(2,74,65,51,18),
       (2,66,47,39,37),(2,71,49,40,30),(2,65,57,51,22),(2,59,56,35,34),
       (2,69,66,45,20),(2,66,50,40,32),(2,66,50,42,31),(2,72,58,50,20)])
      (by decide +kernel)
  have b33 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 18686461401462797 ≤ p ∧ p < 19099260022773149 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,71,70,46,18),(2,65,58,37,30),(2,75,71,47,16),(2,71,68,49,18),
       (2,54,52,43,38),(2,71,54,40,27),(2,68,51,35,33),(2,61,59,57,20),
       (2,59,46,43,33),(2,50,47,46,40),(2,65,51,40,32),(2,64,55,36,33),
       (2,59,56,46,25),(2,73,64,57,15),(2,61,55,49,26),(2,56,47,44,35),
       (2,69,54,43,24),(2,53,48,43,40),(2,65,51,48,27),(2,73,46,45,26),
       (2,59,55,51,25),(2,49,48,45,41),(2,64,43,42,36),(2,71,63,44,21),
       (2,73,62,55,17),(2,70,49,42,29),(2,67,64,36,26),(2,66,61,38,28),
       (2,64,51,43,30),(2,75,50,41,27),(2,65,44,42,33),(2,70,53,36,32),
       (2,75,55,54,21),(2,50,46,45,42),(2,74,71,53,15),(2,52,51,45,39),
       (2,69,61,38,24),(2,73,47,44,25),(2,54,53,45,37),(2,57,56,43,29),
       (2,74,67,36,23),(2,71,69,64,14),(2,63,59,41,25),(2,58,54,46,29),
       (2,73,72,59,14),(2,71,70,35,23),(2,67,63,34,27),(2,74,55,40,24),
       (2,72,53,34,32),(2,67,48,40,32),(2,65,49,45,30),(2,64,53,40,32),
       (2,74,46,44,25),(2,72,71,60,14),(2,59,57,37,33),(2,61,58,56,21),
       (2,59,49,48,31),(2,69,48,40,31),(2,73,68,34,23),(2,70,61,41,22),
       (2,70,43,39,35),(2,64,63,34,29),(2,65,53,47,27),(2,72,49,45,25)])
      (by decide +kernel)
  have b34 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 19099260022773149 ≤ p ∧ p < 19527357935737469 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,54,49,47,38),(2,64,60,47,23),(2,72,50,39,31),(2,66,61,58,18),
       (2,63,61,58,19),(2,67,60,43,22),(2,64,51,45,29),(2,54,53,46,35),
       (2,52,49,48,39),(2,63,58,40,28),(2,60,46,41,36),(2,70,50,45,26),
       (2,63,53,39,34),(2,72,55,33,31),(2,69,60,57,17),(2,70,44,43,29),
       (2,62,53,42,32),(2,72,69,52,16),(2,69,68,53,17),(2,73,61,46,20),
       (2,66,48,42,32),(2,56,49,42,39),(2,72,66,55,16),(2,74,73,42,19),
       (2,65,60,36,29),(2,74,55,46,22),(2,61,56,46,24),(2,72,43,42,31),
       (2,75,64,31,27),(2,71,50,46,24),(2,66,56,51,23),(2,75,47,38,32),
       (2,70,56,33,30),(2,73,60,33,25),(2,66,52,46,27),(2,75,74,32,22),
       (2,71,49,39,32),(2,67,57,49,23),(2,66,53,49,26),(2,75,72,58,13),
       (2,67,43,40,34),(2,72,49,40,30),(2,63,50,43,31),(2,74,62,32,28),
       (2,53,50,46,39),(2,72,71,62,13),(2,66,61,34,29),(2,75,42,41,32),
       (2,67,66,35,25),(2,68,63,48,21),(2,61,60,41,26),(2,73,70,29,25),
       (2,72,67,52,17),(2,75,65,39,22),(2,75,52,51,22),(2,73,69,49,17),
       (2,58,52,43,32),(2,70,68,42,21),(2,72,64,32,27),(2,72,63,44,21),
       (2,69,56,47,22),(2,61,51,39,38),(2,73,62,34,24),(2,75,55,37,29)])
      (by decide +kernel)
  have b35 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 19527357935737469 ≤ p ∧ p < 19816186214302013 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,49,47,46,42),(2,74,53,37,31),(2,61,45,40,39),(2,69,61,35,27),
       (2,70,51,38,32),(2,71,64,46,20),(2,74,69,46,18),(2,68,47,39,33),
       (2,69,47,38,34),(2,75,69,62,14),(2,57,54,40,37),(2,73,60,56,16),
       (2,59,56,36,35),(2,58,54,43,31),(2,64,63,60,17),(2,75,60,45,21),
       (2,71,64,34,24),(2,75,70,63,12),(2,64,58,39,29),(2,74,59,41,22),
       (2,70,52,40,29),(2,60,47,41,37),(2,68,65,54,19),(2,59,57,47,25),
       (2,68,67,51,19),(2,71,52,44,24),(2,63,54,39,33),(2,62,58,41,28),
       (2,75,74,39,20),(2,75,65,56,15),(2,66,47,40,33),(2,58,57,36,34),
       (2,69,52,44,26),(2,75,74,41,19),(2,70,62,48,21),(2,63,56,39,31),
       (2,60,49,42,34),(2,62,54,39,34),(2,70,59,36,27),(2,63,59,51,22),
       (2,64,60,40,26),(2,68,52,43,27),(2,55,54,44,33),(2,65,52,49,28),
       (2,67,49,38,37),(2,64,59,38,30),(2,75,61,58,15),(2,64,56,43,25),
       (2,57,53,42,37),(2,69,51,42,29),(2,75,53,51,22),(2,57,48,44,34),
       (2,71,70,36,23),(2,73,44,38,33),(2,68,63,32,29),(2,75,70,33,22),
       (2,71,66,51,19),(2,73,54,41,25),(2,67,63,57,18),(2,68,67,44,20),
       (2,72,63,35,24),(2,73,48,45,26),(2,59,54,40,33),(2,60,50,40,36)])
      (by decide +kernel)
  have b36 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 19816186214302013 ≤ p ∧ p < 20158370977325909 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,70,50,37,33),(2,59,46,43,35),(2,68,47,42,31),(2,71,70,41,20),
       (2,61,43,42,39),(2,65,50,45,30),(2,64,55,45,28),(2,58,51,42,34),
       (2,67,58,46,22),(2,59,50,48,31),(2,68,62,32,30),(2,71,61,33,28),
       (2,66,61,60,17),(2,74,43,38,34),(2,57,46,43,38),(2,57,48,46,33),
       (2,74,61,55,18),(2,70,62,49,21),(2,67,49,39,34),(2,54,52,49,34),
       (2,62,54,44,29),(2,66,64,39,25),(2,63,54,48,27),(2,73,56,39,26),
       (2,75,58,48,21),(2,75,60,55,18),(2,62,58,38,31),(2,75,57,37,27),
       (2,75,51,41,28),(2,64,44,41,37),(2,64,58,37,31),(2,68,67,33,24),
       (2,63,47,41,34),(2,73,67,38,23),(2,60,44,43,34),(2,74,70,61,14),
       (2,75,73,58,13),(2,74,67,30,27),(2,68,51,46,26),(2,61,49,47,31),
       (2,71,48,37,34),(2,70,55,36,31),(2,67,66,33,27),(2,59,46,45,33),
       (2,61,57,47,24),(2,74,66,52,18),(2,71,69,31,25),(2,66,47,39,38),
       (2,67,47,39,37),(2,74,61,33,26),(2,71,49,41,30),(2,73,68,49,18),
       (2,72,71,30,25),(2,65,58,41,26),(2,60,56,35,34),(2,66,50,41,32),
       (2,73,54,40,27),(2,56,55,42,33),(2,57,47,45,36),(2,70,69,66,14),
       (2,70,46,38,34),(2,75,62,46,20),(2,71,69,38,22),(2,54,53,50,33)])
      (by decide +kernel)
  have b37 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 20158370977325909 ≤ p ∧ p < 20529186710991437 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,68,65,60,15),(2,74,68,52,16),(2,67,54,43,28),(2,74,49,34,33),
       (2,64,56,40,29),(2,62,44,42,38),(2,75,48,46,24),(2,72,61,41,23),
       (2,66,62,60,17),(2,65,61,55,21),(2,68,58,45,22),(2,73,54,33,32),
       (2,58,55,44,30),(2,62,48,45,32),(2,69,59,38,27),(2,70,63,41,22),
       (2,74,58,38,24),(2,69,50,48,26),(2,66,48,43,31),(2,52,46,45,41),
       (2,57,55,45,31),(2,75,48,45,25),(2,57,44,42,40),(2,75,70,29,26),
       (2,55,53,45,37),(2,71,62,37,25),(2,56,53,40,39),(2,69,50,49,25),
       (2,69,52,36,33),(2,74,62,47,20),(2,49,48,47,41),(2,74,52,41,28),
       (2,70,57,39,28),(2,75,51,38,31),(2,72,63,31,29),(2,60,48,42,36),
       (2,74,48,47,24),(2,62,57,47,24),(2,61,45,43,35),(2,60,58,44,24),
       (2,65,60,48,23),(2,65,51,39,36),(2,66,43,42,36),(2,73,49,41,29),
       (2,73,72,29,25),(2,55,54,43,37),(2,72,70,29,27),(2,66,65,43,23),
       (2,66,51,43,30),(2,75,43,41,31),(2,66,61,34,30),(2,75,68,66,12),
       (2,64,54,40,32),(2,69,47,38,36),(2,75,54,41,25),(2,69,51,47,25),
       (2,60,58,43,26),(2,62,60,57,20),(2,65,48,40,35),(2,73,72,61,13),
       (2,52,46,45,42),(2,75,48,45,26),(2,66,54,48,26),(2,69,46,39,35)])
      (by decide +kernel)
  have b38 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 20529186710991437 ≤ p ∧ p < 20957704749916829 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,66,55,35,34),(2,75,74,43,18),(2,73,67,51,18),(2,64,58,52,22),
       (2,73,54,51,22),(2,71,64,57,16),(2,73,51,45,24),(2,59,50,46,32),
       (2,58,51,41,36),(2,75,59,36,26),(2,55,49,42,41),(2,75,68,36,23),
       (2,75,59,55,19),(2,65,64,54,21),(2,64,49,43,32),(2,74,54,39,29),
       (2,67,57,39,29),(2,75,69,55,15),(2,63,46,40,38),(2,62,53,48,29),
       (2,74,41,39,38),(2,55,50,49,36),(2,63,55,50,25),(2,58,53,50,30),
       (2,75,59,56,17),(2,72,48,37,34),(2,63,59,41,27),(2,72,69,31,25),
       (2,67,46,43,31),(2,54,51,45,39),(2,72,65,45,21),(2,69,58,33,30),
       (2,63,53,51,28),(2,66,48,46,30),(2,55,51,43,39),(2,71,60,51,20),
       (2,68,66,49,20),(2,73,71,51,16),(2,63,50,48,30),(2,63,62,50,23),
       (2,74,58,34,27),(2,72,56,39,27),(2,75,47,46,25),(2,71,63,31,30),
       (2,70,48,46,28),(2,62,55,38,37),(2,72,50,37,33),(2,74,43,38,36),
       (2,69,51,37,34),(2,65,62,59,19),(2,59,53,51,29),(2,73,71,30,25),
       (2,67,62,58,18),(2,71,60,59,16),(2,65,54,52,24),(2,65,51,46,29),
       (2,72,43,42,32),(2,75,66,32,26),(2,62,60,34,32),(2,74,58,51,20),
       (2,70,64,61,15),(2,72,67,32,26),(2,57,48,46,34),(2,58,51,49,31)])
      (by decide +kernel)
  have b39 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 20957704749916829 ≤ p ∧ p < 21329137914106349 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,60,51,40,37),(2,61,50,47,31),(3,57,49,44,36),(2,69,60,52,21),
       (2,70,57,47,22),(2,54,46,43,42),(2,71,66,44,21),(2,75,63,58,15),
       (2,52,50,45,40),(2,74,51,44,24),(2,75,72,33,23),(2,64,63,62,18),
       (2,73,44,43,29),(2,59,58,39,32),(2,59,52,44,32),(2,66,64,57,19),
       (2,68,56,50,22),(2,61,45,41,39),(2,62,60,35,32),(2,65,43,42,38),
       (2,64,63,36,30),(2,67,43,42,35),(2,66,59,41,25),(2,70,66,40,23),
       (2,75,46,45,27),(2,59,58,48,24),(2,68,64,50,21),(2,67,58,41,24),
       (2,60,47,41,38),(2,67,63,39,26),(2,60,53,44,31),(2,75,74,28,27),
       (2,62,61,39,30),(2,68,60,33,29),(2,72,66,55,17),(2,67,47,40,33),
       (2,72,51,44,26),(2,66,45,44,32),(2,66,64,34,29),(2,75,62,46,21),
       (2,75,46,37,34),(2,71,50,44,28),(2,54,53,50,34),(2,68,46,39,37),
       (2,62,57,46,25),(2,55,52,48,35),(2,57,49,43,38),(2,61,60,42,27),
       (2,61,59,39,31),(2,61,56,37,34),(2,66,58,39,29),(2,66,52,44,29),
       (2,70,68,43,20),(2,64,50,45,31),(2,69,66,34,26),(2,69,65,32,29),
       (2,70,59,32,31),(2,75,54,51,22),(2,61,55,50,27),(2,72,70,65,14),
       (2,67,44,43,32),(2,75,51,45,24),(2,75,63,35,24),(2,53,51,50,38)])
      (by decide +kernel)
  have b40 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 21329137914106349 ≤ p ∧ p < 21744527206520453 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,72,63,41,22),(2,68,54,40,30),(2,74,60,42,22),(2,70,64,33,28),
       (2,62,56,47,26),(2,63,57,47,24),(2,75,72,29,26),(2,65,56,38,32),
       (2,59,58,49,24),(2,73,58,53,20),(2,68,66,42,22),(2,64,58,42,28),
       (2,55,50,47,38),(2,72,57,39,28),(2,57,52,51,31),(2,73,55,41,26),
       (2,73,55,42,25),(2,58,56,53,24),(2,75,73,44,18),(2,75,56,44,22),
       (2,64,46,42,37),(2,75,43,39,34),(2,74,45,38,35),(2,72,63,61,15),
       (2,66,51,39,37),(2,55,53,48,34),(2,73,71,44,19),(2,73,55,38,30),
       (2,67,53,50,25),(2,58,55,46,30),(2,69,52,36,35),(2,73,67,55,16),
       (2,73,61,37,25),(2,60,49,43,33),(2,65,63,55,21),(2,72,50,47,25),
       (2,62,45,43,36),(2,62,60,57,21),(2,56,54,43,33),(2,66,63,36,29),
       (2,67,63,38,28),(2,69,61,33,29),(2,73,56,39,27),(2,71,64,48,21),
       (2,74,67,52,18),(2,75,73,33,22),(2,59,57,56,23),(2,64,61,40,28),
       (2,61,57,36,34),(2,66,58,37,31),(2,69,53,44,27),(2,74,72,65,12),
       (2,66,62,48,22),(2,68,53,37,35),(2,73,62,33,28),(2,68,55,39,31),
       (2,62,53,45,31),(2,70,58,45,23),(2,75,52,43,25),(2,63,48,41,37),
       (2,62,56,50,24),(2,55,53,49,34),(2,69,43,42,33),(2,61,56,38,33)])
      (by decide +kernel)
  have b41 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 21744527206520453 ≤ p ∧ p < 22268054081099213 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,67,43,41,36),(2,61,58,34,33),(2,67,64,59,17),(2,72,63,62,15),
       (2,71,48,43,29),(2,73,62,37,25),(2,68,49,45,29),(2,66,62,48,23),
       (2,64,54,53,25),(2,69,60,54,20),(2,65,61,41,25),(2,64,62,39,29),
       (2,72,47,39,33),(2,72,61,56,18),(2,73,71,42,20),(2,71,41,40,38),
       (2,66,55,48,26),(2,54,49,45,40),(2,63,49,40,38),(2,75,62,61,15),
       (2,67,51,43,30),(2,59,49,43,36),(2,73,50,49,24),(2,67,66,57,18),
       (2,67,63,57,19),(2,65,58,57,21),(2,58,51,40,39),(2,56,55,48,31),
       (2,61,54,46,30),(2,59,58,45,27),(2,75,62,41,23),(2,71,63,57,17),
       (2,74,48,36,35),(2,74,62,33,27),(2,72,52,43,27),(2,69,53,48,25),
       (2,68,54,37,33),(2,67,63,44,23),(2,68,63,43,22),(2,75,62,42,22),
       (2,72,54,43,25),(2,67,54,49,25),(2,65,61,42,25),(2,59,46,45,36),
       (2,50,47,44,43),(2,54,53,42,41),(2,60,59,44,26),(2,60,55,45,30),
       (2,67,53,40,32),(2,59,58,37,34),(2,57,56,40,33),(2,58,49,44,34),
       (2,73,72,66,12),(2,60,52,41,35),(2,73,72,44,19),(2,75,66,44,20),
       (2,73,58,43,23),(2,75,53,44,24),(2,75,60,55,19),(2,72,62,56,18),
       (2,69,50,49,27),(2,75,67,55,16),(2,75,48,44,28),(2,66,55,49,26)])
      (by decide +kernel)
  have b42 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 22268054081099213 ≤ p ∧ p < 22818005191260053 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,73,61,57,17),(2,66,47,41,34),(2,69,66,55,19),(2,65,48,42,35),
       (2,74,41,40,36),(2,73,60,51,20),(2,69,53,48,26),(2,59,48,45,35),
       (2,73,72,36,23),(2,66,64,46,23),(2,66,64,34,30),(2,72,44,39,37),
       (2,75,73,40,20),(2,69,67,37,24),(2,70,50,38,34),(2,60,54,40,34),
       (2,68,61,59,18),(2,75,50,37,33),(2,70,64,50,21),(2,73,70,51,17),
       (2,64,55,38,37),(2,65,64,37,30),(2,64,57,36,33),(2,70,53,47,25),
       (2,70,67,35,24),(2,61,55,51,28),(2,56,51,44,36),(2,75,59,37,28),
       (2,75,49,44,28),(2,64,58,45,24),(2,75,51,44,25),(2,72,59,38,28),
       (2,68,55,46,24),(2,70,60,39,26),(2,56,47,44,39),(2,70,50,38,35),
       (2,59,57,51,25),(2,75,71,49,18),(2,69,56,51,23),(2,75,51,35,33),
       (2,62,55,44,30),(2,63,62,56,21),(2,66,55,46,27),(2,60,49,43,34),
       (2,69,54,46,25),(2,59,53,46,32),(2,68,57,51,22),(2,60,53,42,34),
       (2,59,56,52,25),(2,59,47,45,37),(2,49,47,45,44),(2,75,45,38,37),
       (2,64,57,35,34),(2,72,56,42,24),(2,66,52,51,28),(2,75,62,32,29),
       (2,69,65,38,25),(2,69,65,52,20),(2,70,63,38,26),(2,68,56,52,22),
       (2,73,66,34,24),(2,69,62,44,22),(2,64,61,52,23),(2,74,60,50,21)])
      (by decide +kernel)
  have b43 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 22818005191260053 ≤ p ∧ p < 23201172438734309 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,59,57,51,26),(2,70,62,61,16),(2,69,49,42,32),(2,75,62,37,26),
       (2,72,49,43,29),(2,58,51,43,34),(2,51,46,44,43),(2,70,64,32,30),
       (2,69,45,44,31),(2,64,46,41,38),(2,68,66,50,21),(2,67,65,56,19),
       (2,65,55,48,28),(2,73,71,30,27),(2,60,55,40,33),(2,69,67,34,26),
       (2,58,55,49,30),(2,73,65,37,24),(2,61,52,45,32),(2,73,71,51,17),
       (2,63,48,47,32),(2,74,52,44,25),(2,67,64,35,29),(2,59,43,42,41),
       (2,68,52,38,35),(2,71,67,35,24),(2,67,53,39,34),(2,75,44,43,30),
       (2,66,63,41,24),(2,70,69,44,20),(2,70,47,42,32),(2,71,68,30,29),
       (2,75,51,47,24),(2,69,62,44,23),(2,59,53,43,33),(2,75,55,51,23),
       (2,67,60,37,30),(2,51,50,49,40),(2,66,50,45,31),(2,72,71,48,19),
       (2,67,55,36,34),(2,65,46,43,33),(2,70,57,35,31),(2,69,62,34,29),
       (2,69,68,35,24),(2,70,60,38,28),(2,69,47,40,33),(2,65,56,46,25),
       (2,71,70,67,13),(2,67,61,36,30),(2,66,56,45,26),(2,73,52,41,29),
       (2,62,53,50,30),(2,64,50,45,32),(2,68,58,38,29),(2,71,52,37,35),
       (2,70,66,33,28),(2,67,54,50,25),(2,68,64,58,17),(2,68,56,53,22),
       (2,75,68,49,19),(2,69,66,51,20),(2,70,64,39,24),(2,70,61,54,20)])
      (by decide +kernel)
  have b44 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 23201172438734309 ≤ p ∧ p < 23675477157223469 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,62,61,54,23),(2,62,60,39,31),(2,59,58,37,36),(2,64,45,43,36),
       (2,73,64,48,21),(2,53,52,43,41),(2,70,49,45,29),(2,66,46,42,37),
       (2,62,52,45,32),(2,67,62,58,19),(2,66,57,34,33),(2,75,52,45,25),
       (2,63,47,43,34),(2,68,67,62,15),(2,68,59,49,23),(2,70,66,49,21),
       (2,63,54,53,27),(2,61,50,41,38),(2,64,55,50,27),(2,69,56,35,32),
       (2,58,54,41,37),(2,74,65,36,24),(2,72,58,54,21),(2,56,48,45,39),
       (2,73,53,43,27),(2,60,52,42,36),(2,65,46,40,39),(2,70,59,35,30),
       (2,74,50,45,28),(2,66,57,35,33),(2,71,62,53,21),(2,55,54,49,34),
       (2,69,54,36,34),(2,66,48,47,31),(2,74,56,55,21),(2,73,57,55,21),
       (2,75,59,39,25),(2,51,50,46,42),(2,64,62,43,24),(2,70,50,38,36),
       (2,58,57,41,32),(2,64,53,48,30),(2,62,54,48,30),(2,73,52,48,24),
       (2,71,65,34,27),(2,75,53,46,24),(2,73,58,45,22),(2,70,54,48,24),
       (2,70,56,37,31),(2,66,57,44,26),(2,73,57,40,25),(2,70,57,40,27),
       (2,71,61,56,19),(2,73,69,31,27),(2,68,55,39,32),(2,67,54,41,31),
       (2,66,51,47,30),(2,66,53,52,27),(3,71,64,39,24),(2,64,55,41,32),
       (2,56,53,45,36),(2,61,56,48,28),(2,65,64,34,31),(2,67,55,48,26)])
      (by decide +kernel)
  have b45 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 23675477157223469 ≤ p ∧ p < 24339899914694237 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,75,65,54,19),(2,75,67,51,19),(2,73,72,51,17),(2,64,55,53,26),
       (2,71,58,47,22),(2,61,57,39,33),(2,58,51,41,39),(2,65,57,49,24),
       (2,74,50,40,31),(2,70,57,33,32),(2,59,52,49,32),(2,66,55,42,31),
       (2,74,69,39,23),(2,72,64,35,28),(2,60,50,43,35),(2,63,60,58,20),
       (2,70,60,35,29),(2,63,59,40,30),(2,66,64,42,24),(2,62,55,48,29),
       (2,73,66,36,24),(2,75,68,56,15),(2,55,47,46,40),(2,67,66,32,31),
       (2,64,55,42,32),(2,67,64,46,22),(2,59,52,43,35),(2,65,52,41,33),
       (2,74,73,29,28),(2,75,54,44,24),(2,60,48,45,34),(2,75,56,48,22),
       (2,71,57,38,30),(2,56,47,46,39),(2,72,70,50,19),(2,75,63,37,26),
       (2,54,49,45,42),(2,63,58,43,28),(2,72,68,54,18),(2,71,44,40,34),
       (2,71,57,40,27),(2,69,67,56,17),(2,59,48,47,35),(2,70,65,57,18),
       (2,66,53,48,29),(2,69,49,43,31),(2,62,60,46,24),(2,63,61,54,22),
       (2,74,46,39,35),(2,57,52,46,35),(2,65,49,46,32),(2,72,54,43,27),
       (2,73,61,43,22),(2,73,70,52,18),(2,70,52,47,27),(2,70,62,59,18),
       (2,60,54,51,29),(2,73,72,66,13),(2,63,59,41,29),(2,70,52,38,34),
       (2,62,56,49,28),(2,65,62,41,27),(2,75,62,52,20),(2,70,64,52,21)])
      (by decide +kernel)
  have b46 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 24339899914694237 ≤ p ∧ p < 24918918597431693 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,56,54,45,34),(2,69,50,44,30),(2,68,53,51,25),(2,63,56,38,34),
       (2,75,53,41,29),(2,71,61,59,18),(2,66,65,37,30),(2,61,59,42,30),
       (2,75,61,53,20),(2,71,51,39,33),(2,74,51,47,26),(2,67,63,58,19),
       (2,74,64,38,24),(2,69,68,49,20),(2,72,71,50,19),(2,60,56,44,29),
       (2,70,67,41,23),(2,61,44,41,40),(2,63,56,38,35),(2,65,45,44,34),
       (2,63,58,35,34),(2,70,67,42,22),(2,70,52,43,29),(2,65,60,37,32),
       (2,63,53,47,31),(2,73,50,38,34),(2,69,64,44,22),(2,67,53,44,30),
       (2,71,55,45,25),(2,58,54,47,32),(2,65,50,42,36),(2,55,53,52,34),
       (2,68,67,50,21),(2,74,59,45,23),(2,70,56,53,22),(2,64,60,43,26),
       (2,73,53,47,25),(2,73,52,44,28),(2,73,61,58,17),(2,63,59,37,33),
       (2,75,51,44,27),(2,75,72,42,21),(2,69,49,46,30),(2,75,46,45,29),
       (2,59,51,44,34),(2,74,60,52,21),(2,73,70,69,12),(2,70,53,38,34),
       (2,67,60,41,26),(2,71,67,41,22),(2,69,53,38,37),(2,74,57,49,23),
       (2,65,50,49,31),(2,63,57,50,25),(2,68,60,41,24),(2,66,50,47,31),
       (2,71,55,40,30),(2,72,57,40,27),(2,71,64,43,23),(2,67,59,41,27),
       (2,71,44,42,33),(2,65,56,49,26),(2,71,69,34,24),(2,73,71,39,23)])
      (by decide +kernel)
  have b47 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 24918918597431693 ≤ p ∧ p < 25476972408884957 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,66,54,51,28),(2,73,55,43,26),(2,58,48,47,37),(2,62,54,50,30),
       (2,62,60,41,29),(2,66,55,52,25),(2,62,59,50,24),(2,74,46,41,32),
       (2,70,56,41,28),(2,68,61,59,19),(2,68,59,40,28),(2,63,54,49,30),
       (2,69,59,42,25),(2,66,57,46,26),(2,63,55,48,29),(2,62,58,49,25),
       (2,68,64,54,21),(2,70,67,49,21),(2,72,46,40,33),(2,61,57,39,35),
       (2,63,51,46,32),(2,58,56,39,38),(2,68,60,42,24),(2,61,51,49,32),
       (2,75,63,56,18),(2,58,54,41,38),(2,67,58,38,31),(2,67,57,44,25),
       (2,74,59,54,21),(2,75,67,58,15),(2,74,65,37,26),(2,56,51,48,36),
       (2,74,58,40,24),(2,72,51,39,33),(2,70,67,32,29),(2,66,55,52,26),
       (2,71,66,32,30),(2,69,54,50,25),(2,71,69,40,23),(2,64,55,54,25),
       (2,62,60,39,32),(2,72,70,30,29),(2,70,55,48,24),(2,75,60,39,25),
       (2,71,70,32,28),(2,54,52,43,42),(2,63,57,41,31),(2,70,67,37,26),
       (2,69,68,42,23),(2,68,62,33,31),(2,55,48,45,42),(2,68,57,43,25),
       (2,74,69,43,21),(2,75,73,50,18),(2,69,53,44,29),(2,63,54,40,37),
       (2,66,63,37,31),(2,58,57,54,26),(2,58,49,42,40),(2,61,48,45,37),
       (2,73,49,45,29),(2,56,51,50,34),(2,71,64,62,16),(2,60,49,44,37)])
      (by decide +kernel)
  have b48 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 25476972408884957 ≤ p ∧ p < 26133527148065237 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,72,69,58,15),(2,66,54,52,27),(2,62,53,47,32),(2,69,65,45,22),
       (2,71,43,41,37),(2,68,65,33,30),(2,75,58,39,28),(2,72,62,59,18),
       (2,61,55,40,37),(2,74,61,59,17),(2,56,51,50,35),(2,62,52,41,38),
       (2,71,57,35,32),(2,74,48,44,29),(2,74,49,39,34),(2,73,54,42,29),
       (2,61,56,39,37),(2,69,59,36,31),(2,63,58,36,35),(2,71,60,35,30),
       (2,65,53,51,29),(2,60,53,48,32),(2,75,70,67,13),(2,75,73,67,12),
       (2,69,65,45,23),(2,74,52,40,31),(2,71,62,55,20),(2,72,67,61,15),
       (2,70,65,33,29),(2,71,56,42,28),(2,54,53,43,42),(2,57,56,44,32),
       (2,73,63,43,22),(2,69,62,49,22),(2,74,50,40,32),(2,64,55,46,30),
       (2,66,58,44,25),(2,57,51,48,37),(2,69,57,45,24),(2,60,45,44,39),
       (2,75,64,32,30),(2,73,52,37,36),(2,66,51,42,34),(2,68,54,48,28),
       (2,66,58,35,33),(2,71,63,45,23),(2,75,63,37,27),(2,61,57,53,26),
       (2,63,59,42,30),(2,68,57,40,29),(2,63,62,44,25),(2,73,57,42,26),
       (2,69,49,48,30),(2,55,47,46,42),(2,61,58,47,28),(2,61,49,46,35),
       (2,63,45,43,39),(2,59,54,49,32),(2,69,50,49,29),(2,72,68,56,16),
       (2,55,45,44,43),(2,65,61,39,31),(2,60,59,47,28),(2,68,52,45,30)])
      (by decide +kernel)
  have b49 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 26133527148065237 ≤ p ∧ p < 26716051781810933 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,75,55,40,29),(2,71,68,34,25),(2,73,72,67,13),(2,70,62,60,18),
       (2,69,55,49,26),(2,73,52,46,28),(2,57,53,45,38),(2,59,50,46,37),
       (2,50,49,46,44),(2,68,60,50,23),(2,57,54,45,37),(2,59,54,43,35),
       (2,73,50,43,30),(2,71,52,51,26),(2,61,59,38,34),(2,66,65,60,19),
       (2,68,63,40,25),(2,69,64,46,23),(2,69,63,61,18),(2,62,54,42,37),
       (2,64,57,48,27),(2,59,51,46,35),(2,69,52,44,30),(2,67,49,41,37),
       (2,74,73,51,18),(2,73,55,45,25),(2,70,51,42,32),(2,69,47,42,34),
       (2,63,62,47,24),(2,71,67,57,17),(2,73,58,37,30),(2,72,52,48,28),
       (2,57,54,46,35),(2,66,65,42,26),(2,62,57,39,36),(2,72,60,35,30),
       (2,67,55,39,34),(2,67,59,44,24),(2,73,52,47,27),(2,74,48,42,32),
       (2,70,59,39,29),(2,70,67,56,18),(2,60,50,45,36),(2,69,47,42,35),
       (2,70,54,47,27),(2,73,50,45,29),(2,75,57,42,25),(2,60,55,44,32),
       (2,64,63,59,20),(2,58,52,46,34),(2,58,52,43,38),(2,75,62,56,19),
       (2,62,52,44,33),(2,61,59,52,24),(2,68,53,51,27),(2,71,64,59,18),
       (2,75,66,37,26),(2,68,67,52,21),(2,66,49,42,38),(2,75,64,53,20),
       (2,69,65,39,28),(2,73,55,40,30),(2,73,59,36,30),(2,73,69,46,20)])
      (by decide +kernel)
  have b50 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 26716051781810933 ≤ p ∧ p < 27329933924479037 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,70,67,64,15),(2,65,58,47,25),(2,65,57,43,29),(2,72,57,41,27),
       (2,74,68,58,15),(2,70,55,50,24),(2,64,61,47,24),(2,57,50,46,39),
       (2,56,52,45,39),(2,70,63,37,29),(2,72,63,59,18),(2,69,55,51,24),
       (2,59,55,50,31),(2,65,53,41,36),(2,65,52,49,31),(2,70,45,41,37),
       (2,71,48,40,34),(2,67,66,61,18),(2,57,55,46,33),(2,71,53,43,30),
       (2,69,53,46,29),(2,69,63,48,23),(2,74,45,44,31),(2,53,51,48,41),
       (2,70,65,44,23),(2,74,55,44,25),(2,57,49,48,39),(2,70,51,44,30),
       (2,65,50,49,32),(2,73,70,52,19),(2,66,51,48,31),(2,68,56,55,23),
       (2,67,62,52,23),(2,73,54,44,28),(2,73,70,69,13),(2,74,48,44,30),
       (2,73,71,54,18),(2,68,48,42,35),(2,63,56,54,24),(2,72,65,33,29),
       (2,71,61,40,26),(2,71,56,54,22),(2,66,61,54,23),(2,72,70,59,15),
       (2,59,56,49,30),(2,69,56,40,30),(2,66,52,45,32),(2,66,51,42,36),
       (2,65,50,43,35),(2,69,45,40,39),(2,71,62,40,25),(2,71,69,41,23),
       (2,64,55,48,30),(2,73,47,46,30),(2,71,48,44,31),(2,74,65,37,27),
       (2,70,57,43,26),(2,63,56,39,37),(2,53,51,49,41),(2,69,60,33,32),
       (2,62,60,38,33),(2,57,53,49,36),(2,75,66,57,17),(2,70,49,41,33)])
      (by decide +kernel)
  have b51 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 27329933924479037 ≤ p ∧ p < 27930203012692637 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,62,50,45,37),(2,74,56,34,32),(2,69,55,50,26),(2,71,45,40,38),
       (2,69,54,44,29),(2,71,68,36,25),(2,65,63,43,26),(2,69,59,42,27),
       (2,69,59,57,21),(2,62,58,49,27),(2,67,54,52,27),(2,68,53,40,33),
       (2,74,45,42,33),(2,64,51,49,32),(2,75,56,52,22),(2,74,56,35,32),
       (2,71,46,41,34),(2,62,54,47,32),(2,64,50,43,37),(2,62,59,53,24),
       (2,71,62,33,31),(2,71,57,43,25),(2,75,54,47,25),(2,72,51,41,32),
       (2,65,56,39,34),(2,63,49,48,33),(2,53,49,47,43),(2,75,66,34,28),
       (2,67,60,36,32),(2,65,54,41,34),(2,68,66,61,17),(2,72,50,47,29),
       (2,70,48,40,36),(2,71,53,50,28),(2,67,57,36,34),(2,68,65,61,18),
       (2,65,59,36,35),(2,61,52,44,34),(2,70,57,40,29),(2,60,55,49,31),
       (2,68,61,51,22),(2,66,55,54,26),(2,69,64,48,23),(2,61,49,41,40),
       (2,69,58,37,32),(2,75,56,52,23),(2,70,60,50,22),(2,69,57,44,26),
       (2,66,52,41,37),(2,72,66,52,21),(2,74,51,38,36),(2,69,66,39,27),
       (2,65,60,43,28),(2,74,57,52,22),(2,61,55,42,37),(2,66,54,49,30),
       (2,67,58,44,25),(2,65,61,43,27),(2,63,59,56,22),(2,69,49,47,31),
       (2,65,56,52,25),(2,54,47,46,43),(2,72,60,49,22),(2,65,58,38,33)])
      (by decide +kernel)
  have b52 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 27930203012692637 ≤ p ∧ p < 28611922899510389 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,62,55,41,37),(2,60,47,44,39),(2,74,67,36,25),(2,63,62,60,21),
       (2,64,63,59,21),(2,66,55,46,30),(2,65,47,46,34),(2,62,57,52,27),
       (2,72,58,36,31),(2,63,51,43,36),(2,59,57,40,36),(2,60,59,52,25),
       (2,60,59,44,29),(2,61,53,44,34),(2,63,61,36,34),(2,71,54,48,28),
       (2,72,67,64,15),(2,70,61,35,31),(2,73,59,50,22),(2,65,60,36,33),
       (2,71,57,40,29),(2,75,56,53,23),(2,75,60,46,22),(2,63,47,44,38),
       (2,60,58,50,28),(2,66,60,46,24),(2,68,52,47,30),(2,67,57,40,31),
       (2,63,60,50,24),(2,75,45,40,37),(2,60,51,43,38),(2,68,65,48,23),
       (2,65,53,43,33),(2,67,59,45,25),(2,73,72,68,14),(2,66,51,43,33),
       (2,71,58,35,32),(2,73,53,38,36),(2,71,59,52,22),(2,66,61,34,33),
       (2,71,63,55,21),(2,52,49,46,44),(2,62,49,42,40),(2,74,52,49,27),
       (2,66,56,38,36),(2,59,49,48,38),(2,72,48,41,33),(2,69,62,37,31),
       (2,63,57,44,30),(2,63,56,47,29),(2,65,61,39,32),(2,75,55,42,29),
       (2,61,50,48,34),(2,70,55,47,27),(2,65,61,37,33),(2,73,68,35,26),
       (2,61,55,52,30),(2,67,60,58,20),(2,60,59,53,25),(2,57,50,49,39),
       (2,72,57,44,24),(2,64,57,39,36),(2,75,65,60,16),(2,70,51,46,30)])
      (by decide +kernel)
  have b53 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 28611922899510389 ≤ p ∧ p < 29173639808770109 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,62,57,48,29),(2,67,60,44,24),(2,58,50,42,41),(2,62,51,45,36),
       (2,68,67,59,18),(2,62,58,52,26),(2,66,48,44,35),(2,70,56,47,24),
       (2,73,50,47,29),(2,69,60,34,32),(2,60,48,46,38),(2,64,51,50,32),
       (2,74,66,51,21),(2,74,70,46,20),(2,70,52,40,33),(2,57,56,48,32),
       (2,71,56,35,33),(2,75,49,40,33),(2,63,57,51,28),(2,73,61,40,25),
       (2,71,68,51,20),(2,75,58,34,31),(2,74,72,68,13),(2,71,63,40,26),
       (2,63,54,47,32),(2,60,57,40,34),(2,68,53,40,34),(2,63,49,46,36),
       (2,75,70,45,21),(2,68,64,35,31),(2,73,66,43,23),(2,61,52,44,36),
       (2,51,50,46,45),(2,70,69,56,18),(2,75,72,54,18),(2,73,69,41,22),
       (2,70,59,42,28),(2,71,58,42,27),(2,69,67,34,29),(2,58,53,45,38),
       (2,68,53,40,35),(2,71,44,40,39),(2,74,51,50,28),(2,59,55,41,39),
       (2,70,62,41,26),(2,72,54,48,28),(2,66,45,44,38),(2,72,48,40,36),
       (2,69,57,46,25),(2,71,62,35,31),(2,73,61,40,26),(2,73,56,54,22),
       (2,69,55,39,35),(2,70,48,44,32),(2,67,59,41,29),(2,64,54,52,30),
       (2,71,50,41,33),(2,75,59,50,22),(2,74,72,32,27),(2,69,68,43,23),
       (2,71,65,34,30),(2,70,66,64,16),(2,67,61,59,20),(2,71,60,39,29)])
      (by decide +kernel)
  have b54 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 29173639808770109 ≤ p ∧ p < 29738031815901869 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,71,61,41,26),(2,56,54,46,38),(2,74,67,34,27),(2,67,44,43,38),
       (2,67,52,45,32),(2,70,57,45,26),(2,61,50,42,40),(2,65,46,43,39),
       (2,54,52,47,42),(2,63,55,41,37),(2,59,55,43,36),(2,72,63,55,21),
       (2,73,63,37,29),(2,73,66,53,21),(2,75,46,42,33),(2,65,64,58,21),
       (2,69,46,42,38),(2,59,51,50,35),(2,74,67,51,20),(2,72,54,51,25),
       (2,65,61,47,25),(2,57,54,49,36),(2,64,55,45,32),(2,74,57,37,32),
       (2,72,71,35,25),(2,67,56,43,29),(2,61,52,46,35),(2,71,61,42,26),
       (2,70,55,53,24),(2,65,58,56,23),(2,60,58,51,27),(2,71,69,56,18),
       (2,69,60,42,27),(2,73,69,48,21),(2,61,48,47,38),(2,75,68,60,15),
       (2,70,57,43,27),(2,71,55,52,24),(2,57,50,45,40),(2,68,50,41,36),
       (2,66,62,60,20),(2,67,62,54,23),(2,73,66,62,16),(2,71,49,42,34),
       (2,72,61,35,31),(2,63,60,46,28),(2,71,62,38,30),(2,64,51,45,35),
       (2,59,56,41,37),(2,61,55,41,38),(2,75,61,55,21),(2,75,48,47,30),
       (2,72,59,56,21),(2,59,58,40,34),(2,74,59,40,27),(2,59,50,48,38),
       (2,74,56,44,24),(2,58,57,56,24),(2,71,42,41,40),(2,75,67,50,21),
       (2,69,63,62,19),(2,67,53,45,32),(2,69,66,48,22),(2,57,55,48,34)])
      (by decide +kernel)
  have b55 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 29738031815901869 ≤ p ∧ p < 30317821803021437 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,69,52,43,32),(2,70,65,58,19),(2,66,63,38,32),(2,73,65,33,30),
       (2,74,55,36,35),(2,71,54,50,28),(2,68,63,57,20),(2,71,57,45,26),
       (2,70,61,57,20),(2,61,57,48,30),(2,61,53,43,38),(2,72,66,59,18),
       (2,61,50,48,36),(2,60,51,48,35),(2,63,47,46,38),(2,69,62,43,24),
       (2,65,55,42,34),(2,71,53,52,28),(2,69,66,48,23),(2,66,51,43,35),
       (2,75,51,42,32),(2,59,56,42,37),(2,58,57,40,38),(2,65,61,42,30),
       (2,74,72,44,21),(2,67,59,49,24),(2,75,49,47,30),(2,66,60,49,24),
       (2,73,70,35,25),(2,64,61,49,26),(2,74,48,45,31),(2,73,67,36,28),
       (2,70,65,48,23),(2,62,60,49,28),(2,64,55,40,38),(2,64,59,38,36),
       (2,75,73,54,18),(2,74,62,36,30),(2,66,48,45,37),(2,72,64,55,21),
       (2,62,58,46,29),(2,74,64,60,17),(2,63,62,46,27),(2,62,48,42,41),
       (2,74,66,33,29),(2,67,56,48,28),(2,64,56,39,38),(2,64,56,53,28),
       (2,72,59,41,28),(2,72,61,60,19),(2,67,52,42,37),(2,75,54,38,34),
       (2,68,56,49,26),(2,70,67,45,22),(2,75,64,54,21),(2,73,57,40,29),
       (2,63,56,40,34),(2,75,60,42,24),(2,71,44,43,35),(2,74,66,59,17),
       (2,74,62,41,24),(2,65,47,42,40),(2,65,57,45,30),(2,75,71,33,26)])
      (by decide +kernel)
  have b56 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 30317821803021437 ≤ p ∧ p < 31140517701622613 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,71,69,38,26),(2,63,50,48,34),(2,68,51,47,31),(2,75,63,37,29),
       (2,72,63,38,29),(2,65,51,44,34),(2,62,55,42,38),(2,66,54,40,38),
       (2,64,55,42,37),(2,72,67,66,15),(2,60,45,43,41),(2,70,51,49,30),
       (2,70,55,43,30),(2,71,63,35,31),(2,59,52,46,38),(2,74,68,37,26),
       (2,67,46,44,36),(2,68,64,57,20),(2,71,70,35,27),(2,71,50,46,31),
       (2,75,54,52,24),(2,67,61,44,25),(2,71,70,51,20),(2,75,65,34,29),
       (2,72,70,38,24),(2,66,49,48,33),(2,75,51,46,29),(2,70,57,49,24),
       (2,63,62,50,25),(2,67,53,42,37),(2,63,56,44,31),(2,68,56,46,27),
       (2,75,61,38,29),(2,73,68,34,27),(2,75,74,71,12),(2,75,64,39,28),
       (2,60,59,54,25),(2,72,50,40,36),(2,74,69,36,26),(2,74,69,55,19),
       (2,64,56,47,30),(2,73,64,47,23),(2,53,50,47,45),(2,68,67,47,23),
       (2,70,53,40,35),(2,66,63,55,23),(2,67,65,42,27),(2,75,67,38,26),
       (2,57,53,52,36),(2,64,51,44,37),(2,65,54,40,39),(2,73,46,41,36),
       (2,66,57,39,36),(2,72,65,61,18),(2,72,68,36,27),(2,75,68,38,24),
       (2,63,61,57,22),(2,71,61,34,32),(2,67,59,44,28),(2,62,56,41,34),
       (2,65,53,50,32),(2,58,48,43,41),(2,75,63,47,23),(2,67,57,49,27)])
      (by decide +kernel)
  have b57 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 31140517701622613 ≤ p ∧ p < 31726363303350029 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,65,55,48,31),(2,69,65,33,32),(2,70,47,41,38),(2,69,59,45,26),
       (2,73,44,40,39),(2,65,49,43,39),(2,68,53,51,29),(2,70,57,47,25),
       (2,75,64,37,29),(2,71,63,40,27),(2,62,61,52,25),(2,60,57,41,35),
       (2,51,50,47,46),(2,68,61,43,26),(2,64,56,40,35),(2,66,61,36,34),
       (2,59,53,45,39),(2,68,54,40,35),(2,70,65,63,18),(2,75,69,37,26),
       (2,73,65,46,23),(2,68,57,37,36),(2,69,49,42,38),(2,75,57,40,29),
       (2,70,63,51,22),(2,65,63,47,25),(2,73,60,39,29),(2,65,58,43,30),
       (2,69,57,49,26),(2,66,47,44,38),(2,68,58,39,32),(2,63,52,46,35),
       (2,61,58,46,30),(2,61,52,45,38),(2,75,70,35,26),(2,66,61,36,35),
       (2,68,62,58,20),(2,61,52,47,37),(2,58,55,46,35),(2,69,64,52,22),
       (2,61,60,54,24),(2,62,59,40,33),(2,69,67,61,18),(2,70,57,47,26),
       (2,71,69,52,21),(2,64,50,49,34),(2,60,51,49,36),(2,67,44,42,40),
       (2,64,56,44,31),(2,60,54,45,36),(2,66,58,40,32),(2,75,74,69,14),
       (2,73,51,49,29),(2,60,53,47,36),(2,74,53,44,30),(2,59,55,52,32),
       (2,65,54,48,32),(2,74,66,44,23),(2,73,49,41,35),(2,66,63,36,33),
       (2,75,51,43,31),(2,75,54,38,36),(2,75,64,47,22),(2,74,53,46,29)])
      (by decide +kernel)
  have b58 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 31726363303350029 ≤ p ∧ p < 32425613228755277 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,68,61,39,31),(2,63,62,48,27),(2,71,54,47,29),(2,54,53,45,43),
       (2,74,58,41,28),(2,60,59,49,29),(2,70,57,42,30),(2,74,46,40,38),
       (2,70,57,37,34),(2,73,69,32,30),(2,74,72,46,21),(2,68,64,41,27),
       (2,58,56,48,32),(2,69,68,54,21),(2,70,51,50,30),(2,68,67,37,30),
       (2,71,65,63,18),(2,66,62,36,35),(2,66,51,45,34),(2,71,63,51,22),
       (2,70,46,45,33),(2,63,51,46,37),(2,64,60,53,24),(2,74,60,40,27),
       (2,74,51,39,38),(2,73,45,42,38),(2,73,54,50,28),(2,61,55,43,37),
       (2,69,62,54,22),(2,67,54,45,32),(2,70,58,45,25),(2,64,52,46,34),
       (2,64,52,43,38),(2,72,61,34,32),(2,70,64,36,31),(2,68,57,56,22),
       (2,75,61,41,25),(2,68,62,40,29),(2,72,63,38,30),(2,73,52,39,38),
       (2,59,55,53,32),(2,68,65,52,22),(2,53,50,49,44),(2,64,56,42,33),
       (2,68,64,42,27),(2,65,55,46,32),(2,62,53,49,34),(2,66,50,46,35),
       (2,71,70,37,28),(2,71,70,51,21),(2,71,45,44,34),(2,73,59,37,32),
       (2,75,44,40,39),(2,59,46,44,42),(2,66,65,45,25),(2,60,54,53,32),
       (2,71,63,57,20),(2,74,64,48,22),(2,62,56,55,28),(2,71,49,43,33),
       (2,68,52,42,36),(2,62,61,42,32),(2,74,71,42,23),(2,72,69,43,22)])
      (by decide +kernel)
  have b59 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 32425613228755277 ≤ p ∧ p < 33188626762302917 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,69,57,50,25),(2,75,61,42,25),(2,64,60,49,28),(2,70,64,51,23),
       (2,62,55,43,37),(2,74,64,36,30),(2,67,65,43,25),(2,57,54,53,35),
       (2,64,48,42,41),(2,71,46,45,33),(2,72,52,41,33),(2,75,65,35,30),
       (2,72,69,52,21),(2,62,54,46,34),(2,71,68,38,28),(2,68,54,40,36),
       (2,58,57,42,38),(2,74,58,37,32),(2,70,67,47,22),(2,65,58,54,24),
       (2,69,57,47,28),(2,67,53,41,38),(2,58,54,50,35),(2,66,52,44,34),
       (2,70,58,43,27),(2,74,54,53,25),(2,72,56,45,28),(2,66,54,41,38),
       (2,72,54,47,29),(2,69,66,56,20),(2,64,63,51,24),(2,68,50,43,34),
       (2,69,61,38,32),(2,66,64,35,34),(2,74,49,47,31),(2,66,49,45,38),
       (2,67,49,45,37),(2,75,55,52,24),(2,65,59,41,32),(2,69,68,62,17),
       (2,62,59,47,30),(2,70,60,54,22),(2,74,50,40,37),(2,60,52,46,38),
       (2,62,57,55,27),(2,75,62,38,30),(2,72,69,61,16),(2,72,64,42,25),
       (2,66,60,46,28),(2,64,53,49,33),(2,56,49,48,41),(2,70,53,41,34),
       (2,65,57,40,35),(2,73,60,52,23),(2,74,51,40,35),(2,62,56,49,31),
       (2,68,60,55,22),(2,75,72,60,15),(2,69,53,41,37),(2,70,54,40,34),
       (2,64,57,54,27),(2,66,49,42,40),(2,72,64,40,27),(2,70,48,43,35)])
      (by decide +kernel)
  have b60 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 33188626762302917 ≤ p ∧ p < 33928303048489757 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,71,52,46,31),(2,72,66,37,30),(2,74,72,42,22),(2,70,50,43,33),
       (2,62,52,49,36),(2,66,59,43,30),(2,74,69,57,18),(2,72,56,40,31),
       (2,63,52,49,34),(2,71,67,47,22),(2,63,62,44,29),(2,65,56,43,32),
       (2,70,61,43,26),(2,70,53,41,35),(2,74,66,46,22),(2,73,51,43,32),
       (2,71,52,51,29),(2,61,57,42,37),(2,71,52,41,35),(2,71,65,61,19),
       (2,69,58,36,34),(2,73,51,49,30),(2,73,72,55,19),(2,68,58,50,24),
       (2,72,57,44,28),(2,73,50,42,35),(2,74,48,40,38),(2,62,57,41,37),
       (2,72,62,42,27),(2,72,55,54,24),(2,72,62,57,21),(2,75,57,43,27),
       (2,72,53,42,33),(2,59,57,43,34),(2,71,49,48,32),(2,69,59,41,30),
       (2,67,61,44,27),(2,75,71,56,17),(2,70,46,45,34),(2,70,49,43,35),
       (2,73,57,49,24),(2,63,62,50,27),(2,65,54,43,36),(2,62,45,44,42),
       (2,65,54,42,39),(2,54,52,51,42),(2,66,52,51,32),(2,68,63,40,29),
       (2,73,69,43,22),(2,66,44,43,40),(2,69,51,40,39),(2,66,50,48,34),
       (2,74,69,65,15),(2,75,63,34,31),(2,70,61,39,31),(2,67,58,57,22),
       (2,68,49,45,35),(2,73,56,36,34),(2,67,61,45,28),(2,65,54,53,31),
       (2,59,58,51,30),(2,73,69,52,21),(2,71,69,59,18),(2,67,64,44,26)])
      (by decide +kernel)
  have b61 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 33928303048489757 ≤ p ∧ p < 34734794973771797 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,75,69,53,20),(2,64,52,48,35),(2,62,58,49,30),(2,75,55,51,25),
       (2,73,69,43,23),(2,75,65,36,30),(2,71,57,37,36),(2,67,58,42,31),
       (2,71,70,59,17),(2,61,55,44,36),(2,74,71,63,15),(2,69,67,65,17),
       (2,61,54,50,33),(2,67,56,47,29),(2,75,70,51,20),(2,66,59,50,28),
       (2,75,45,44,33),(2,74,72,32,29),(2,69,45,44,38),(2,72,63,34,32),
       (2,64,63,40,32),(2,70,57,47,27),(2,64,62,44,29),(2,71,67,40,25),
       (2,63,54,43,38),(2,54,50,48,44),(2,75,46,40,39),(2,61,54,49,34),
       (2,74,49,42,37),(2,75,74,57,16),(2,65,63,56,22),(2,71,51,42,37),
       (2,72,68,57,19),(2,63,57,45,32),(2,74,65,38,29),(2,66,58,42,32),
       (2,67,50,45,37),(2,65,51,49,34),(2,61,50,48,39),(2,53,52,48,44),
       (2,63,54,46,35),(2,70,57,38,35),(2,56,49,44,43),(2,73,54,40,33),
       (2,65,57,40,36),(2,74,51,40,36),(2,70,52,51,30),(2,71,68,39,27),
       (2,71,66,41,26),(2,67,51,45,35),(2,70,67,38,29),(2,70,69,55,20),
       (2,66,60,53,24),(2,74,46,42,38),(2,75,67,63,16),(2,73,67,39,28),
       (2,69,60,39,32),(2,61,49,43,41),(2,71,67,66,16),(2,74,50,45,32),
       (2,73,70,65,15),(2,69,57,39,34),(2,70,59,46,26),(2,61,53,42,41)])
      (by decide +kernel)
  have b62 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 34734794973771797 ≤ p ∧ p < 35667430321746149 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,68,59,49,26),(2,72,69,45,22),(2,62,52,50,36),(2,75,74,72,13),
       (2,74,71,56,18),(2,66,61,48,27),(2,60,57,40,39),(2,74,68,53,21),
       (2,56,55,50,38),(2,71,60,38,32),(2,75,64,35,31),(2,74,55,50,27),
       (2,71,48,41,39),(2,65,49,48,38),(2,73,58,46,24),(2,70,50,43,34),
       (2,62,54,49,35),(2,64,57,47,31),(2,74,56,37,35),(2,70,69,62,17),
       (2,75,60,41,28),(2,66,58,44,30),(2,64,62,41,32),(2,75,55,45,29),
       (2,66,55,54,29),(2,72,56,50,25),(2,63,61,51,28),(2,72,65,37,31),
       (2,57,51,49,40),(2,74,55,53,25),(2,73,64,36,31),(2,70,53,51,30),
       (2,75,61,41,27),(2,68,56,42,32),(2,75,44,42,39),(2,64,54,48,33),
       (2,61,46,45,42),(2,67,48,42,40),(2,74,73,37,25),(2,71,69,55,20),
       (2,74,70,53,20),(2,68,65,45,24),(2,63,59,44,31),(2,67,57,43,31),
       (2,66,53,43,38),(2,74,71,38,25),(2,65,64,38,34),(2,65,56,47,31),
       (2,64,54,46,35),(2,64,46,45,40),(2,73,59,44,25),(2,70,57,48,28),
       (2,74,62,41,28),(2,61,54,48,36),(2,67,49,47,37),(2,75,49,46,32),
       (2,67,55,42,37),(2,63,58,43,32),(2,70,48,45,35),(2,68,65,54,23),
       (2,69,63,59,21),(2,71,68,35,30),(2,64,54,49,33),(2,70,65,42,28)])
      (by decide +kernel)
  have b63 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 35667430321746149 ≤ p ∧ p < 36434360859066629 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,75,74,31,30),(2,58,50,45,42),(2,70,44,43,39),(2,73,51,45,32),
       (2,70,54,46,31),(2,70,59,45,28),(2,75,46,43,35),(2,69,67,37,31),
       (2,75,66,37,30),(2,65,60,39,36),(2,68,61,47,25),(2,74,58,44,25),
       (2,60,56,44,33),(2,72,71,59,17),(2,58,52,50,39),(2,65,57,42,34),
       (2,64,63,44,29),(2,70,69,47,23),(2,69,60,47,25),(2,63,61,52,27),
       (2,75,64,33,32),(2,70,57,38,36),(2,75,52,40,36),(2,69,64,38,32),
       (2,72,66,40,27),(2,65,62,50,28),(2,58,55,52,33),(2,68,55,41,34),
       (2,65,59,46,30),(2,74,71,36,28),(2,65,53,44,38),(2,72,48,41,39),
       (2,67,58,52,26),(2,65,54,44,37),(2,60,58,41,36),(2,75,50,42,36),
       (2,55,52,47,43),(2,66,51,47,36),(2,61,55,46,36),(2,59,56,55,30),
       (2,60,54,46,38),(2,71,52,46,32),(2,71,57,48,28),(2,66,62,38,37),
       (2,68,61,47,26),(2,64,62,44,30),(2,68,60,36,35),(2,59,55,45,39),
       (2,65,58,47,30),(2,70,68,62,18),(2,72,57,38,35),(2,72,68,46,22),
       (2,66,58,43,31),(2,72,69,39,28),(2,67,50,48,34),(2,60,59,56,24),
       (2,65,56,53,29),(2,73,50,43,33),(2,65,57,44,32),(2,60,53,47,39),
       (2,71,68,61,18),(2,59,54,47,39),(2,63,48,43,41),(2,63,53,52,33)])
      (by decide +kernel)
  have b64 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 36434360859066629 ≤ p ∧ p < 37557240356955029 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,72,69,55,20),(2,62,54,49,36),(2,66,61,52,25),(2,65,58,40,34),
       (2,69,56,51,27),(2,73,67,55,21),(2,69,60,42,30),(2,67,58,41,32),
       (2,57,56,48,37),(2,62,55,46,36),(2,69,55,50,30),(2,68,62,47,26),
       (2,73,58,37,33),(2,74,73,58,16),(2,72,65,63,19),(2,60,49,44,41),
       (2,69,47,43,39),(2,66,58,54,26),(2,64,58,54,27),(2,61,48,47,40),
       (2,73,62,44,24),(2,73,71,39,25),(2,55,51,46,45),(2,71,62,45,26),
       (2,71,64,44,24),(2,72,63,43,25),(2,75,64,57,20),(2,61,56,52,31),
       (2,65,61,59,22),(2,57,50,45,43),(2,69,67,52,23),(2,73,70,32,31),
       (2,65,64,38,36),(2,66,63,57,23),(2,67,50,47,37),(2,63,46,45,41),
       (2,75,73,34,27),(2,64,63,39,36),(2,75,65,40,28),(2,68,56,43,31),
       (2,67,56,41,33),(2,66,53,48,34),(2,74,61,54,22),(2,68,51,46,33),
       (2,67,60,53,24),(2,66,52,47,37),(2,68,62,50,24),(2,68,61,38,33),
       (2,75,72,36,27),(2,73,57,56,22),(2,66,62,50,27),(2,73,57,47,27),
       (2,70,61,49,24),(2,71,67,40,27),(2,69,68,38,30),(2,73,60,38,32),
       (2,69,61,40,31),(2,62,61,54,27),(2,73,57,38,34),(2,61,54,53,33),
       (2,72,56,39,34),(2,58,57,43,38),(2,74,48,44,33),(2,64,56,40,39)])
      (by decide +kernel)
  have b65 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 37557240356955029 ≤ p ∧ p < 38369300394091949 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,61,54,50,36),(2,67,65,47,25),(2,72,44,43,39),(2,66,59,53,28),
       (2,59,54,52,37),(2,72,54,41,34),(2,69,67,43,24),(2,72,54,46,31),
       (2,65,53,51,33),(2,63,59,41,35),(2,71,67,33,32),(2,75,53,51,29),
       (2,75,71,60,16),(2,59,51,47,40),(2,60,57,56,27),(2,71,69,33,31),
       (2,61,52,49,39),(2,74,46,44,35),(2,75,70,39,26),(2,56,55,52,38),
       (2,65,56,52,30),(2,58,55,52,34),(2,58,55,46,39),(2,62,59,42,36),
       (2,71,48,44,37),(2,72,57,49,28),(2,64,48,43,42),(2,62,56,43,36),
       (2,71,66,57,21),(2,67,57,55,25),(2,67,53,45,37),(2,68,64,62,20),
       (2,66,51,49,37),(2,67,58,46,29),(2,68,64,37,33),(2,66,63,38,37),
       (2,75,53,42,34),(2,70,58,38,34),(2,66,62,41,32),(2,73,49,41,39),
       (2,67,56,40,36),(2,73,68,46,23),(2,73,54,40,36),(2,68,60,46,27),
       (2,72,68,58,19),(2,68,63,47,25),(2,58,50,47,41),(2,65,58,54,28),
       (2,72,50,41,39),(2,72,54,42,35),(2,71,62,48,24),(2,73,60,35,33),
       (2,65,64,45,29),(2,71,49,45,36),(2,57,53,47,42),(2,73,50,43,34),
       (2,67,60,51,26),(2,73,58,47,26),(2,69,62,48,26),(2,58,52,47,40),
       (2,66,54,46,35),(2,69,65,40,30),(2,66,46,45,40),(2,63,60,41,33)])
      (by decide +kernel)
  have b66 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 38369300394091949 ≤ p ∧ p < 39331342331591789 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,61,53,49,39),(2,69,63,60,21),(2,66,60,45,30),(2,72,56,50,27),
       (2,64,51,47,39),(2,70,50,47,33),(2,66,56,42,36),(2,60,48,46,41),
       (2,65,59,54,27),(2,75,71,39,26),(2,72,68,48,23),(2,61,55,49,36),
       (2,53,52,51,45),(2,63,53,52,35),(2,72,69,40,25),(2,69,64,35,34),
       (2,73,71,58,18),(2,75,71,59,17),(2,63,50,43,41),(2,74,65,34,32),
       (2,68,63,45,27),(2,71,58,38,34),(2,74,71,38,27),(2,62,56,45,34),
       (2,63,61,48,30),(2,75,57,56,22),(2,60,59,47,32),(2,63,61,50,29),
       (2,70,61,42,30),(2,55,51,48,45),(2,73,52,46,32),(2,73,57,48,28),
       (2,57,56,50,37),(2,63,58,53,29),(2,75,48,41,39),(2,66,63,52,25),
       (2,57,56,51,34),(2,75,64,42,27),(2,57,51,44,43),(2,67,51,47,36),
       (2,71,56,44,30),(2,69,66,38,32),(2,72,61,48,24),(2,72,63,58,21),
       (2,72,69,33,31),(2,63,59,55,28),(2,63,62,45,31),(2,68,58,50,28),
       (2,67,44,43,41),(2,67,58,43,31),(2,71,50,47,33),(2,55,54,51,41),
       (2,70,58,53,24),(2,63,57,51,31),(2,68,54,43,35),(2,67,56,51,29),
       (2,59,53,44,41),(2,68,45,43,40),(2,68,61,38,34),(2,74,56,38,36),
       (2,75,74,38,25),(2,65,58,46,31),(2,69,53,44,35),(2,70,57,51,27)])
      (by decide +kernel)
  have b67 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 39331342331591789 ≤ p ∧ p < 40346066943171413 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,67,64,51,24),(2,65,63,45,30),(2,63,56,52,31),(2,70,62,37,34),
       (2,75,71,38,28),(2,64,53,52,34),(2,62,54,52,34),(2,64,58,55,27),
       (2,71,63,41,29),(2,74,69,34,30),(2,60,58,48,32),(2,58,53,52,39),
       (2,62,50,47,40),(2,74,61,35,33),(2,60,56,44,36),(2,75,60,59,21),
       (2,58,54,43,42),(2,74,60,40,30),(2,65,62,53,28),(2,75,60,35,33),
       (2,69,44,43,40),(2,73,62,45,26),(2,64,58,56,24),(2,69,65,62,20),
       (2,71,69,34,31),(2,68,64,45,27),(2,58,47,46,43),(2,65,58,42,34),
       (2,73,52,50,31),(2,67,66,44,27),(2,63,61,40,37),(2,70,65,59,21),
       (2,70,54,50,31),(2,65,53,51,35),(2,70,60,49,26),(2,70,63,49,24),
       (2,68,64,42,30),(2,71,70,49,22),(2,69,61,47,28),(2,64,55,48,35),
       (2,64,58,53,29),(2,56,55,44,42),(2,61,53,43,41),(2,63,54,53,33),
       (2,63,49,45,42),(2,54,53,50,44),(2,75,61,45,25),(2,70,57,47,29),
       (2,64,54,44,39),(2,69,68,35,32),(2,61,56,44,37),(2,59,55,50,38),
       (2,73,67,60,19),(2,75,57,53,24),(2,72,52,43,35),(2,64,59,55,28),
       (2,66,65,49,28),(2,66,65,51,25),(2,74,44,41,40),(2,73,50,42,39),
       (2,75,52,46,32),(2,59,50,49,41),(2,63,53,48,39),(2,72,60,36,34)])
      (by decide +kernel)
  have b68 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 40346066943171413 ≤ p ∧ p < 41432933365657013 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,70,53,43,36),(2,63,62,40,37),(2,73,61,37,33),(2,67,58,49,29),
       (2,68,62,52,24),(2,69,64,36,35),(2,63,55,48,36),(2,69,51,47,34),
       (2,75,67,34,31),(2,60,54,52,37),(2,62,53,43,41),(2,61,46,45,43),
       (2,72,61,47,26),(2,60,56,49,33),(2,71,68,61,19),(2,70,65,47,24),
       (2,73,68,42,24),(2,74,55,45,31),(2,67,53,49,34),(2,62,54,43,40),
       (2,71,65,59,21),(2,68,49,45,39),(2,71,65,35,33),(2,72,56,51,28),
       (2,59,50,49,42),(2,71,57,47,29),(2,65,62,60,23),(2,69,61,42,31),
       (2,73,52,48,32),(2,62,61,41,37),(2,60,57,52,32),(2,72,62,61,21),
       (2,70,69,66,17),(2,75,56,44,29),(2,69,59,39,37),(2,66,48,43,42),
       (2,66,62,54,26),(2,75,70,40,24),(2,65,59,52,29),(2,72,64,45,26),
       (2,67,66,49,25),(2,62,49,47,42),(2,75,51,42,38),(2,74,71,64,16),
       (2,65,57,49,32),(2,60,50,46,42),(2,71,53,42,39),(2,65,60,43,32),
       (2,68,50,48,37),(2,72,66,58,20),(2,67,61,58,22),(2,69,57,45,31),
       (2,69,64,48,26),(2,66,46,45,41),(2,73,69,38,29),(2,74,69,36,30),
       (2,63,54,46,39),(2,61,54,53,36),(2,71,55,51,30),(2,75,59,48,26),
       (2,58,57,48,36),(2,62,57,44,36),(2,69,56,54,28),(2,72,63,48,24)])
      (by decide +kernel)
  have b69 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 41432933365657013 ≤ p ∧ p < 42618152839443029 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,56,52,46,43),(2,71,57,52,28),(2,74,71,61,17),(2,64,60,41,34),
       (2,65,53,51,36),(2,72,70,49,23),(2,55,52,51,43),(2,61,58,54,30),
       (2,71,69,36,31),(2,63,62,50,30),(2,64,60,51,29),(2,73,67,57,20),
       (2,72,59,48,27),(2,70,64,47,25),(2,75,69,63,17),(2,56,54,49,41),
       (2,68,63,56,22),(2,69,65,44,28),(2,73,61,47,25),(2,70,45,43,40),
       (2,67,55,46,33),(2,75,61,37,33),(2,72,52,42,39),(2,75,58,37,36),
       (2,72,68,61,19),(2,65,59,40,38),(2,65,49,44,41),(2,61,60,43,33),
       (2,58,51,49,41),(2,67,59,40,35),(2,58,54,45,41),(2,69,49,42,41),
       (2,70,49,48,37),(2,64,53,49,39),(2,75,73,32,31),(2,60,58,42,39),
       (2,74,56,39,37),(2,74,71,37,29),(2,69,63,50,25),(2,72,53,52,31),
       (2,66,59,42,34),(2,73,52,45,33),(2,67,58,50,29),(2,73,62,47,25),
       (2,73,56,51,28),(2,73,72,36,29),(2,72,56,53,27),(2,60,54,44,40),
       (2,64,63,62,23),(2,61,58,56,28),(2,54,53,50,46),(2,73,51,43,37),
       (2,75,56,42,32),(2,74,62,46,25),(2,70,64,37,34),(2,64,54,52,34),
       (2,71,50,46,37),(2,63,53,43,41),(2,74,53,42,38),(2,68,66,61,21),
       (2,71,67,65,19),(2,75,65,45,24),(2,70,57,40,34),(2,70,62,56,23)])
      (by decide +kernel)
  have b70 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 42618152839443029 ≤ p ∧ p < 43629815659900733 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,69,56,46,31),(2,66,53,52,34),(2,66,58,55,27),(2,65,64,53,28),
       (2,72,65,47,24),(2,68,66,41,30),(2,66,62,61,22),(2,62,52,47,40),
       (2,69,65,64,20),(2,63,57,55,30),(2,68,64,56,22),(2,70,62,43,29),
       (2,68,54,47,33),(2,63,55,50,36),(2,66,61,55,25),(2,75,65,59,20),
       (2,70,65,60,21),(2,74,70,55,21),(2,70,55,40,39),(2,73,57,45,30),
       (2,74,57,42,32),(2,73,66,44,24),(2,74,59,47,27),(2,70,59,42,32),
       (2,58,56,55,32),(2,67,61,52,27),(2,73,50,44,37),(2,75,74,38,27),
       (2,74,58,39,33),(2,62,60,56,26),(2,64,58,41,38),(2,64,59,56,26),
       (2,74,60,37,34),(2,72,59,39,34),(2,71,68,53,22),(2,64,59,40,39),
       (2,71,68,66,18),(2,74,59,56,23),(2,74,70,63,17),(2,63,54,52,36),
       (2,69,61,50,27),(2,73,56,54,25),(2,70,56,54,27),(2,68,59,53,27),
       (2,66,61,55,26),(2,70,58,45,30),(2,63,57,44,36),(2,71,60,57,23),
       (2,71,62,38,35),(2,63,62,41,37),(2,68,60,42,32),(2,69,63,48,27),
       (2,69,67,55,23),(2,75,68,50,22),(2,65,57,53,31),(2,75,53,49,32),
       (2,70,54,42,39),(2,73,54,50,31),(2,74,64,44,26),(2,64,55,47,38),
       (2,69,64,47,28),(2,60,54,52,38),(2,67,60,53,28),(2,74,70,33,31)])
      (by decide +kernel)
  have b71 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 43629815659900733 ≤ p ∧ p < 44600459366843477 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,64,61,56,24),(2,65,64,47,30),(2,64,60,48,31),(2,73,60,49,26),
       (2,73,63,49,24),(2,67,62,52,27),(2,66,62,48,30),(2,75,68,65,17),
       (2,67,54,49,34),(2,75,64,45,25),(2,63,57,45,37),(2,66,55,49,35),
       (2,70,47,46,39),(2,73,53,52,31),(2,71,70,62,19),(2,75,63,41,29),
       (2,56,54,52,40),(2,70,61,51,25),(2,58,51,50,41),(2,70,59,44,30),
       (2,75,63,61,20),(2,67,63,58,22),(2,74,48,46,36),(2,64,60,42,36),
       (2,71,56,49,30),(2,72,45,43,40),(2,69,64,39,33),(2,57,50,48,44),
       (2,73,64,39,32),(2,67,54,47,37),(2,60,56,48,36),(2,75,59,39,33),
       (2,71,53,44,37),(2,59,55,53,38),(2,70,51,48,35),(2,69,68,39,31),
       (2,61,47,45,44),(2,65,59,53,30),(2,74,73,64,16),(2,65,64,40,35),
       (2,66,59,51,30),(2,59,49,48,43),(2,62,55,52,36),(2,66,56,42,39),
       (2,64,46,45,43),(2,74,58,49,27),(2,64,56,54,31),(2,70,66,49,24),
       (2,59,53,49,41),(2,72,67,58,20),(2,71,54,42,39),(2,70,69,36,32),
       (2,66,62,54,27),(2,59,48,46,45),(2,64,54,52,36),(2,72,60,57,22),
       (2,70,64,63,21),(2,72,55,43,33),(2,74,71,66,16),(2,56,54,53,40),
       (2,72,53,47,33),(2,74,59,48,28),(2,59,57,50,37),(2,71,62,53,24)])
      (by decide +kernel)
  have b72 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 44600459366843477 ≤ p ∧ p < 45635440630053749 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,70,57,54,28),(2,65,62,42,35),(2,68,52,48,37),(2,71,61,49,28),
       (2,73,69,36,31),(2,68,65,50,26),(2,75,60,49,25),(2,67,66,65,21),
       (2,69,66,48,26),(2,73,57,55,24),(2,75,56,52,27),(2,68,56,42,37),
       (2,62,56,54,32),(2,62,47,45,44),(2,65,54,47,39),(2,72,58,39,37),
       (2,74,62,40,31),(2,59,53,49,42),(2,68,67,49,24),(2,72,62,38,35),
       (2,68,57,55,28),(2,67,46,45,42),(2,69,62,39,36),(2,70,58,52,28),
       (2,69,62,42,32),(2,69,60,59,22),(2,67,62,49,29),(2,72,68,41,28),
       (2,65,60,40,38),(2,64,62,42,37),(2,74,60,37,36),(2,75,49,46,37),
       (2,69,57,55,27),(2,72,70,62,19),(2,66,45,44,43),(2,66,65,40,33),
       (2,69,46,43,41),(2,71,65,48,25),(2,56,51,48,44),(2,62,57,42,40),
       (2,68,54,47,35),(2,70,55,45,33),(2,63,55,51,37),(2,59,58,55,31),
       (2,75,54,40,39),(2,73,54,49,32),(2,74,57,43,31),(2,72,54,41,39),
       (2,72,70,37,31),(2,70,59,43,31),(2,67,56,43,34),(2,71,57,54,28),
       (2,73,63,37,35),(2,69,61,46,29),(2,71,70,52,23),(2,66,55,50,34),
       (2,72,61,48,28),(2,75,73,46,22),(2,75,53,50,32),(2,72,53,44,37),
       (2,67,60,44,31),(2,73,64,47,25),(2,68,51,42,41),(2,70,68,54,22)])
      (by decide +kernel)
  have b73 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 45635440630053749 ≤ p ∧ p < 46584037454501333 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,69,63,44,29),(2,66,61,50,30),(2,75,69,33,32),(2,75,56,48,29),
       (2,68,65,57,23),(2,60,57,51,33),(2,74,62,49,26),(2,75,64,62,20),
       (2,72,58,45,30),(2,61,56,46,38),(2,55,53,49,48),(2,67,58,52,29),
       (2,61,58,46,34),(2,70,60,41,32),(2,68,67,61,21),(2,59,55,44,42),
       (2,64,50,47,41),(2,73,59,52,26),(2,75,59,38,37),(2,70,57,41,34),
       (2,72,54,42,39),(2,68,58,42,33),(2,74,57,54,26),(2,70,62,45,29),
       (2,70,60,53,26),(2,72,60,38,37),(2,63,56,47,36),(2,67,54,50,35),
       (2,69,67,60,21),(2,69,60,47,29),(2,61,57,50,34),(2,72,63,46,28),
       (2,75,72,62,18),(2,65,61,49,31),(2,72,61,49,28),(2,71,62,43,30),
       (2,66,63,55,26),(2,75,67,36,32),(2,65,62,48,31),(2,75,74,55,20),
       (2,65,63,51,29),(2,70,56,52,29),(2,73,58,54,24),(2,75,56,49,29),
       (2,71,70,53,23),(2,71,66,41,30),(2,72,59,46,29),(2,73,68,63,19),
       (2,58,50,46,44),(2,58,57,51,37),(2,71,67,45,26),(2,73,70,40,28),
       (2,67,61,48,30),(2,72,57,42,33),(2,70,55,50,32),(2,75,72,48,23),
       (2,71,64,47,27),(2,70,53,43,39),(2,71,54,47,33),(2,68,67,37,34),
       (2,56,50,48,47),(2,75,70,65,17),(2,58,56,52,37),(2,67,66,44,29)])
      (by decide +kernel)
  have b74 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 46584037454501333 ≤ p ∧ p < 47747676549629549 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,75,61,46,28),(2,73,58,39,37),(2,66,63,54,27),(2,59,58,48,37),
       (2,73,59,53,26),(2,72,70,52,22),(2,73,62,56,23),(2,71,52,44,38),
       (2,60,56,50,36),(2,73,56,50,29),(2,70,51,50,35),(2,71,57,46,31),
       (2,68,53,45,39),(2,71,60,53,26),(2,75,74,37,29),(2,65,62,49,31),
       (2,74,49,48,36),(2,74,62,51,24),(2,74,56,40,35),(2,74,60,43,29),
       (2,73,64,50,24),(2,67,63,46,30),(2,71,56,45,32),(2,55,52,50,48),
       (2,70,65,50,25),(2,68,62,40,33),(2,72,51,49,35),(2,67,64,54,25),
       (2,75,52,47,33),(2,70,64,53,24),(2,73,54,41,39),(2,73,54,52,31),
       (2,74,66,44,26),(2,69,53,44,39),(2,67,55,47,37),(2,66,65,60,22),
       (2,70,50,48,38),(2,63,58,51,32),(2,64,53,45,42),(2,74,56,44,31),
       (2,61,56,51,34),(2,69,66,50,26),(2,69,64,50,27),(2,69,48,45,40),
       (2,72,65,49,25),(2,75,71,65,17),(2,70,51,44,39),(2,70,58,40,35),
       (2,64,60,48,32),(2,62,47,46,45),(2,64,53,52,39),(2,75,74,47,22),
       (2,65,53,46,40),(2,68,52,51,35),(2,71,54,44,37),(2,74,66,47,24),
       (2,74,64,36,35),(2,73,54,43,36),(2,75,61,38,35),(2,74,62,47,28),
       (2,65,57,47,34),(2,62,57,44,39),(2,73,66,39,32),(2,75,73,58,19)])
      (by decide +kernel)
  have b75 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 47747676549629549 ≤ p ∧ p < 49259540849429333 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,74,68,41,27),(2,55,53,50,48),(2,69,63,58,22),(2,67,64,53,27),
       (2,73,63,46,28),(2,72,71,52,23),(2,71,56,53,29),(2,69,54,49,35),
       (2,73,61,51,25),(2,75,68,53,22),(2,69,53,47,38),(2,60,57,55,32),
       (2,65,55,47,39),(2,55,52,51,47),(2,72,54,47,33),(2,69,68,39,32),
       (2,68,62,39,38),(2,68,62,53,28),(2,58,51,48,43),(2,72,66,45,27),
       (2,68,63,59,23),(2,69,63,44,30),(2,68,58,42,34),(2,74,65,47,25),
       (2,69,67,49,25),(2,60,56,52,34),(2,60,58,43,39),(2,70,68,44,25),
       (2,72,69,58,20),(2,69,63,46,29),(2,61,58,48,35),(2,64,57,49,35),
       (2,70,64,51,26),(2,60,59,48,35),(2,73,69,36,32),(2,73,64,37,36),
       (2,73,72,39,29),(2,56,53,47,46),(2,61,56,49,38),(2,62,61,58,25),
       (2,71,50,49,38),(2,69,62,46,30),(2,74,61,49,27),(2,63,55,51,38),
       (2,71,55,45,35),(2,67,59,46,32),(2,62,48,46,44),(2,74,62,57,23),
       (2,70,62,59,23),(2,70,53,49,37),(2,73,63,38,35),(2,73,55,43,35),
       (2,63,58,46,35),(2,71,52,49,37),(2,74,65,63,20),(2,65,62,56,26),
       (2,59,54,44,43),(2,74,71,51,22),(2,65,62,40,39),(2,65,57,46,37),
       (2,74,51,46,37),(2,73,64,46,28),(2,71,53,48,37),(2,73,45,43,41)])
      (by decide +kernel)
  have b76 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 49259540849429333 ≤ p ∧ p < 50625856032379997 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,57,51,50,45),(2,68,60,55,25),(2,72,67,42,29),(2,73,70,53,22),
       (2,64,61,44,33),(2,68,56,51,31),(2,75,68,38,31),(2,68,50,44,40),
       (2,74,72,41,26),(2,75,74,59,19),(2,69,56,43,34),(2,72,65,50,25),
       (2,61,59,47,36),(2,63,59,54,31),(2,68,54,49,37),(2,70,69,40,30),
       (2,66,57,49,33),(2,67,59,43,33),(2,63,49,47,43),(2,75,47,46,39),
       (2,71,53,51,33),(2,61,56,51,36),(2,68,66,43,30),(2,75,61,49,28),
       (2,66,50,47,41),(2,67,50,47,40),(2,71,51,50,36),(2,68,56,44,33),
       (2,71,64,43,30),(2,74,71,57,20),(2,72,71,38,31),(2,68,55,46,37),
       (2,61,57,46,39),(2,69,58,52,29),(2,64,55,54,34),(2,69,63,52,27),
       (2,61,59,56,29),(2,60,53,50,41),(2,64,61,54,30),(2,68,67,38,34),
       (2,62,61,60,24),(2,73,66,45,27),(2,64,61,59,24),(2,61,57,52,35),
       (2,73,60,41,32),(2,67,61,45,32),(2,61,55,52,39),(2,73,64,56,23),
       (2,71,66,47,27),(2,72,57,55,28),(2,71,67,44,28),(2,75,62,38,36),
       (2,63,56,50,37),(2,72,65,39,33),(2,68,51,49,39),(2,75,54,45,34),
       (2,63,56,51,34),(2,69,50,43,41),(2,71,67,62,21),(2,65,51,47,42),
       (2,72,55,45,35),(2,73,70,42,28),(2,67,62,47,31),(2,60,56,52,36)])
      (by decide +kernel)
  have b77 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 50625856032379997 ≤ p ∧ p < 52012730553642077 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,59,55,48,41),(2,68,65,58,23),(2,57,53,51,43),(2,69,68,42,30),
       (2,69,58,53,29),(2,64,61,55,29),(2,69,66,52,25),(2,75,73,50,22),
       (2,66,63,40,38),(2,73,64,52,24),(2,60,56,48,39),(2,70,58,41,34),
       (2,73,55,50,32),(2,65,59,51,32),(2,75,73,70,15),(2,67,55,47,38),
       (2,60,51,47,43),(2,65,56,50,34),(2,68,49,44,41),(2,69,54,44,39),
       (2,65,50,44,43),(2,75,73,65,17),(2,69,68,37,35),(2,58,56,54,37),
       (2,71,60,46,30),(2,75,47,43,40),(2,65,57,54,32),(2,62,61,48,33),
       (2,75,52,46,37),(2,75,49,48,38),(2,70,53,51,34),(2,67,60,42,36),
       (2,71,55,52,32),(2,75,70,68,16),(2,67,65,60,23),(2,74,66,36,34),
       (2,71,51,46,39),(2,75,66,61,21),(2,75,55,45,33),(2,68,49,44,42),
       (2,69,62,50,29),(2,75,72,37,31),(2,74,73,38,30),(2,62,57,53,34),
       (2,60,56,49,39),(2,70,53,51,35),(2,69,59,48,31),(2,75,59,54,25),
       (2,75,65,49,26),(2,65,63,40,39),(2,75,69,65,19),(2,72,47,43,42),
       (2,74,73,40,27),(2,73,60,58,23),(2,60,57,50,38),(2,71,58,41,34),
       (2,63,59,58,28),(2,75,73,71,15),(2,68,62,54,28),(2,70,51,43,40),
       (2,69,59,51,30),(2,65,56,44,39),(2,56,52,51,44),(2,64,61,57,27)])
      (by decide +kernel)
  have b78 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 52012730553642077 ≤ p ∧ p < 53554481952222509 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,75,66,44,28),(2,72,58,54,28),(2,62,58,50,35),(2,75,64,56,23),
       (2,67,54,48,39),(2,61,56,53,37),(2,68,54,51,35),(2,74,69,54,23),
       (2,67,59,43,34),(2,59,54,46,43),(2,68,63,40,35),(2,67,56,53,32),
       (2,64,61,44,35),(2,72,69,45,26),(2,64,55,54,36),(2,67,58,44,33),
       (2,65,56,52,33),(2,64,61,46,33),(2,75,60,39,36),(2,70,67,46,28),
       (2,63,48,47,45),(2,67,65,41,33),(2,65,61,56,27),(2,68,65,54,25),
       (2,68,67,49,28),(2,61,59,46,38),(2,63,61,60,24),(2,72,71,54,23),
       (2,70,63,40,33),(2,70,50,44,40),(2,71,58,42,35),(2,75,62,50,28),
       (2,69,51,44,40),(2,68,63,44,31),(2,65,63,48,32),(2,65,64,50,31),
       (2,72,54,43,39),(2,67,54,53,36),(2,64,57,50,36),(2,61,60,59,27),
       (2,75,63,51,25),(2,74,71,67,17),(2,68,57,53,31),(2,74,57,45,32),
       (2,63,53,45,43),(2,71,61,40,34),(2,73,64,51,26),(2,70,63,55,24),
       (2,68,61,42,34),(2,57,56,55,38),(2,70,57,49,32),(2,72,62,55,24),
       (2,74,55,44,34),(2,73,57,51,30),(2,61,58,42,41),(2,72,65,39,35),
       (2,73,51,50,36),(2,69,56,45,35),(2,74,61,58,23),(2,70,69,41,30),
       (2,61,60,47,36),(2,74,69,66,19),(2,75,46,44,40),(2,65,60,44,35)])
      (by decide +kernel)
  have b79 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 53554481952222509 ≤ p ∧ p < 55101530956952933 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,63,51,46,43),(2,63,54,47,42),(2,74,52,50,34),(2,71,63,40,33),
       (2,68,60,45,32),(2,71,50,44,40),(2,71,70,60,20),(2,70,69,45,27),
       (2,73,67,47,26),(2,65,63,43,35),(2,70,69,37,34),(2,69,67,39,34),
       (2,75,56,42,37),(2,71,60,55,26),(2,75,54,53,32),(2,57,56,49,42),
       (2,63,62,45,37),(2,73,71,67,18),(2,71,67,56,22),(2,72,71,38,32),
       (2,67,58,43,37),(2,62,58,50,36),(2,65,55,53,38),(2,69,65,39,38),
       (2,56,53,50,47),(2,75,64,49,28),(2,74,63,52,26),(2,70,61,54,28),
       (2,71,69,41,30),(2,75,65,41,31),(2,74,58,55,26),(2,62,61,49,34),
       (2,73,66,38,35),(2,67,66,62,22),(2,69,64,61,23),(2,72,65,53,25),
       (2,72,68,46,26),(2,64,49,47,45),(2,64,59,56,29),(2,74,72,67,17),
       (2,67,54,45,40),(2,70,68,49,25),(2,67,66,45,31),(2,65,48,46,45),
       (2,67,53,47,40),(2,74,71,65,19),(2,63,62,46,35),(2,66,65,57,24),
       (2,75,47,45,40),(2,58,56,55,37),(2,72,47,45,41),(2,72,53,48,38),
       (2,74,62,51,28),(2,59,55,53,40),(2,73,64,50,28),(2,72,68,60,21),
       (2,55,53,52,50),(2,70,63,60,22),(2,65,55,46,40),(2,61,57,51,38),
       (2,73,54,44,38),(2,75,65,42,31),(2,75,72,42,28),(2,75,70,45,24)])
      (by decide +kernel)
  have b80 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 55101530956952933 ≤ p ∧ p < 56669315336560517 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,74,60,52,28),(2,75,65,57,23),(2,73,61,39,38),(2,64,63,44,34),
       (2,67,61,41,38),(2,67,64,55,27),(2,70,69,64,20),(2,68,59,42,38),
       (2,75,74,57,20),(2,68,58,49,32),(2,68,59,57,26),(2,60,56,54,36),
       (2,75,60,54,25),(2,71,69,50,24),(2,74,65,51,25),(2,73,56,41,38),
       (2,74,53,44,39),(2,72,60,50,29),(2,67,66,49,30),(2,73,63,59,22),
       (2,72,59,45,32),(2,74,64,50,27),(2,67,57,50,33),(2,74,69,47,24),
       (2,60,53,46,45),(2,74,68,41,29),(2,75,73,66,18),(2,66,60,45,34),
       (2,73,57,50,31),(2,56,54,49,47),(2,72,61,41,33),(2,75,59,43,32),
       (2,66,56,50,37),(2,75,63,54,24),(2,67,60,49,32),(2,75,68,60,20),
       (2,73,70,34,33),(2,60,59,58,29),(2,74,54,49,34),(2,63,59,56,30),
       (2,73,46,44,42),(2,69,68,66,20),(2,66,59,47,35),(2,74,50,48,39),
       (2,65,55,44,42),(2,57,52,50,48),(2,71,69,64,20),(2,69,56,54,31),
       (2,70,64,47,30),(2,59,55,45,44),(2,74,54,45,38),(2,67,57,45,38),
       (2,68,55,48,38),(2,67,66,40,37),(2,65,60,43,38),(2,75,63,39,37),
       (2,61,58,51,37),(2,71,54,51,35),(2,72,69,45,27),(2,67,57,47,37),
       (2,75,74,34,32),(2,71,51,45,40),(2,65,58,54,32),(2,74,64,41,32)])
      (by decide +kernel)
  have b81 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 56669315336560517 ≤ p ∧ p < 58469229145590437 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,70,58,50,31),(2,69,66,48,29),(2,63,58,42,41),(2,69,65,44,31),
       (2,60,56,55,34),(2,72,58,51,30),(2,60,55,44,43),(2,74,63,58,23),
       (2,68,62,49,31),(2,72,69,62,21),(2,72,69,37,34),(2,63,58,53,33),
       (2,68,65,55,26),(2,72,59,53,29),(2,64,63,51,32),(2,61,60,56,30),
       (2,71,65,43,31),(2,75,62,52,28),(2,66,58,48,34),(2,61,59,47,39),
       (2,66,65,50,31),(2,65,62,45,36),(2,69,47,44,43),(2,71,61,41,35),
       (2,65,58,48,37),(2,70,62,42,34),(2,66,60,47,33),(2,75,52,51,35),
       (2,66,62,44,35),(2,66,65,56,26),(2,67,56,51,33),(2,66,52,51,40),
       (2,73,70,55,23),(2,68,67,51,27),(2,70,49,46,41),(2,71,64,60,22),
       (2,72,70,46,25),(2,69,54,53,36),(2,69,63,47,31),(2,72,63,60,22),
       (2,70,67,66,21),(2,62,55,51,40),(2,70,54,51,36),(2,59,52,48,47),
       (3,75,72,67,18),(2,60,57,51,39),(2,59,55,52,41),(2,60,53,50,43),
       (2,62,61,44,39),(2,74,69,46,25),(2,66,64,51,31),(2,74,72,40,29),
       (2,72,69,38,33),(2,75,73,37,32),(2,69,57,49,33),(2,75,74,42,27),
       (2,65,49,48,45),(2,75,74,57,21),(2,75,57,40,39),(2,69,63,45,32),
       (2,68,63,55,28),(2,71,63,42,33),(2,66,48,47,45),(2,72,66,39,37)])
      (by decide +kernel)
  have b82 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 58469229145590437 ≤ p ∧ p < 59935288189580549 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,70,69,38,35),(2,71,62,42,34),(2,68,67,47,29),(2,65,55,54,38),
       (2,75,58,42,35),(2,68,56,48,35),(2,67,48,47,43),(2,73,67,38,35),
       (2,65,58,46,38),(2,65,54,48,42),(2,65,59,50,35),(2,73,53,51,36),
       (2,67,63,54,29),(2,71,67,45,29),(2,72,67,38,36),(2,74,63,43,31),
       (2,71,67,66,21),(2,72,57,42,39),(2,66,62,55,30),(2,71,60,56,24),
       (2,56,53,51,48),(2,71,63,54,28),(2,74,58,55,27),(2,74,51,50,38),
       (2,71,63,40,36),(2,67,57,50,35),(2,70,68,48,27),(2,74,66,39,34),
       (2,69,68,45,29),(2,60,55,53,40),(2,72,56,46,33),(2,73,72,34,33),
       (2,59,55,54,40),(2,69,52,45,42),(2,63,61,57,29),(2,71,49,46,42),
       (2,67,66,64,23),(2,68,56,41,40),(2,65,62,47,35),(2,74,65,39,37),
       (2,61,57,47,40),(2,68,50,48,41),(2,67,59,54,31),(2,74,73,44,24),
       (2,73,58,57,24),(2,71,56,44,36),(2,71,59,41,38),(2,73,57,45,33),
       (2,64,61,42,40),(2,73,61,40,36),(2,73,62,42,33),(2,68,67,55,24),
       (2,74,61,50,29),(2,75,53,49,38),(2,71,61,41,36),(2,68,62,40,39),
       (2,63,61,50,34),(2,74,55,48,35),(2,74,58,53,29),(2,62,60,51,35),
       (2,68,66,42,33),(2,68,55,50,38),(2,73,68,49,25),(2,70,63,41,35)])
      (by decide +kernel)
  have b83 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 59935288189580549 ≤ p ∧ p < 61573556181599117 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,64,62,45,38),(2,57,54,52,44),(2,62,53,48,44),(2,63,62,48,36),
       (2,69,58,57,27),(2,69,66,50,29),(2,65,53,45,44),(2,70,50,46,41),
       (2,70,62,42,36),(2,70,58,45,33),(2,71,68,48,27),(2,65,60,49,34),
       (2,72,65,46,30),(2,65,61,59,27),(2,70,65,50,29),(2,64,58,46,39),
       (2,73,54,51,34),(2,66,62,46,34),(2,67,62,43,37),(2,67,60,45,35),
       (2,67,61,44,34),(2,67,61,57,27),(2,74,65,45,30),(2,73,57,52,31),
       (2,68,57,44,38),(2,75,62,44,31),(2,60,57,48,40),(2,75,73,59,20),
       (2,72,62,42,35),(2,70,50,46,42),(2,75,57,43,35),(2,73,72,60,20),
       (2,69,65,42,34),(2,73,63,40,35),(2,73,57,56,27),(2,72,54,51,36),
       (2,70,65,49,30),(2,68,64,51,30),(2,57,54,53,44),(2,75,58,42,36),
       (2,62,57,52,39),(2,73,65,52,27),(2,68,61,43,34),(2,70,49,48,42),
       (2,73,55,48,37),(2,70,67,51,27),(2,63,53,47,45),(2,75,59,53,29),
       (2,61,56,46,41),(2,65,55,50,40),(2,74,61,40,37),(2,72,69,64,21),
       (2,63,58,54,33),(2,71,65,48,30),(2,74,54,42,41),(2,66,62,49,33),
       (2,71,62,51,30),(2,75,49,44,41),(2,69,47,45,44),(2,62,56,54,38),
       (2,68,61,43,35),(2,59,57,49,41),(2,64,58,53,34),(2,67,66,42,37)])
      (by decide +kernel)
  have b84 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 61573556181599117 ≤ p ∧ p < 63706196273711477 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,72,69,38,35),(2,62,50,49,48),(2,64,63,61,25),(2,74,64,48,29),
       (2,72,57,47,33),(2,74,71,48,24),(2,71,62,57,24),(2,68,63,43,33),
       (2,75,62,42,33),(2,72,69,43,29),(2,71,57,54,31),(2,60,56,47,41),
       (2,73,63,41,33),(2,74,66,42,32),(2,72,70,69,19),(2,64,51,48,45),
       (2,58,55,48,44),(2,57,53,52,48),(2,74,62,40,37),(2,67,51,50,42),
       (2,65,63,47,35),(2,68,67,60,23),(2,59,51,50,49),(2,69,51,50,40),
       (2,73,67,43,30),(2,58,56,52,40),(2,74,73,58,21),(2,75,67,53,24),
       (2,73,58,40,39),(2,65,53,52,42),(2,75,67,48,28),(2,75,54,50,37),
       (2,73,68,50,25),(2,68,67,40,35),(2,75,74,40,29),(2,68,63,56,26),
       (2,73,63,42,33),(2,64,62,50,35),(2,71,66,40,34),(2,70,64,44,32),
       (2,75,70,60,21),(2,73,57,45,35),(2,73,60,55,27),(2,75,54,51,35),
       (2,66,57,53,36),(2,65,60,50,34),(2,70,69,66,21),(2,60,59,56,32),
       (2,65,55,49,41),(2,64,63,62,26),(2,59,57,44,43),(2,68,60,55,29),
       (2,66,58,53,33),(2,65,59,52,34),(2,64,58,52,36),(2,74,72,42,29),
       (2,66,62,46,36),(2,72,70,51,24),(2,71,53,44,41),(2,57,56,47,44),
       (2,67,57,46,39),(2,70,68,53,26),(2,72,47,45,43),(2,68,57,49,37)])
      (by decide +kernel)
  have b85 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 63706196273711477 ≤ p ∧ p < 64977230240334437 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,68,59,46,34),(2,60,59,54,36),(2,69,65,42,36),(2,65,52,47,44),
       (2,66,60,56,29),(2,66,61,41,40),(2,73,61,55,28),(2,75,70,44,27),
       (2,73,59,57,25),(2,65,51,48,44),(2,75,64,47,30),(2,74,70,37,35),
       (2,73,67,50,28),(2,69,48,47,43),(2,69,67,62,22),(2,71,60,41,38),
       (2,75,70,36,34),(2,70,68,39,36),(2,64,60,50,37),(2,75,61,42,34),
       (2,71,62,56,25),(2,71,70,57,23),(2,63,56,55,37),(2,74,56,47,33),
       (2,65,63,59,27),(2,67,65,43,34),(2,73,57,47,33),(2,66,65,45,35),
       (2,65,60,44,39),(2,74,59,50,31),(2,74,63,49,30),(2,73,69,43,29),
       (2,59,54,49,47),(2,74,68,38,34),(2,74,52,43,41),(2,68,62,52,31),
       (2,74,57,46,33),(2,71,63,51,30),(2,74,67,52,25),(2,75,54,49,38),
       (2,62,58,54,36),(2,71,50,48,41),(2,75,58,40,39),(2,73,69,52,24),
       (2,72,70,47,28),(2,74,59,40,39),(2,63,52,51,43),(2,64,63,48,36),
       (2,75,59,53,30),(2,65,59,53,35),(2,63,61,52,34),(2,63,61,46,39),
       (2,69,60,53,31),(2,65,59,51,37),(2,72,64,41,35),(2,74,71,42,30),
       (2,74,48,47,41),(2,72,60,47,32),(2,58,53,51,47),(2,74,62,47,31),
       (2,66,62,45,38),(2,61,56,55,38),(2,68,63,49,32),(2,71,69,50,28)])
      (by decide +kernel)
  have b86 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 64977230240334437 ≤ p ∧ p < 67177300655255213 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,74,61,55,27),(2,71,56,42,40),(2,70,61,43,34),(2,63,61,52,35),
       (2,67,64,56,28),(2,67,55,53,39),(2,60,59,55,34),(2,74,70,68,19),
       (2,72,58,43,36),(2,66,64,46,34),(2,67,64,43,37),(2,69,59,53,32),
       (2,66,56,52,38),(2,73,66,53,28),(2,73,70,46,27),(2,68,54,48,40),
       (2,73,51,45,41),(2,73,63,41,35),(2,75,54,47,39),(2,63,53,51,43),
       (2,63,51,49,47),(2,65,60,50,36),(2,68,53,48,42),(2,69,59,47,35),
       (2,73,59,51,31),(2,75,60,41,37),(2,70,56,50,35),(2,75,59,57,25),
       (2,61,53,51,45),(2,70,61,58,24),(2,75,66,40,33),(2,74,62,56,24),
       (2,73,62,57,24),(2,74,68,53,24),(2,68,62,45,34),(2,72,71,39,33),
       (2,74,71,68,19),(2,68,66,57,24),(2,68,62,57,28),(2,66,56,54,37),
       (2,67,50,47,45),(2,70,48,45,44),(2,67,52,51,41),(2,65,55,50,42),
       (2,72,71,41,31),(2,73,61,46,32),(2,62,52,49,48),(2,68,59,46,36),
       (2,68,60,55,30),(2,74,72,63,20),(2,65,61,55,32),(2,74,72,44,28),
       (2,74,59,49,32),(2,75,56,48,33),(2,68,56,46,39),(2,70,57,48,37),
       (2,74,54,48,39),(2,69,56,48,38),(2,73,68,39,34),(2,72,67,55,24),
       (2,61,59,44,42),(2,71,67,60,22),(2,71,50,44,43),(2,58,56,52,41)])
      (by decide +kernel)
  have b87 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 67177300655255213 ≤ p ∧ p < 68780395772090957 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,65,64,55,31),(2,71,56,49,36),(2,67,65,43,36),(2,71,59,55,30),
       (2,68,56,52,35),(2,69,68,60,22),(2,67,59,56,30),(2,69,68,47,30),
       (2,74,65,41,33),(2,74,68,38,36),(2,75,64,54,28),(2,72,55,52,37),
       (2,72,61,48,32),(2,72,68,39,36),(2,64,62,52,34),(2,67,51,48,43),
       (2,70,61,52,31),(2,74,67,58,22),(2,68,61,59,26),(2,75,61,49,31),
       (2,71,63,50,31),(2,73,70,39,33),(2,64,58,43,42),(2,75,56,49,33),
       (2,67,64,58,26),(2,64,54,47,45),(2,74,56,47,35),(2,66,62,50,35),
       (2,75,57,45,36),(2,64,55,51,42),(2,71,70,52,26),(2,71,66,41,35),
       (2,73,69,43,30),(2,75,51,47,40),(2,69,61,51,32),(2,72,57,44,38),
       (2,72,51,47,41),(2,72,65,47,31),(2,65,63,49,37),(2,60,59,53,39),
       (2,73,64,42,35),(2,62,61,45,40),(2,70,61,43,36),(2,69,58,45,38),
       (2,71,59,44,36),(2,71,70,53,25),(2,69,64,51,31),(2,61,55,48,44),
       (2,64,52,49,46),(2,66,50,49,46),(2,72,61,49,32),(2,67,51,49,43),
       (2,73,71,47,28),(2,64,63,57,30),(2,62,61,43,41),(2,73,68,52,26),
       (2,72,70,39,34),(2,69,48,47,45),(2,63,56,48,41),(2,70,67,42,33),
       (2,70,68,54,26),(2,70,58,47,35),(2,73,60,54,29),(2,73,70,42,31)])
      (by decide +kernel)
  have b88 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 68780395772090957 ≤ p ∧ p < 71467002205796789 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,67,65,45,34),(2,72,64,57,24),(2,69,60,45,36),(2,70,56,53,33),
       (2,75,65,43,32),(2,70,55,52,38),(2,69,67,64,22),(2,71,70,53,26),
       (2,66,56,44,42),(2,69,56,47,39),(2,74,63,55,27),(2,71,67,41,33),
       (2,73,50,48,41),(2,75,66,47,30),(2,72,67,60,22),(2,72,52,46,42),
       (2,63,59,57,32),(2,75,65,54,27),(2,70,67,54,28),(2,70,60,46,33),
       (2,67,62,49,34),(2,75,58,41,39),(2,73,72,51,24),(2,74,73,71,18),
       (2,68,66,56,26),(2,65,59,54,35),(2,75,57,47,34),(2,58,54,51,47),
       (2,71,56,42,41),(2,66,63,48,36),(2,75,70,39,33),(2,74,66,45,31),
       (2,74,53,47,40),(2,74,59,42,39),(2,73,54,52,38),(2,70,58,46,37),
       (2,74,62,53,30),(2,75,67,47,29),(2,74,64,45,32),(2,74,67,54,25),
       (2,64,59,54,37),(2,74,62,47,32),(2,73,51,47,41),(2,64,57,47,42),
       (2,75,74,47,25),(2,74,71,70,19),(2,66,53,49,44),(2,69,58,50,34),
       (2,63,58,52,39),(2,69,64,56,28),(2,65,64,56,30),(2,72,59,45,37),
       (2,68,52,46,43),(2,69,62,46,34),(2,65,63,50,37),(2,62,60,57,32),
       (2,59,58,50,41),(2,65,63,51,34),(2,75,60,41,38),(2,60,57,56,36),
       (2,70,58,43,39),(2,75,68,53,25),(2,75,67,40,33),(2,64,59,46,40)])
      (by decide +kernel)
  have b89 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 71467002205796789 ≤ p ∧ p < 73167568598244677 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,69,67,41,37),(2,72,68,54,25),(2,73,65,52,29),(2,72,58,53,32),
       (2,65,62,59,29),(2,71,66,65,23),(2,60,58,56,33),(2,73,54,53,38),
       (2,73,65,55,27),(2,71,60,58,26),(2,74,61,57,26),(2,74,73,72,18),
       (2,64,52,49,48),(2,66,50,49,48),(2,68,60,46,36),(2,66,52,51,43),
       (2,75,74,44,28),(2,71,48,46,45),(2,75,63,57,24),(2,58,56,50,43),
       (2,65,64,61,28),(2,75,74,37,34),(2,72,52,48,41),(2,71,66,57,24),
       (2,70,58,55,31),(2,61,59,58,32),(2,74,64,41,37),(2,75,70,49,27),
       (2,67,60,46,38),(2,61,57,56,37),(2,69,66,57,26),(2,59,55,52,45),
       (2,65,63,48,38),(2,72,56,42,41),(2,71,64,49,32),(2,75,59,57,27),
       (2,62,60,44,41),(2,64,59,44,41),(2,75,74,37,35),(2,74,72,38,35),
       (2,73,54,46,40),(2,73,66,46,31),(2,74,66,40,37),(2,73,67,60,23),
       (2,69,63,55,30),(2,72,57,45,39),(2,75,68,39,36),(2,68,55,46,42),
       (2,62,58,47,42),(2,65,60,53,36),(2,67,55,51,40),(2,67,59,51,36),
       (2,65,58,57,32),(2,74,69,42,32),(2,71,68,61,22),(2,70,56,53,35),
       (2,71,64,43,35),(2,75,65,64,22),(2,66,61,58,29),(2,75,52,49,40),
       (2,72,67,54,28),(2,66,52,48,46),(2,74,72,70,19),(2,73,58,52,32)])
      (by decide +kernel)
  have b90 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 73167568598244677 ≤ p ∧ p < 75151066533218309 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,65,64,62,28),(2,69,64,58,25),(2,72,67,40,36),(2,57,56,51,44),
       (2,65,64,51,34),(2,62,59,58,32),(2,70,68,50,29),(2,72,51,45,43),
       (2,66,61,53,34),(2,64,59,44,42),(2,64,61,51,38),(2,67,63,45,38),
       (2,65,53,49,47),(2,73,66,42,34),(2,72,70,58,23),(2,58,55,50,48),
       (2,66,51,49,47),(2,70,66,56,25),(2,72,66,48,31),(2,66,54,47,45),
       (2,68,54,44,43),(2,71,57,48,38),(2,75,64,42,36),(2,62,61,47,40),
       (2,73,56,44,39),(2,58,56,54,41),(2,71,59,49,34),(2,68,60,47,37),
       (2,68,58,50,37),(2,72,64,48,32),(2,69,66,51,31),(2,64,62,54,34),
       (2,72,65,47,32),(2,73,64,43,33),(2,62,61,45,42),(2,67,51,47,46),
       (2,72,58,46,37),(2,70,64,50,32),(2,74,70,66,21),(2,69,68,42,35),
       (2,70,65,51,31),(2,63,56,53,40),(2,73,61,56,27),(2,66,53,48,46),
       (2,61,57,51,42),(2,70,63,57,28),(2,71,60,48,33),(2,75,67,47,30),
       (2,74,72,48,28),(2,65,62,57,31),(2,72,62,57,28),(2,71,52,50,42),
       (2,67,60,50,37),(2,74,55,54,34),(2,60,54,51,46),(2,70,67,41,36),
       (2,72,71,58,23),(2,71,66,56,25),(2,60,57,52,41),(2,75,61,58,24),
       (2,72,56,52,34),(2,68,56,43,42),(2,64,56,52,40),(2,62,60,48,40)])
      (by decide +kernel)
  have b91 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 75151066533218309 ≤ p ∧ p < 77444483496328493 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,66,59,52,38),(2,74,55,51,38),(2,69,65,57,28),(2,67,64,41,40),
       (2,75,63,50,31),(2,75,60,59,24),(2,71,62,61,24),(2,69,62,50,33),
       (2,59,58,57,37),(2,69,67,66,23),(2,75,69,45,30),(2,74,48,47,43),
       (2,71,61,54,31),(2,74,66,64,22),(2,68,51,47,45),(2,60,55,51,44),
       (2,72,67,41,35),(2,74,54,45,41),(2,62,59,55,38),(2,69,50,49,44),
       (2,72,48,47,44),(2,74,54,47,40),(2,68,50,47,46),(2,73,67,54,28),
       (2,61,56,53,42),(2,72,60,44,36),(2,67,64,42,40),(2,74,55,50,39),
       (2,65,59,45,42),(2,73,68,46,30),(2,70,54,49,41),(2,74,62,54,30),
       (2,70,63,47,33),(2,67,66,46,34),(2,71,55,48,40),(2,73,63,43,35),
       (2,71,59,57,29),(2,73,70,58,23),(2,73,60,58,25),(2,72,56,53,34),
       (2,66,56,48,41),(2,75,52,50,40),(2,67,53,49,44),(2,68,55,48,42),
       (2,68,60,50,34),(2,73,50,46,43),(2,75,61,52,31),(2,65,51,50,49),
       (2,69,55,54,39),(2,75,73,39,33),(2,75,59,48,33),(2,69,59,48,38),
       (2,69,68,65,22),(2,70,66,49,32),(2,69,57,43,41),(2,74,66,55,27),
       (2,74,67,49,30),(2,75,73,41,31),(2,71,55,54,38),(2,70,59,44,39),
       (2,63,55,48,46),(2,75,61,43,36),(2,62,56,46,45),(2,75,74,56,22)])
      (by decide +kernel)
  have b92 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 77444483496328493 ≤ p ∧ p < 79709085501347789 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,68,63,58,28),(2,72,50,48,43),(2,69,68,65,23),(2,70,61,60,26),
       (2,71,63,47,33),(2,72,71,54,25),(2,61,56,47,44),(2,67,61,52,34),
       (2,75,57,46,38),(2,60,55,50,47),(2,75,74,64,21),(2,66,58,45,41),
       (2,72,69,41,33),(2,75,60,44,34),(2,74,72,45,29),(2,73,58,43,39),
       (2,73,57,51,35),(2,73,59,48,34),(2,70,69,51,29),(2,64,63,45,40),
       (2,74,67,40,37),(2,72,64,56,27),(2,71,70,61,23),(2,74,63,51,31),
       (2,64,58,47,42),(2,71,60,48,34),(2,74,55,54,36),(2,75,62,43,36),
       (2,65,63,53,37),(2,59,58,53,41),(2,71,53,46,43),(2,74,69,48,29),
       (2,75,52,48,42),(2,67,65,64,24),(2,73,63,41,39),(2,68,63,44,38),
       (2,68,55,44,43),(2,72,59,57,29),(2,66,64,52,34),(2,74,57,42,41),
       (2,71,55,46,42),(2,71,60,50,33),(2,74,58,48,34),(2,73,58,55,31),
       (2,75,66,65,22),(2,73,58,56,29),(2,75,54,48,40),(2,73,62,59,25),
       (2,69,65,52,32),(2,73,70,54,25),(2,72,68,40,37),(2,67,55,47,43),
       (2,70,59,50,36),(2,66,64,52,35),(2,66,65,51,34),(2,69,62,50,34),
       (2,66,59,44,42),(2,74,68,47,30),(2,68,58,50,38),(2,71,70,50,29),
       (2,75,72,52,26),(2,68,56,45,41),(2,75,66,42,36),(2,70,68,55,27)])
      (by decide +kernel)
  have b93 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 79709085501347789 ≤ p ∧ p < 81966234084689453 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,68,64,60,26),(2,75,66,51,30),(2,63,56,48,43),(2,71,69,41,35),
       (2,63,60,54,38),(2,71,70,55,26),(2,75,60,58,26),(2,69,51,49,45),
       (2,72,56,53,36),(2,74,49,46,44),(2,71,66,45,33),(2,75,74,66,20),
       (2,74,68,60,23),(2,68,62,56,30),(2,72,71,49,29),(2,74,72,67,20),
       (2,69,67,44,33),(2,67,66,48,34),(2,66,62,54,34),(2,73,66,43,33),
       (2,61,56,48,45),(2,65,61,46,40),(2,62,59,50,42),(2,74,58,45,38),
       (2,66,65,48,38),(2,75,55,46,40),(2,63,62,53,39),(2,71,59,53,33),
       (2,69,63,42,40),(2,70,52,49,43),(2,72,64,45,35),(2,71,59,50,36),
       (2,73,53,50,41),(2,68,64,44,38),(2,59,58,47,44),(2,67,61,56,31),
       (2,75,58,47,36),(2,75,56,52,35),(2,74,60,44,37),(2,63,58,45,43),
       (2,70,49,48,47),(2,65,58,50,40),(2,73,56,54,33),(2,75,67,41,35),
       (2,75,65,57,25),(2,60,57,48,45),(2,73,63,57,28),(2,57,56,52,47),
       (2,64,62,52,39),(2,65,62,60,30),(2,68,64,55,31),(2,74,61,44,36),
       (2,64,60,55,37),(2,69,62,52,33),(2,68,64,56,29),(2,66,56,50,42),
       (2,70,64,53,32),(2,75,60,44,36),(2,68,65,58,27),(2,74,59,55,31),
       (2,72,60,59,28),(2,73,71,53,27),(2,74,68,41,33),(2,61,57,48,44)])
      (by decide +kernel)
  have b94 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 81966234084689453 ≤ p ∧ p < 84791881951901717 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,66,61,56,32),(2,66,62,43,42),(2,64,59,49,41),(2,69,60,51,35),
       (2,65,59,47,42),(2,64,60,49,40),(2,72,70,50,29),(2,75,64,45,33),
       (2,73,71,48,29),(2,69,64,45,38),(2,75,62,47,33),(2,69,62,47,38),
       (2,70,61,51,33),(2,74,65,49,32),(2,68,67,53,31),(2,67,66,42,40),
       (2,73,61,47,34),(2,67,59,54,37),(2,63,59,56,35),(2,72,60,45,38),
       (2,72,60,47,37),(2,70,61,49,37),(2,74,62,44,36),(2,57,56,54,45),
       (2,72,70,43,32),(2,67,62,48,39),(2,62,54,52,48),(2,72,69,42,34),
       (2,74,63,57,27),(2,74,69,48,30),(2,72,68,64,23),(2,73,65,59,24),
       (2,75,67,44,32),(2,61,54,53,48),(2,69,67,43,37),(2,60,58,52,41),
       (2,66,65,63,28),(2,72,59,42,41),(2,73,72,52,27),(2,72,62,59,27),
       (2,63,58,57,35),(2,60,54,51,50),(2,74,69,55,26),(2,71,56,54,36),
       (2,75,71,54,25),(2,65,62,44,42),(2,73,58,45,39),(2,67,63,58,29),
       (2,70,59,53,35),(2,59,58,48,45),(2,75,66,50,31),(2,74,68,40,36),
       (2,68,65,49,35),(2,71,69,42,36),(2,71,69,51,30),(2,72,62,47,36),
       (2,62,60,44,43),(2,62,54,53,48),(2,68,60,53,34),(2,74,62,46,35),
       (2,69,67,57,27),(2,65,63,54,37),(2,62,61,51,40),(2,67,58,45,42)])
      (by decide +kernel)
  have b95 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 84791881951901717 ≤ p ∧ p < 87823684288794197 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,75,61,53,32),(2,67,55,47,45),(2,73,66,43,35),(2,69,58,45,40),
       (2,63,55,53,44),(2,67,64,52,34),(2,73,71,61,22),(2,67,54,51,43),
       (2,65,61,55,37),(2,73,61,59,27),(2,73,56,54,34),(2,68,59,50,39),
       (2,69,63,61,27),(2,63,62,59,32),(2,75,73,58,22),(2,67,65,51,35),
       (2,66,55,48,46),(2,72,61,48,37),(2,73,72,49,29),(2,69,60,59,29),
       (2,75,54,48,42),(2,70,59,48,39),(2,70,67,41,39),(2,67,64,53,34),
       (2,73,67,43,33),(2,66,64,54,34),(2,70,58,57,31),(2,75,73,44,30),
       (2,70,61,51,34),(2,70,66,45,36),(2,70,58,53,37),(2,67,58,53,39),
       (2,73,59,50,36),(2,72,65,44,36),(2,65,62,54,38),(2,62,61,60,32),
       (2,74,71,60,23),(2,67,58,55,36),(2,75,64,45,35),(2,72,66,45,34),
       (2,70,68,54,29),(2,63,59,46,43),(2,69,67,55,30),(2,74,65,53,31),
       (2,72,61,49,37),(2,74,64,58,26),(2,75,70,68,21),(2,66,63,56,32),
       (2,60,58,47,44),(2,70,55,53,40),(2,70,59,53,36),(2,75,53,46,43),
       (2,73,64,61,24),(2,64,62,60,31),(2,72,66,45,35),(2,65,60,47,41),
       (2,73,64,45,36),(2,67,66,64,25),(2,67,66,61,27),(2,67,56,52,40),
       (2,73,66,41,39),(2,70,67,53,31),(2,66,59,48,41),(2,66,58,57,33)])
      (by decide +kernel)
  have b96 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 87823684288794197 ≤ p ∧ p < 90932284124734733 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,75,65,43,37),(2,75,70,55,25),(2,66,64,50,39),(2,68,51,49,48),
       (2,75,63,61,24),(2,73,54,50,42),(2,73,51,47,45),(2,62,56,55,41),
       (2,73,62,55,31),(2,69,68,41,39),(2,68,60,53,36),(2,67,55,49,44),
       (2,68,58,57,32),(2,63,54,53,48),(2,73,64,62,24),(2,72,57,53,38),
       (2,75,54,44,43),(2,73,70,63,22),(2,71,70,42,37),(2,68,67,54,31),
       (2,72,52,50,43),(2,72,67,58,24),(2,67,64,52,36),(2,72,60,47,38),
       (2,65,60,59,32),(2,61,59,47,44),(2,74,50,49,44),(2,65,64,44,41),
       (2,72,64,58,28),(2,72,64,63,24),(2,73,60,49,36),(2,71,62,55,32),
       (2,61,60,57,37),(2,69,64,50,36),(2,72,71,47,31),(2,68,57,56,33),
       (2,75,67,56,25),(2,73,56,54,36),(2,75,70,54,27),(2,74,69,45,32),
       (2,74,68,55,28),(2,72,64,59,27),(2,59,55,52,51),(2,73,53,49,43),
       (2,72,59,54,33),(2,75,71,62,23),(2,65,58,56,36),(2,71,54,49,43),
       (2,73,69,42,36),(2,69,56,55,38),(2,69,62,48,39),(2,67,53,50,49),
       (2,73,63,60,26),(2,72,64,43,39),(2,66,58,45,43),(2,73,57,52,38),
       (2,75,62,44,38),(2,75,70,40,37),(2,68,62,57,31),(2,72,70,40,38),
       (2,75,63,47,34),(2,74,67,57,25),(2,74,71,54,28),(2,71,67,57,28)])
      (by decide +kernel)
  have b97 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 90932284124734733 ≤ p ∧ p < 94427062723092917 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,73,66,45,35),(2,72,61,55,32),(2,67,54,51,45),(2,65,63,49,40),
       (2,75,64,52,32),(2,75,62,56,29),(2,68,65,53,33),(2,68,60,45,40),
       (2,73,63,43,39),(2,75,53,52,42),(2,71,55,45,44),(2,68,57,48,42),
       (2,75,65,51,32),(2,72,70,42,37),(2,61,56,50,47),(2,75,74,40,33),
       (2,75,53,48,43),(2,64,63,47,42),(2,68,57,49,41),(2,74,60,49,37),
       (2,70,53,50,45),(2,68,61,44,40),(2,66,63,45,42),(2,71,54,47,44),
       (2,69,59,44,41),(2,60,59,49,44),(2,74,63,61,25),(2,70,55,52,41),
       (2,72,56,55,36),(2,62,55,54,46),(2,75,65,60,24),(2,69,54,51,43),
       (2,68,59,52,39),(2,75,69,48,31),(2,64,56,50,45),(2,67,62,55,35),
       (2,68,64,47,39),(2,75,59,52,35),(2,65,62,48,42),(2,74,62,50,34),
       (2,69,67,58,27),(2,75,69,65,23),(2,72,65,49,34),(2,71,64,56,30),
       (2,61,56,53,45),(2,71,53,50,45),(2,74,65,62,24),(2,74,73,40,35),
       (2,68,64,59,29),(2,74,68,46,32),(2,62,60,52,42),(2,71,68,59,24),
       (2,74,67,51,31),(2,67,63,56,32),(2,74,72,40,36),(2,64,56,52,43),
       (2,69,67,48,34),(2,69,54,48,46),(2,75,72,49,30),(2,73,72,63,23),
       (2,69,61,50,39),(2,70,67,62,24),(2,68,67,44,38),(2,68,58,54,38)])
      (by decide +kernel)
  have b98 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 94427062723092917 ≤ p ∧ p < 97495138684368389 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,73,64,47,36),(2,70,69,56,27),(2,66,55,53,44),(2,65,63,58,32),
       (2,66,63,55,36),(2,73,66,61,24),(2,75,65,46,34),(2,68,65,52,34),
       (2,70,64,50,37),(2,73,66,45,36),(2,68,66,61,28),(2,67,64,55,33),
       (2,70,52,51,44),(2,66,65,57,32),(2,74,66,51,32),(2,67,63,54,36),
       (2,71,65,49,36),(2,75,51,49,44),(2,70,62,52,37),(2,75,55,44,43),
       (2,74,64,48,34),(2,75,64,60,25),(2,72,59,45,40),(2,66,65,46,40),
       (2,73,61,51,35),(2,71,65,50,35),(2,74,65,47,34),(2,65,57,47,46),
       (2,62,57,52,44),(2,75,73,68,21),(2,59,56,52,49),(2,64,56,53,43),
       (2,74,56,44,42),(2,69,62,61,29),(2,75,63,56,29),(2,73,71,53,29),
       (2,69,62,55,33),(2,74,60,55,32),(2,74,68,50,31),(2,74,60,50,37),
       (2,73,71,40,38),(2,62,58,51,43),(2,74,64,49,34),(2,64,61,56,37),
       (2,70,67,47,35),(2,66,65,58,31),(2,74,64,41,40),(2,74,66,44,36),
       (2,71,53,49,47),(2,72,64,56,30),(2,72,66,60,26),(2,65,63,48,41),
       (2,63,62,57,36),(2,72,62,47,39),(2,67,62,55,36),(2,64,55,52,49),
       (2,66,57,48,44),(2,59,56,53,49),(2,74,57,45,41),(2,70,60,54,35),
       (2,69,53,50,48),(2,73,72,52,29),(2,73,55,46,43),(2,70,66,51,33)])
      (by decide +kernel)
  have b99 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 97495138684368389 ≤ p ∧ p < 100782638618067389 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,65,61,50,42),(2,72,70,54,29),(2,61,58,49,46),(2,63,57,51,45),
       (2,75,50,49,47),(2,73,69,48,32),(2,60,58,55,41),(2,71,65,61,27),
       (2,73,64,48,37),(2,73,60,58,29),(2,72,53,52,43),(2,72,65,50,34),
       (2,60,59,49,46),(2,73,63,45,39),(2,73,65,47,37),(2,74,56,48,40),
       (2,72,66,47,36),(2,59,55,54,51),(2,75,67,43,36),(2,60,58,49,47),
       (2,73,65,42,40),(2,75,67,42,39),(2,75,54,52,42),(2,66,61,51,40),
       (2,74,65,59,27),(2,72,70,57,26),(2,72,55,53,41),(2,72,59,54,36),
       (2,70,69,59,25),(2,70,51,50,49),(2,74,72,44,32),(2,70,54,50,45),
       (2,71,60,54,35),(2,74,71,51,30),(2,69,63,51,38),(2,71,66,51,33),
       (2,72,58,46,40),(2,72,60,58,30),(2,70,67,59,27),(2,61,59,48,47),
       (2,73,70,66,23),(2,62,57,50,49),(2,70,53,52,45),(2,64,63,60,32),
       (2,67,64,55,34),(2,73,67,47,33),(2,69,63,43,41),(2,74,65,47,36),
       (2,63,58,57,39),(2,63,59,54,42),(2,66,55,53,46),(2,75,65,61,26),
       (2,64,56,50,47),(2,71,56,45,43),(2,63,55,53,50),(2,74,73,41,34),
       (2,68,54,50,47),(2,72,57,56,33),(2,75,65,59,28),(2,73,67,59,26),
       (2,66,59,52,41),(2,65,57,55,41),(2,64,62,51,42),(2,74,57,55,36)])
      (by decide +kernel)
  have b100 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 100782638618067389 ≤ p ∧ p < 104440635444968357 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,72,71,57,26),(2,73,63,62,28),(2,71,69,59,25),(2,74,52,50,44),
       (2,71,51,50,49),(2,68,66,47,39),(2,71,54,50,45),(2,65,60,58,33),
       (2,74,58,55,33),(2,74,53,51,43),(2,62,59,55,41),(2,75,60,58,29),
       (2,70,63,57,31),(2,75,65,49,35),(2,74,61,53,34),(2,63,60,59,34),
       (2,69,62,55,35),(2,73,70,57,25),(2,70,69,44,37),(2,67,55,53,44),
       (2,67,64,59,31),(2,73,59,56,32),(2,65,64,49,42),(2,69,66,53,34),
       (2,73,64,61,28),(2,70,57,50,41),(2,72,70,67,22),(2,72,60,51,38),
       (2,69,65,57,31),(2,70,66,55,32),(2,62,56,51,49),(2,74,62,58,29),
       (2,72,65,53,33),(2,72,59,47,40),(2,62,61,49,44),(2,74,63,50,36),
       (2,70,58,46,42),(2,73,70,57,26),(2,74,62,53,34),(2,69,58,57,33),
       (2,72,60,43,41),(2,74,73,44,32),(2,72,70,54,30),(2,71,63,57,31),
       (2,74,67,60,24),(2,60,56,53,48),(2,73,60,58,30),(2,74,60,50,38),
       (2,69,57,47,43),(2,75,56,47,41),(2,71,67,64,24),(2,73,63,49,38),
       (2,72,60,55,33),(2,75,58,52,38),(2,64,61,46,44),(2,68,63,60,30),
       (2,74,61,54,33),(2,75,57,46,41),(2,70,62,53,38),(2,74,61,56,31),
       (2,70,67,48,37),(2,68,67,51,35),(2,74,69,67,23),(2,69,67,57,30)])
      (by decide +kernel)
  have b101 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 104440635444968357 ≤ p ∧ p < 109047168065265797 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,72,63,50,38),(2,75,63,51,34),(2,74,64,47,38),(2,60,56,53,49),
       (2,71,58,46,42),(2,73,72,53,30),(2,62,61,57,39),(2,74,68,43,36),
       (2,75,70,54,29),(2,72,62,60,29),(2,67,55,51,47),(2,67,59,45,44),
       (2,64,62,46,44),(2,68,65,50,39),(2,74,64,57,30),(2,72,67,43,39),
       (2,64,63,47,43),(2,73,53,51,44),(2,75,68,55,29),(2,74,68,53,31),
       (2,74,66,42,40),(2,62,61,51,43),(2,60,58,54,43),(2,74,67,46,35),
       (2,72,65,46,39),(2,63,56,51,48),(2,68,59,45,43),(2,70,56,51,42),
       (2,75,70,57,26),(2,69,63,55,35),(2,70,60,52,39),(2,74,65,60,27),
       (2,73,65,62,27),(2,75,55,54,40),(2,75,66,55,31),(2,73,65,50,36),
       (2,74,56,48,42),(2,63,60,54,41),(2,65,64,61,32),(2,71,65,64,27),
       (2,60,56,55,44),(2,71,65,54,33),(2,73,61,44,40),(2,61,60,48,47),
       (2,75,53,49,47),(2,66,58,48,44),(2,60,56,52,50),(2,68,55,50,47),
       (2,69,59,56,35),(2,67,60,50,41),(2,62,57,52,49),(2,67,62,51,40),
       (2,71,65,48,39),(2,75,67,53,32),(2,69,60,58,32),(2,63,55,54,50),
       (2,75,66,54,32),(2,74,69,57,27),(2,72,70,58,25),(2,71,68,61,25),
       (2,75,72,66,23),(2,64,60,48,45),(2,71,67,46,38),(2,70,67,61,28)])
      (by decide +kernel)
  have b102 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 109047168065265797 ≤ p ∧ p < 112790797177930997 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,64,56,51,48),(2,75,64,48,38),(2,68,54,51,48),(2,67,65,49,40),
       (2,74,69,46,33),(2,63,58,49,48),(2,75,53,51,44),(2,71,67,45,39),
       (2,71,63,52,38),(2,71,55,52,43),(2,74,65,50,37),(2,72,62,54,37),
       (2,75,65,64,26),(2,75,69,45,34),(2,73,57,56,34),(2,60,59,51,47),
       (2,67,64,47,42),(2,72,69,47,34),(2,73,65,46,39),(2,74,65,51,35),
       (2,67,59,54,40),(2,66,65,49,42),(2,64,56,51,49),(2,75,64,49,38),
       (2,72,65,64,27),(2,69,67,51,37),(2,69,66,54,35),(2,73,54,48,47),
       (2,75,52,50,47),(2,64,63,58,34),(2,68,54,53,47),(2,72,56,51,41),
       (2,72,65,56,31),(2,75,72,57,25),(2,68,62,56,33),(2,69,63,55,36),
       (2,73,69,61,24),(2,65,64,45,44),(2,72,64,59,30),(2,69,67,66,25),
       (2,71,69,43,39),(2,72,58,56,33),(2,60,56,54,48),(2,75,60,50,39),
       (2,64,60,47,46),(2,66,59,54,42),(2,65,62,57,38),(2,65,64,57,37),
       (2,70,62,55,37),(2,67,62,55,39),(2,73,71,43,37),(2,61,55,54,53),
       (2,75,57,49,42),(2,75,67,63,24),(2,74,68,61,24),(2,68,65,63,29),
       (2,71,67,66,24),(2,74,72,43,34),(2,65,63,52,42),(2,65,55,53,51),
       (2,72,69,60,25),(2,71,65,54,34),(2,74,68,44,37),(2,64,57,54,44)])
      (by decide +kernel)
  have b103 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 112790797177930997 ≤ p ∧ p < 116913857164250429 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,75,69,47,33),(2,71,63,60,30),(2,71,57,52,41),(2,74,65,49,38),
       (2,70,67,65,26),(2,72,68,50,33),(2,69,56,49,45),(2,74,66,47,38),
       (2,75,74,46,32),(2,68,62,48,42),(2,69,66,62,29),(2,72,58,55,38),
       (2,60,56,55,46),(2,61,60,50,47),(2,67,55,53,48),(2,68,64,54,38),
       (2,65,62,50,43),(2,73,61,46,40),(2,71,65,43,41),(2,71,67,65,25),
       (2,69,55,50,49),(2,72,55,48,47),(2,73,64,53,37),(2,75,65,52,34),
       (2,74,66,62,27),(2,74,66,57,30),(2,74,69,45,37),(2,71,52,51,50),
       (2,69,58,51,42),(2,65,62,58,37),(2,70,62,46,42),(2,75,68,46,34),
       (2,75,67,55,31),(2,73,62,57,32),(2,72,61,48,40),(2,75,70,44,34),
       (2,71,61,46,42),(2,72,68,42,40),(2,71,70,61,25),(2,73,72,43,37),
       (2,73,64,59,30),(2,68,67,59,30),(2,71,68,50,35),(2,63,60,55,42),
       (2,66,65,61,32),(2,70,67,63,28),(2,74,68,47,34),(2,75,69,52,32),
       (2,64,61,48,46),(2,61,59,55,43),(2,68,63,61,31),(2,63,61,60,37),
       (2,68,65,53,39),(2,75,64,52,37),(2,65,62,54,41),(2,73,59,47,42),
       (2,73,68,61,25),(2,71,70,50,33),(2,61,57,54,49),(2,73,68,48,34),
       (2,62,57,54,48),(2,73,71,51,32),(2,68,60,57,34),(2,69,63,47,42)])
      (by decide +kernel)
  have b104 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 116913857164250429 ≤ p ∧ p < 121194365320621877 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,65,59,50,46),(2,70,69,60,27),(2,65,57,51,49),(2,74,55,51,43),
       (2,73,58,48,41),(2,74,63,45,40),(2,65,64,49,43),(2,73,54,52,45),
       (2,71,64,58,31),(2,67,65,49,41),(2,63,62,59,38),(2,64,63,59,37),
       (2,75,61,60,30),(2,71,67,51,36),(2,73,53,51,48),(2,73,70,46,34),
       (2,73,70,48,33),(2,75,63,44,40),(2,73,68,62,25),(2,70,68,62,27),
       (2,69,66,61,30),(2,72,64,53,38),(2,63,62,61,36),(2,70,68,50,36),
       (2,62,58,56,42),(2,74,60,44,42),(2,68,61,50,42),(2,71,57,47,44),
       (2,68,55,51,49),(2,71,69,46,38),(2,74,61,45,41),(2,60,57,55,47),
       (2,68,63,55,38),(2,59,56,54,52),(2,72,70,58,27),(2,69,64,47,41),
       (2,71,64,44,42),(2,74,62,55,34),(2,74,73,45,33),(2,68,58,46,45),
       (2,59,57,56,44),(2,72,70,46,36),(2,75,60,47,40),(2,72,68,49,36),
       (2,64,62,49,46),(2,67,66,47,42),(2,75,58,50,40),(2,64,61,60,37),
       (2,66,62,61,33),(2,74,71,68,22),(2,68,57,50,45),(2,74,61,59,31),
       (2,69,59,48,43),(2,66,63,58,34),(2,71,55,54,43),(2,74,68,59,27),
       (2,67,66,59,32),(2,67,55,53,50),(2,74,62,47,40),(2,75,74,49,32),
       (2,69,67,55,33),(2,72,62,46,42),(2,69,62,60,32),(2,71,56,49,44)])
      (by decide +kernel)
  have b105 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 121194365320621877 ≤ p ∧ p < 126825748650062717 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,71,57,50,43),(2,68,65,47,41),(2,75,71,55,30),(2,72,68,44,39),
       (2,62,60,57,40),(2,75,67,56,30),(2,64,57,52,50),(2,70,66,54,37),
       (2,67,66,54,39),(2,72,70,49,35),(2,72,65,54,36),(2,70,69,65,25),
       (2,74,64,55,33),(2,67,65,63,31),(2,75,66,47,39),(2,75,71,60,24),
       (2,68,64,48,42),(2,65,63,49,45),(2,71,69,66,24),(2,74,69,62,25),
       (2,66,65,59,33),(2,72,68,64,25),(2,68,63,44,43),(2,67,63,58,33),
       (2,69,60,46,43),(2,72,61,56,33),(2,71,69,50,37),(2,74,67,42,41),
       (2,72,70,42,40),(2,65,61,60,36),(2,67,58,48,46),(2,74,59,49,41),
       (2,73,63,58,31),(2,74,69,41,40),(2,75,70,46,35),(2,70,68,52,35),
       (2,73,64,54,37),(2,68,67,54,37),(2,61,58,52,50),(2,64,63,50,44),
       (2,68,61,45,44),(2,74,69,47,37),(2,66,65,52,41),(2,68,61,57,37),
       (2,73,68,63,25),(2,73,64,57,32),(2,65,61,55,42),(2,65,58,57,40),
       (2,74,58,51,40),(2,74,62,53,39),(2,71,70,63,26),(2,71,58,52,41),
       (2,72,71,42,40),(2,75,71,46,35),(2,67,60,50,43),(3,75,69,56,29),
       (2,72,63,46,41),(2,75,63,60,30),(2,70,67,60,29),(2,67,62,47,45),
       (2,72,65,63,29),(2,72,66,52,38),(2,75,72,60,24),(2,65,60,49,48)])
      (by decide +kernel)
  have b106 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 126825748650062717 ≤ p ∧ p < 131614319927978309 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,72,63,46,42),(2,62,60,55,43),(2,66,58,56,40),(2,72,62,48,42),
       (2,75,59,51,40),(2,75,65,61,29),(2,73,71,48,35),(2,70,57,50,45),
       (2,72,64,54,38),(2,67,60,55,40),(2,67,60,59,36),(2,69,65,55,38),
       (2,66,63,59,37),(2,68,67,44,42),(2,68,66,58,32),(2,75,57,54,40),
       (2,74,73,59,25),(2,74,70,59,27),(2,69,59,58,37),(2,65,62,51,44),
       (2,74,69,50,34),(2,68,64,50,41),(2,65,64,60,34),(2,72,69,65,25),
       (2,67,65,46,43),(2,74,69,65,24),(2,68,61,48,43),(2,72,59,51,42),
       (2,67,59,49,47),(2,75,72,43,38),(2,66,60,55,42),(2,70,64,62,31),
       (2,66,58,50,49),(2,68,64,52,40),(2,63,58,54,46),(2,73,68,42,41),
       (2,74,73,59,26),(2,69,66,64,30),(2,69,59,56,39),(2,68,60,46,44),
       (2,74,67,53,34),(2,67,66,60,32),(2,73,68,53,33),(2,75,64,51,39),
       (2,69,59,54,41),(2,74,66,54,34),(2,67,66,57,34),(2,68,65,51,40),
       (2,73,65,55,34),(2,75,60,47,42),(2,67,63,58,35),(2,75,70,61,26),
       (2,69,66,47,42),(2,70,68,53,36),(2,72,68,63,27),(2,65,63,55,41),
       (2,75,59,57,34),(2,74,62,60,31),(2,70,57,53,43),(2,68,62,54,40),
       (2,72,61,50,41),(2,72,58,53,41),(2,67,57,54,44),(2,62,61,52,49)])
      (by decide +kernel)
  have b107 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 131614319927978309 ≤ p ∧ p < 137244919929576749 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,72,67,44,40),(2,70,55,51,50),(2,68,63,57,37),(2,64,61,51,47),
       (2,65,62,52,45),(2,75,62,58,32),(2,73,57,55,40),(2,73,64,54,38),
       (2,75,69,60,27),(2,70,66,46,41),(2,62,57,55,50),(2,74,67,54,33),
       (2,68,66,49,41),(2,71,70,46,39),(2,65,64,52,43),(2,68,62,46,45),
       (2,59,57,56,48),(2,74,67,56,31),(2,69,65,63,31),(2,73,57,54,41),
       (2,69,63,57,36),(2,74,68,55,32),(2,67,61,51,43),(2,65,59,52,48),
       (2,65,62,59,39),(2,70,54,52,51),(2,72,64,50,40),(2,71,67,53,38),
       (2,64,63,52,44),(2,75,62,61,31),(2,75,55,54,43),(2,75,71,47,37),
       (2,74,72,71,22),(2,71,60,47,43),(2,71,56,50,46),(2,72,57,50,45),
       (2,61,58,56,43),(2,65,63,51,44),(2,69,66,57,33),(2,75,61,48,42),
       (2,71,56,49,48),(2,67,59,52,45),(2,74,73,47,34),(2,65,64,53,43),
       (2,66,59,52,47),(2,74,55,51,47),(2,74,59,45,44),(2,60,59,54,50),
       (2,72,57,52,43),(2,68,64,57,37),(2,74,67,53,36),(2,61,58,53,52),
       (2,67,65,54,40),(2,67,63,48,44),(2,67,66,57,36),(2,69,68,60,30),
       (2,73,71,63,26),(2,74,57,49,44),(2,70,59,49,44),(2,69,57,50,49),
       (2,70,56,53,44),(2,75,62,48,42),(2,75,60,51,40),(2,75,70,50,35)])
      (by decide +kernel)
  have b108 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 137244919929576749 ≤ p ∧ p < 141999940841436869 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,63,62,56,41),(2,75,74,62,24),(2,62,61,59,40),(2,68,66,63,31),
       (2,66,59,53,47),(2,71,68,45,40),(2,74,72,64,24),(2,72,59,47,45),
       (2,75,67,53,37),(2,68,60,59,37),(2,74,70,45,39),(2,67,57,53,49),
       (2,66,63,61,36),(2,73,71,61,27),(2,72,65,59,32),(2,69,67,47,41),
       (2,71,58,54,42),(2,75,69,48,38),(2,75,67,65,27),(2,68,66,50,41),
       (2,68,67,50,40),(2,67,59,51,46),(2,60,59,55,49),(2,63,57,55,50),
       (2,75,57,54,42),(2,71,56,53,44),(2,74,60,52,40),(2,75,68,52,35),
       (2,71,69,60,29),(2,70,67,48,40),(2,66,58,52,49),(2,68,66,52,40),
       (2,75,74,47,34),(2,75,57,47,46),(2,67,65,47,44),(2,74,73,59,27),
       (2,75,64,46,42),(2,68,64,52,42),(2,74,73,71,23),(2,64,61,56,42),
       (2,75,63,56,33),(2,73,72,63,26),(2,73,61,56,36),(2,74,69,58,29),
       (2,75,56,50,44),(2,68,66,61,32),(2,71,68,66,27),(2,69,61,59,37),
       (2,68,56,52,48),(2,75,60,57,34),(2,68,62,56,39),(2,74,72,48,37),
       (2,69,67,59,32),(2,73,67,66,28),(2,66,62,60,38),(2,67,64,49,44),
       (2,70,67,49,40),(2,61,60,52,51),(2,74,59,54,40),(2,75,71,44,39),
       (2,74,65,46,41),(2,73,69,50,38),(2,70,57,51,46),(2,64,57,56,45)])
      (by decide +kernel)
  have b109 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 141999940841436869 ≤ p ∧ p < 147929263437479309 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,74,66,45,42),(2,75,72,48,36),(2,63,61,54,46),(2,68,67,65,30),
       (2,70,64,46,43),(2,73,61,46,43),(2,70,58,52,43),(2,68,64,53,42),
       (2,68,62,54,42),(2,75,70,53,33),(2,73,72,52,33),(2,70,62,59,34),
       (2,70,69,53,38),(2,61,60,58,41),(2,66,61,51,47),(2,68,58,50,47),
       (2,63,56,55,51),(2,60,57,56,48),(2,75,62,50,41),(2,63,61,55,44),
       (2,75,72,50,34),(2,71,66,48,42),(2,65,60,56,42),(2,73,60,47,43),
       (2,75,74,71,22),(2,64,61,53,49),(2,74,64,54,39),(2,66,57,54,50),
       (2,63,58,53,52),(2,68,60,48,46),(2,74,71,55,32),(2,68,67,49,42),
       (2,69,64,46,44),(2,72,61,53,41),(2,69,65,63,32),(2,65,64,53,45),
       (2,65,64,63,37),(2,72,60,58,34),(2,66,57,53,52),(2,70,55,53,51),
       (2,71,58,52,43),(2,71,62,59,34),(2,71,67,46,41),(2,67,64,51,43),
       (2,66,60,52,47),(2,72,60,58,35),(2,75,64,48,41),(2,73,69,65,27),
       (2,64,59,53,51),(2,66,57,55,48),(2,66,62,52,46),(2,67,61,58,39),
       (2,63,62,52,50),(2,68,63,48,45),(2,69,65,52,42),(2,72,64,53,40),
       (2,73,69,59,30),(2,70,56,54,44),(2,69,63,58,36),(2,70,61,59,36),
       (2,68,67,56,35),(2,68,58,51,46),(2,75,68,53,36),(2,70,63,53,42)])
      (by decide +kernel)
  have b110 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 147929263437479309 ≤ p ∧ p < 154428862402887053 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,71,58,53,43),(2,69,57,52,49),(2,71,68,63,29),(2,67,64,62,34),
       (2,62,61,60,40),(2,68,60,59,38),(2,71,63,48,43),(2,68,63,49,45),
       (2,70,65,51,41),(2,70,68,67,27),(2,71,62,60,33),(2,69,58,56,40),
       (2,71,67,58,32),(2,63,61,54,48),(2,74,72,51,34),(2,72,57,51,46),
       (2,70,65,58,33),(2,73,61,52,42),(2,69,66,51,42),(2,71,60,49,44),
       (2,75,73,63,25),(2,65,63,51,48),(2,67,64,49,46),(2,75,70,53,34),
       (2,73,68,43,42),(2,68,64,58,37),(2,75,72,53,33),(2,72,70,54,34),
       (2,75,72,50,36),(2,65,63,60,39),(2,71,63,53,42),(2,73,60,56,38),
       (2,73,60,58,34),(2,75,70,53,35),(2,75,62,45,44),(2,71,69,44,42),
       (2,75,71,52,35),(2,70,60,51,43),(2,75,57,51,44),(2,71,62,48,45),
       (2,75,66,46,42),(2,72,60,58,36),(2,73,61,53,42),(2,74,55,52,50),
       (2,75,63,50,42),(2,64,59,57,43),(2,73,71,52,36),(2,71,70,54,36),
       (2,72,66,56,34),(2,71,60,57,39),(2,72,68,45,41),(2,72,70,55,33),
       (2,74,56,53,45),(2,73,72,51,37),(2,65,59,56,43),(2,69,60,51,44),
       (2,68,59,52,46),(2,73,67,55,37),(2,68,60,49,48),(2,72,71,54,35),
       (2,66,65,52,45),(2,71,63,57,38),(2,71,67,55,38),(2,74,66,59,32)])
      (by decide +kernel)
  have b111 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 154428862402887053 ≤ p ∧ p < 162485122649706413 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,75,55,54,47),(2,65,59,54,50),(2,73,62,46,45),(2,73,61,59,35),
       (2,74,73,66,24),(2,71,59,49,48),(2,74,65,56,34),(2,65,57,56,46),
       (2,68,62,51,44),(2,65,58,57,43),(2,72,64,52,41),(2,73,61,57,38),
       (2,74,71,50,38),(2,65,57,55,51),(2,75,66,61,31),(2,74,70,57,31),
       (2,73,56,52,46),(2,73,62,59,34),(2,66,64,51,47),(2,75,65,51,40),
       (2,69,67,56,37),(2,72,67,56,33),(2,66,62,53,48),(2,74,72,51,36),
       (2,62,59,55,51),(2,72,62,48,45),(2,66,65,53,45),(2,73,67,65,29),
       (2,70,67,56,35),(2,69,65,58,37),(2,69,64,57,39),(2,71,56,53,49),
       (2,74,63,58,33),(2,70,68,64,30),(2,75,62,53,41),(2,68,66,57,38),
       (2,74,68,54,37),(2,66,59,53,51),(2,67,65,55,42),(2,72,63,59,35),
       (2,68,60,53,44),(2,73,70,61,29),(2,74,65,52,40),(2,73,69,51,39),
       (2,71,70,59,31),(2,75,69,66,28),(2,74,61,47,45),(2,73,63,48,43),
       (2,74,68,60,30),(2,74,65,61,32),(2,68,62,52,45),(2,73,67,58,32),
       (2,62,61,56,45),(2,71,68,64,30),(2,65,63,58,40),(2,71,61,48,47),
       (2,75,63,59,33),(2,69,64,48,46),(2,69,63,60,37),(2,75,56,52,46),
       (2,68,62,59,39),(2,72,64,59,34),(2,73,58,51,44),(2,70,63,60,35)])
      (by decide +kernel)
  have b112 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 162485122649706413 ≤ p ∧ p < 168577471744621133 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,71,63,54,42),(2,68,65,61,34),(2,64,61,54,50),(2,67,62,54,44),
       (2,66,64,54,44),(2,62,60,57,45),(2,72,70,45,41),(2,65,61,58,41),
       (2,69,65,60,34),(2,60,59,58,44),(2,62,61,54,52),(2,73,65,58,33),
       (2,71,62,48,47),(2,75,64,57,37),(2,70,67,56,36),(2,70,68,57,33),
       (2,75,69,46,40),(2,70,69,62,31),(2,62,61,57,44),(2,72,70,62,30),
       (2,68,67,48,43),(2,74,71,60,29),(2,67,62,56,41),(2,68,65,50,44),
       (2,75,55,53,51),(2,73,68,55,36),(2,71,62,53,43),(2,72,71,55,35),
       (2,74,59,49,47),(2,75,58,55,42),(2,74,56,51,49),(2,73,63,57,38),
       (2,75,72,49,39),(2,73,67,55,38),(2,75,62,60,33),(2,75,71,54,35),
       (2,72,71,63,29),(2,75,66,63,31),(2,70,67,46,43),(2,75,71,45,40),
       (2,75,67,58,32),(2,72,67,63,31),(2,71,66,54,40),(2,64,63,55,46),
       (2,71,70,63,30),(2,73,72,67,25),(2,64,61,55,49),(2,66,65,51,48),
       (2,75,71,67,25),(2,73,56,53,48),(2,69,63,49,48),(2,75,64,52,41),
       (2,70,65,59,37),(2,74,66,55,39),(2,66,57,55,52),(2,75,67,61,31),
       (2,75,69,44,42),(2,72,61,53,43),(2,67,61,53,49),(2,71,69,65,30),
       (2,71,66,46,45),(2,74,62,49,44),(2,65,64,54,47),(2,73,72,67,26)])
      (by decide +kernel)
  have b113 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 168577471744621133 ≤ p ∧ p < 177170099590895429 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,72,66,52,41),(2,75,71,43,42),(2,74,71,66,28),(2,74,69,64,29),
       (2,66,60,58,41),(2,69,64,63,34),(2,73,70,45,41),(2,69,67,58,35),
       (2,64,57,55,54),(2,74,70,46,40),(2,73,63,58,37),(2,72,71,64,29),
       (2,74,70,60,30),(2,74,65,63,32),(2,73,60,49,46),(2,72,69,68,27),
       (2,69,65,55,41),(2,75,62,49,45),(2,74,73,57,31),(2,65,60,55,49),
       (2,63,62,56,45),(2,69,64,50,46),(2,66,63,52,50),(2,68,63,53,45),
       (2,67,59,55,47),(2,74,64,58,35),(2,70,57,52,51),(2,75,67,55,38),
       (2,73,71,55,35),(2,73,61,52,43),(2,71,59,54,44),(2,69,65,55,42),
       (2,74,70,58,31),(2,60,59,58,46),(2,72,56,54,48),(2,73,70,67,27),
       (2,75,72,61,29),(2,71,62,50,47),(2,68,61,55,43),(2,74,61,50,44),
       (2,70,66,48,45),(2,64,63,53,52),(2,75,68,63,30),(2,73,71,59,31),
       (2,74,72,66,28),(2,68,62,60,39),(2,73,70,69,26),(2,73,62,52,43),
       (2,74,71,51,39),(2,70,64,53,43),(2,70,58,57,42),(2,69,68,59,33),
       (2,72,67,46,43),(2,75,72,68,24),(2,74,60,58,38),(2,70,57,55,47),
       (2,74,66,58,33),(2,75,70,45,41),(2,74,71,58,31),(2,67,66,53,44),
       (2,73,59,50,49),(2,75,66,45,44),(2,73,71,67,27),(2,74,68,58,32)])
      (by decide +kernel)
  have b114 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 177170099590895429 ≤ p ∧ p < 186965715207446789 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,75,70,59,31),(2,74,72,53,38),(2,69,67,48,44),(2,70,69,53,40),
       (2,71,59,52,49),(2,72,68,45,43),(2,71,66,59,36),(2,69,62,61,39),
       (2,75,73,54,35),(2,73,62,55,42),(2,74,59,51,46),(2,69,68,52,42),
       (2,74,62,49,46),(2,69,61,56,42),(2,74,68,61,31),(2,75,71,45,41),
       (2,73,70,63,30),(2,72,63,53,43),(2,67,65,52,47),(2,60,59,56,51),
       (2,69,66,64,33),(2,73,59,52,46),(2,74,65,59,35),(2,73,60,49,48),
       (2,71,64,61,37),(2,70,67,59,34),(2,68,60,53,49),(2,71,56,55,48),
       (2,74,65,47,44),(2,74,58,51,47),(2,69,68,54,40),(2,72,68,66,30),
       (2,73,72,59,31),(2,74,64,62,33),(2,73,72,52,39),(2,64,58,57,49),
       (2,64,62,54,53),(2,71,69,62,32),(2,75,61,55,42),(2,70,61,51,48),
       (2,74,72,58,31),(2,60,59,58,48),(2,62,60,59,44),(2,65,64,61,40),
       (2,74,68,65,30),(2,73,65,59,37),(2,72,70,57,33),(2,75,73,56,32),
       (2,70,67,60,33),(2,72,71,68,28),(2,74,71,55,37),(2,67,63,59,40),
       (2,72,57,55,47),(2,72,59,53,48),(2,72,64,49,47),(2,70,65,51,45),
       (2,74,66,58,35),(2,64,63,55,50),(2,70,64,59,39),(2,75,60,49,48),
       (2,75,66,49,43),(2,67,61,60,40),(2,71,61,60,39),(2,68,59,56,43)])
      (by decide +kernel)
  have b115 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 186965715207446789 ≤ p ∧ p < 199531314918413333 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,69,63,61,39),(2,75,74,66,28),(2,64,59,56,50),(2,70,57,54,51),
       (2,75,69,49,41),(2,69,64,53,46),(2,74,65,49,45),(2,73,68,60,32),
       (2,62,59,56,52),(2,73,62,59,39),(2,74,72,48,40),(2,75,72,67,27),
       (2,66,62,60,41),(2,73,58,57,41),(2,72,70,45,43),(2,68,64,54,45),
       (2,73,68,55,39),(2,72,68,51,41),(2,73,66,48,45),(2,73,67,52,42),
       (2,69,64,54,44),(2,71,67,55,40),(2,69,61,53,50),(2,71,66,60,36),
       (2,67,61,55,48),(2,75,73,45,41),(2,73,66,54,41),(2,72,68,51,42),
       (2,74,65,60,34),(2,67,64,53,50),(2,75,74,57,32),(2,71,57,56,44),
       (2,69,67,64,33),(2,70,58,53,51),(2,72,70,57,34),(2,70,64,57,40),
       (2,69,64,56,41),(2,62,60,59,46),(2,75,63,49,47),(2,66,64,53,52),
       (2,69,66,60,38),(2,75,71,64,30),(2,73,72,60,31),(2,69,67,61,36),
       (2,74,71,56,33),(2,64,59,58,47),(2,71,69,54,40),(2,72,70,67,29),
       (2,73,69,62,32),(2,68,66,62,38),(2,74,63,50,46),(2,71,61,57,42),
       (2,73,59,54,46),(2,73,58,55,45),(2,75,64,55,41),(2,70,69,47,44),
       (2,64,61,57,48),(2,74,72,58,32),(2,75,66,56,39),(2,73,67,57,38),
       (2,72,71,67,29),(2,68,65,52,48),(2,73,71,51,40),(2,71,68,47,45)])
      (by decide +kernel)
  have b116 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 199531314918413333 ≤ p ∧ p < 210498139147216013 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,73,63,53,45),(2,75,67,64,32),(2,74,63,52,44),(2,69,57,55,53),
       (2,69,59,54,51),(2,74,65,48,47),(2,70,62,55,45),(2,73,64,50,47),
       (2,72,66,61,37),(2,74,70,44,43),(2,73,72,57,33),(2,72,67,54,42),
       (2,69,60,55,47),(2,72,69,53,41),(2,73,67,60,33),(2,71,69,57,38),
       (2,68,67,52,45),(2,65,61,56,49),(2,71,65,50,49),(2,73,70,57,35),
       (2,70,56,55,52),(2,67,66,65,38),(2,69,67,64,34),(2,75,62,57,40),
       (2,68,60,53,52),(2,68,59,54,52),(2,67,66,55,44),(2,66,62,59,43),
       (2,70,69,48,45),(2,74,65,61,37),(2,72,63,51,48),(2,74,70,50,41),
       (2,75,65,60,37),(2,71,57,56,46),(2,75,68,57,36),(2,67,66,59,40),
       (2,74,69,57,36),(2,73,63,62,38),(2,68,66,55,43),(2,75,65,61,36),
       (2,74,72,49,41),(2,73,67,59,36),(2,73,71,55,39),(2,67,62,55,50),
       (2,71,63,57,41),(2,74,71,63,31),(2,66,64,55,50),(2,73,64,51,46),
       (2,73,64,61,38),(2,71,67,53,43),(2,73,61,57,41),(2,70,66,64,37),
       (2,66,64,54,52),(2,68,65,63,39),(2,73,66,61,37),(2,70,61,52,51),
       (2,71,69,59,36),(2,75,70,57,35),(2,71,66,61,38),(2,75,65,51,45),
       (2,66,65,54,51),(2,71,69,54,41),(2,75,71,66,30),(2,74,70,62,32)])
      (by decide +kernel)
  have b117 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 210498139147216013 ≤ p ∧ p < 222001140594394709 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,73,70,65,31),(2,73,69,64,32),(2,65,59,58,49),(2,69,65,58,40),
       (2,68,65,52,50),(2,75,71,70,28),(2,68,67,64,37),(2,74,72,44,43),
       (2,75,71,60,32),(2,70,65,62,39),(2,70,62,52,51),(2,69,61,55,49),
       (2,70,69,60,35),(2,75,62,54,45),(2,63,62,56,51),(2,66,64,54,53),
       (2,65,60,55,54),(2,75,62,53,47),(2,64,63,57,49),(2,70,68,50,44),
       (2,75,69,52,41),(2,75,66,55,41),(2,68,63,55,47),(2,70,61,55,47),
       (2,73,60,55,44),(2,74,73,49,41),(2,70,65,52,49),(2,75,67,49,45),
       (2,64,61,56,51),(2,75,58,52,51),(2,73,60,59,40),(2,70,65,53,48),
       (2,74,62,52,49),(2,75,74,61,31),(2,71,65,52,48),(2,72,59,55,49),
       (2,71,62,52,51),(2,74,66,63,34),(2,72,56,55,53),(2,74,69,58,34),
       (2,74,68,59,34),(2,75,72,66,30),(2,73,65,64,36),(2,68,67,65,36),
       (2,64,62,60,45),(2,69,64,55,46),(2,75,70,57,36),(2,64,62,56,51),
       (2,70,65,53,49),(2,74,68,47,44),(2,63,62,58,49),(2,70,66,63,38),
       (2,64,62,61,44),(2,74,67,61,34),(2,75,65,53,44),(2,73,69,60,33),
       (2,71,70,62,33),(2,68,60,57,44),(2,75,70,51,42),(2,73,57,55,51),
       (2,75,63,60,39),(2,72,67,65,33),(2,69,61,60,42),(2,73,56,55,52)])
      (by decide +kernel)
  have b118 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 222001140594394709 ≤ p ∧ p < 236272747933770893 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,69,58,55,53),(2,68,59,55,53),(2,69,62,60,41),(2,65,64,58,45),
       (2,70,69,53,43),(2,68,65,55,46),(2,73,70,56,38),(2,69,63,55,48),
       (2,71,62,61,40),(2,72,71,47,45),(2,69,68,63,37),(2,74,65,57,40),
       (2,70,69,67,32),(2,75,67,50,45),(2,67,64,54,52),(2,72,61,55,47),
       (2,73,63,51,50),(2,75,59,56,43),(2,74,64,54,44),(2,71,61,57,43),
       (2,75,73,66,30),(2,75,64,60,39),(2,68,65,60,40),(2,67,62,55,53),
       (2,66,60,58,47),(2,75,74,56,34),(2,64,63,59,47),(2,65,61,56,52),
       (2,62,61,59,51),(2,75,73,55,39),(2,75,72,57,36),(2,75,67,60,36),
       (2,72,65,53,49),(2,61,60,59,52),(2,74,63,53,49),(2,69,67,66,36),
       (2,75,74,70,27),(2,71,63,53,51),(2,75,72,58,33),(2,74,71,64,32),
       (2,68,65,54,50),(2,68,57,56,53),(2,65,62,56,52),(2,67,61,59,45),
       (2,72,60,55,49),(2,74,66,64,36),(2,71,65,64,39),(2,72,67,61,38),
       (2,68,62,56,46),(2,62,60,59,52),(2,66,64,57,48),(2,68,62,55,51),
       (2,72,58,56,46),(2,66,65,57,47),(2,69,66,54,49),(2,74,66,51,47),
       (2,73,72,58,34),(2,64,62,58,50),(2,65,63,60,44),(2,72,68,62,36),
       (2,70,62,61,41),(2,75,58,54,51),(2,75,74,64,31),(2,73,62,53,51)])
      (by decide +kernel)
  have b119 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 236272747933770893 ≤ p ∧ p < 252663083468034509 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,70,68,60,38),(2,75,67,62,37),(2,70,59,55,53),(2,72,62,57,43),
       (2,71,59,55,52),(2,67,64,59,43),(2,72,70,61,35),(2,75,70,65,32),
       (2,62,60,59,53),(2,75,58,56,44),(2,74,62,55,46),(2,69,68,51,48),
       (2,71,70,60,37),(2,73,59,57,44),(2,71,66,55,45),(2,62,60,56,55),
       (2,72,63,55,47),(2,68,59,55,54),(2,75,65,52,48),(2,63,62,61,49),
       (2,72,66,51,50),(2,71,69,59,39),(2,67,64,55,52),(2,75,68,48,46),
       (2,74,61,59,42),(2,67,65,58,43),(2,68,64,62,41),(2,71,60,54,53),
       (2,74,71,50,43),(2,74,70,67,31),(2,72,71,48,46),(2,74,67,53,44),
       (2,74,68,55,41),(2,65,64,61,45),(2,72,67,51,48),(2,74,73,68,29),
       (2,74,63,54,48),(2,69,66,54,50),(2,68,61,56,49),(2,73,72,61,33),
       (2,74,71,55,40),(2,71,64,57,43),(2,72,68,63,36),(2,64,63,62,46),
       (2,72,70,61,36),(2,74,64,53,50),(2,75,69,52,43),(2,69,68,64,38),
       (2,75,66,63,38),(2,74,68,61,37),(2,64,61,57,54),(2,74,62,53,52),
       (2,66,63,61,44),(2,71,63,54,51),(2,71,65,59,42),(2,71,70,58,39),
       (2,74,62,55,48),(2,75,69,55,41),(2,74,72,70,29),(2,74,67,64,36),
       (2,74,65,55,45),(2,74,71,47,46),(2,74,68,62,37),(2,71,66,65,39)])
      (by decide +kernel)
  have b120 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 252663083468034509 ≤ p ∧ p < 273473383347938429 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,74,73,59,34),(2,69,61,59,45),(2,67,65,56,48),(2,74,73,47,44),
       (2,75,66,64,38),(2,73,71,62,35),(2,74,63,60,40),(2,68,66,63,40),
       (2,75,67,57,40),(2,64,60,59,53),(2,72,71,51,45),(2,72,65,59,42),
       (2,73,65,54,49),(2,73,67,54,45),(2,69,62,57,49),(2,73,64,61,40),
       (2,74,72,66,32),(2,75,64,52,51),(2,74,71,50,45),(2,66,60,56,54),
       (2,70,63,56,46),(2,73,70,63,34),(2,69,64,57,46),(2,67,59,58,51),
       (2,75,61,56,44),(2,74,71,58,38),(2,72,71,52,44),(2,70,65,55,50),
       (2,65,64,61,47),(2,72,64,63,40),(2,74,62,60,42),(2,74,62,55,50),
       (2,73,72,49,46),(2,65,64,59,50),(2,74,59,56,48),(2,72,69,65,36),
       (2,75,70,61,36),(2,72,66,58,42),(2,74,69,63,36),(2,69,66,57,44),
       (2,72,66,55,47),(2,73,71,51,45),(2,72,64,61,41),(2,74,70,51,44),
       (2,68,60,56,51),(2,75,68,60,38),(2,74,70,62,37),(2,75,59,55,53),
       (2,70,64,58,43),(2,69,68,66,38),(2,72,68,67,33),(2,75,61,57,45),
       (2,71,65,55,50),(2,75,73,59,37),(2,74,69,56,40),(2,75,68,50,48),
       (2,70,68,67,35),(2,74,70,65,33),(2,75,70,62,36),(2,67,61,60,47),
       (2,68,64,58,45),(2,69,66,54,53),(2,74,66,54,48),(2,73,65,55,48)])
      (by decide +kernel)
  have b121 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 273473383347938429 ≤ p ∧ p < 298416375070182437 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,72,62,57,47),(2,73,63,61,42),(2,75,65,60,40),(2,67,66,65,42),
       (2,75,67,64,38),(2,74,63,60,41),(2,72,61,56,49),(2,74,73,70,30),
       (2,73,63,57,45),(2,73,68,54,44),(2,68,66,63,42),(2,75,61,55,51),
       (2,75,72,60,37),(2,71,66,56,44),(2,64,62,58,54),(2,71,70,52,48),
       (2,75,71,49,48),(2,72,71,52,46),(2,75,65,53,52),(2,68,64,56,50),
       (2,75,66,52,51),(2,71,60,58,46),(2,69,68,61,40),(2,70,67,57,43),
       (2,69,65,58,45),(2,71,68,64,39),(2,74,67,59,40),(2,75,60,55,52),
       (2,74,68,53,47),(2,67,62,61,48),(2,74,70,65,35),(2,75,72,51,45),
       (2,66,63,57,54),(2,67,66,55,54),(2,71,68,67,36),(2,75,68,54,44),
       (2,74,66,56,43),(2,65,64,59,52),(2,70,63,61,43),(2,65,61,59,54),
       (2,75,71,53,44),(2,75,71,63,36),(2,74,64,54,52),(2,67,64,57,52),
       (2,69,68,67,38),(2,68,63,61,45),(2,73,70,53,46),(2,61,59,58,56),
       (2,75,70,50,49),(2,69,64,57,50),(2,75,69,51,49),(2,72,70,52,49),
       (2,70,66,63,41),(2,71,64,58,45),(2,75,72,52,44),(2,75,60,58,44),
       (2,67,64,60,47),(2,75,61,56,49),(2,74,66,55,49),(2,68,65,57,50),
       (2,67,66,56,51),(2,68,62,61,47),(2,73,72,51,47),(2,66,63,62,50)])
      (by decide +kernel)
  have b122 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 298416375070182437 ≤ p ∧ p < 329447070935049869 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,75,74,55,42),(2,75,73,50,46),(2,68,67,63,42),(2,70,63,59,46),
       (2,71,67,56,44),(2,75,73,49,48),(2,70,62,59,48),(2,69,66,57,49),
       (2,71,69,53,51),(2,75,72,50,48),(2,73,62,56,50),(2,71,62,57,51),
       (2,68,67,66,40),(2,74,64,56,47),(2,65,63,60,53),(2,69,67,55,52),
       (2,74,68,54,47),(2,72,63,62,43),(2,66,64,63,49),(2,75,66,54,51),
       (2,72,71,65,38),(2,69,64,58,49),(2,72,71,67,35),(2,74,71,51,49),
       (2,75,69,58,40),(2,72,67,56,44),(2,67,61,60,51),(2,73,72,61,39),
       (2,69,67,55,53),(2,75,67,61,40),(2,74,66,54,52),(2,70,67,58,43),
       (2,73,70,67,35),(2,68,66,58,47),(2,72,61,59,49),(2,73,72,62,39),
       (2,74,73,64,37),(2,72,62,59,48),(2,75,71,62,39),(2,67,63,58,53),
       (2,72,71,53,50),(2,74,63,59,45),(2,62,60,58,56),(2,74,62,57,50),
       (2,73,69,52,51),(2,71,70,60,40),(2,74,72,55,43),(2,68,63,60,48),
       (2,74,63,60,43),(2,72,66,57,47),(2,75,63,59,44),(2,72,66,64,42),
       (2,66,60,59,55),(2,69,68,55,51),(2,69,64,60,47),(2,71,62,61,47),
       (2,66,62,58,55),(2,72,69,67,38),(2,71,62,59,50),(2,71,70,54,50),
       (2,75,74,69,32),(2,75,74,64,37),(2,74,72,57,41),(2,75,70,59,40)])
      (by decide +kernel)
  have b123 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 329447070935049869 ≤ p ∧ p < 355370059538482757 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,73,72,54,46),(2,75,69,65,39),(2,65,63,60,54),(2,75,63,62,43),
       (2,73,63,58,47),(2,70,65,62,44),(2,71,68,57,44),(2,72,65,58,46),
       (2,73,67,57,45),(2,73,68,55,48),(2,73,65,60,43),(2,75,71,67,35),
       (2,75,67,63,40),(2,74,72,57,42),(2,72,70,56,43),(2,72,62,61,47),
       (2,73,60,57,53),(2,74,59,56,54),(2,66,60,57,56),(2,75,64,61,43),
       (2,73,70,55,46),(2,71,62,56,54),(2,74,65,59,44),(2,73,63,61,45),
       (2,73,69,57,43),(2,69,65,59,50),(2,75,74,52,47),(2,67,66,65,45),
       (2,75,63,59,46),(2,66,63,58,55),(2,75,62,56,52),(2,75,72,67,34),
       (2,73,72,69,33),(2,73,64,60,44),(2,68,66,63,45),(2,73,70,69,35),
       (2,72,67,66,40),(2,75,74,53,47),(2,72,65,61,44),(2,73,59,58,53),
       (2,63,61,58,57),(2,69,66,61,46),(2,74,70,68,34),(2,74,72,68,33),
       (2,75,70,54,49),(2,71,66,60,44),(2,69,66,63,44),(2,75,73,53,48),
       (2,74,73,51,50),(2,72,64,56,53),(2,74,61,58,50),(2,71,70,55,50),
       (2,73,68,56,45),(2,75,62,60,46),(2,68,62,60,52),(2,74,71,52,51),
       (2,69,66,62,46),(2,70,67,66,41),(2,71,62,59,52),(2,68,65,57,54),
       (2,71,61,56,55),(2,75,64,60,44),(2,69,64,61,50),(2,73,67,64,41)])
      (by decide +kernel)
  have b124 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 355370059538482757 ≤ p ∧ p < 390057731192112437 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,73,71,54,50),(2,74,71,58,42),(2,73,71,53,52),(2,71,66,56,52),
       (2,73,65,61,44),(2,71,70,54,53),(2,67,62,61,54),(2,66,64,61,54),
       (2,69,64,62,50),(2,73,67,56,48),(2,68,67,56,53),(2,69,64,63,49),
       (2,71,66,59,49),(2,71,64,58,51),(2,66,64,62,54),(2,72,64,62,47),
       (2,74,63,61,46),(2,68,63,60,52),(2,73,68,65,40),(2,75,70,68,37),
       (2,72,70,68,38),(2,74,72,58,42),(2,73,72,53,52),(2,68,64,61,51),
       (2,72,66,59,48),(2,72,71,67,39),(2,75,74,54,47),(2,73,67,59,44),
       (2,75,60,59,51),(2,74,65,62,45),(2,73,64,61,47),(2,69,63,61,52),
       (2,71,68,57,49),(2,67,66,63,50),(2,74,65,59,48),(2,65,62,59,57),
       (2,74,62,59,51),(2,75,63,61,47),(2,71,63,56,55),(2,73,70,54,52),
       (2,74,72,62,40),(2,74,73,68,35),(2,74,67,65,42),(2,69,63,61,53),
       (2,74,65,59,49),(2,75,74,66,38),(2,66,64,63,54),(2,74,67,57,49),
       (2,74,61,58,53),(2,70,66,60,49),(2,72,60,58,54),(2,66,64,61,55),
       (2,74,68,63,42),(2,75,61,59,52),(2,69,63,62,53),(2,72,70,57,46),
       (2,73,69,68,39),(2,69,68,67,41),(2,67,65,64,51),(2,67,66,61,53),
       (2,74,63,61,49),(2,72,70,55,52),(2,75,72,69,36),(2,72,63,56,55)])
      (by decide +kernel)
  have b125 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 390057731192112437 ≤ p ∧ p < 439003588020296309 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,72,71,59,43),(2,71,66,60,49),(2,74,65,63,45),(2,69,68,56,53),
       (2,73,67,59,46),(2,72,71,57,46),(2,67,65,59,55),(2,75,67,56,50),
       (2,74,65,61,47),(2,70,68,61,44),(2,72,67,64,43),(2,70,65,64,48),
       (2,74,70,56,46),(2,73,68,60,43),(2,74,64,59,51),(2,67,66,63,52),
       (2,75,68,58,44),(2,70,69,62,45),(2,68,59,58,57),(2,75,74,68,36),
       (2,75,63,59,52),(2,74,67,59,47),(2,68,67,66,45),(2,69,65,63,51),
       (2,74,73,71,35),(2,72,70,57,49),(2,74,67,61,44),(2,67,66,63,53),
       (2,67,62,59,56),(2,72,66,63,47),(2,75,70,56,47),(2,71,69,62,45),
       (2,74,64,61,50),(2,75,74,70,35),(2,68,65,58,55),(2,74,62,61,52),
       (2,71,69,67,41),(2,74,68,56,50),(2,73,70,65,41),(2,73,65,63,48),
       (2,67,66,64,53),(2,74,73,72,35),(2,70,66,61,51),(2,70,68,58,50),
       (2,75,65,57,54),(2,70,63,60,54),(2,74,66,61,48),(2,75,67,56,52),
       (2,71,68,61,46),(2,72,64,59,54),(2,74,73,71,36),(2,75,73,57,44),
       (2,73,67,63,45),(2,68,65,61,54),(2,73,68,59,47),(2,69,67,64,49),
       (2,71,66,61,51),(2,75,66,60,49),(2,72,71,55,54),(2,69,60,58,56),
       (2,65,64,60,57),(2,68,65,64,53),(2,73,61,59,55),(2,75,70,57,48)])
      (by decide +kernel)
  have b126 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 439003588020296309 ≤ p ∧ p < 491979963464220629 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,74,67,63,44),(2,72,71,57,50),(2,71,65,62,53),(2,73,68,62,44),
       (2,74,66,57,54),(2,74,73,55,51),(2,70,67,65,46),(2,68,67,65,49),
       (2,73,72,65,42),(2,72,66,61,51),(2,75,71,65,42),(2,75,71,59,45),
       (2,72,63,60,54),(2,70,69,56,54),(2,75,72,71,38),(2,71,67,56,55),
       (2,69,67,64,50),(2,75,73,57,46),(2,73,65,58,54),(2,71,68,63,46),
       (2,71,68,61,49),(2,70,66,65,50),(2,71,68,62,48),(2,73,69,56,53),
       (2,75,74,72,36),(2,74,64,62,52),(2,74,62,61,54),(2,71,70,58,50),
       (2,74,73,56,48),(2,73,62,57,56),(2,74,68,56,53),(2,75,66,65,46),
       (2,74,70,58,47),(2,75,73,55,53),(2,70,67,60,52),(2,74,66,64,48),
       (2,73,71,60,45),(2,66,61,60,59),(2,69,68,61,51),(2,70,67,66,47),
       (2,73,65,62,53),(2,68,64,58,56),(2,73,68,64,44),(2,72,66,63,51),
       (2,75,62,57,56),(2,74,67,58,52),(2,72,64,57,56),(2,70,69,59,53),
       (2,72,66,65,50),(2,74,66,63,50),(2,72,71,63,44),(2,69,68,67,45),
       (2,73,72,60,45),(2,70,68,64,48),(2,74,70,64,43),(2,75,73,72,38),
       (2,75,69,63,45),(2,69,66,63,54),(2,75,73,60,43),(2,72,69,63,47),
       (2,72,71,62,46),(2,73,68,63,46),(2,69,67,64,52),(2,70,68,64,49)])
      (by decide +kernel)
  have b127 : ∃ P : Finset ℕ, P.card = 64 ∧ ∀ p ∈ P, 491979963464220629 ≤ p ∧ p < 4611686018427387904 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M :=
    from_rows M Q hq _ _ _ (List.map expand
      [(2,74,70,59,49),(2,73,72,58,48),(2,72,67,65,49),(2,69,67,62,54),
       (2,74,68,56,54),(2,75,71,68,40),(2,74,71,59,49),(2,74,68,65,44),
       (2,73,71,57,53),(2,75,65,63,52),(2,74,70,63,45),(2,75,65,58,55),
       (2,72,71,68,42),(2,75,70,61,46),(2,74,69,62,48),(2,72,69,56,55),
       (2,72,68,64,48),(2,74,73,63,43),(2,72,68,64,49),(2,71,69,65,48),
       (2,73,69,59,52),(2,74,69,57,54),(2,75,65,64,52),(2,74,73,61,45),
       (2,74,68,60,50),(2,68,64,61,56),(2,67,65,59,58),(2,75,73,61,44),
       (2,75,69,63,47),(2,70,68,66,48),(2,69,67,61,55),(2,70,65,59,56),
       (2,68,64,60,57),(2,71,70,57,55),(2,75,62,58,56),(2,74,69,61,50),
       (2,73,71,63,46),(2,75,72,61,46),(2,74,70,58,51),(2,72,66,60,55),
       (2,74,73,67,42),(2,75,73,68,40),(2,71,70,66,46),(2,68,62,60,58),
       (2,68,64,59,58),(2,74,65,60,55),(2,75,74,64,43),(2,74,72,66,43),
       (2,74,67,66,49),(2,68,65,61,57),(2,73,68,67,44),(2,75,68,57,55),
       (2,74,69,57,55),(2,70,68,66,50),(2,70,69,59,55),(2,71,70,64,50),
       (2,72,71,60,51),(2,75,71,62,49),(2,72,70,63,50),(2,73,69,65,49),
       (2,74,72,65,44),(2,74,68,60,52),(2,70,63,59,58),(2,73,71,62,50)])
      (by decide +kernel)
  have m0 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 10000000000000000 ≤ p ∧ p < 10433017272134453 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b0 b1
  have m1 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 10433017272134453 ≤ p ∧ p < 10787690232862013 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b2 b3
  have m2 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 10787690232862013 ≤ p ∧ p < 11139503828126117 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b4 b5
  have m3 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 11139503828126117 ≤ p ∧ p < 11553001478891429 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b6 b7
  have m4 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 11553001478891429 ≤ p ∧ p < 12018876355191437 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b8 b9
  have m5 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 12018876355191437 ≤ p ∧ p < 12510886695228917 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b10 b11
  have m6 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 12510886695228917 ≤ p ∧ p < 13022874414076133 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b12 b13
  have m7 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 13022874414076133 ≤ p ∧ p < 13597671650944853 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b14 b15
  have m8 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 13597671650944853 ≤ p ∧ p < 14055532564925597 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b16 b17
  have m9 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 14055532564925597 ≤ p ∧ p < 14583171973366589 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b18 b19
  have m10 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 14583171973366589 ≤ p ∧ p < 15112114593554477 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b20 b21
  have m11 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 15112114593554477 ≤ p ∧ p < 15611518185287093 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b22 b23
  have m12 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 15611518185287093 ≤ p ∧ p < 16244906545099109 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b24 b25
  have m13 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 16244906545099109 ≤ p ∧ p < 16897219536107909 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b26 b27
  have m14 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 16897219536107909 ≤ p ∧ p < 17611767888932069 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b28 b29
  have m15 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 17611767888932069 ≤ p ∧ p < 18360867158788373 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b30 b31
  have m16 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 18360867158788373 ≤ p ∧ p < 19099260022773149 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b32 b33
  have m17 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 19099260022773149 ≤ p ∧ p < 19816186214302013 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b34 b35
  have m18 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 19816186214302013 ≤ p ∧ p < 20529186710991437 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b36 b37
  have m19 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 20529186710991437 ≤ p ∧ p < 21329137914106349 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b38 b39
  have m20 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 21329137914106349 ≤ p ∧ p < 22268054081099213 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b40 b41
  have m21 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 22268054081099213 ≤ p ∧ p < 23201172438734309 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b42 b43
  have m22 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 23201172438734309 ≤ p ∧ p < 24339899914694237 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b44 b45
  have m23 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 24339899914694237 ≤ p ∧ p < 25476972408884957 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b46 b47
  have m24 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 25476972408884957 ≤ p ∧ p < 26716051781810933 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b48 b49
  have m25 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 26716051781810933 ≤ p ∧ p < 27930203012692637 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b50 b51
  have m26 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 27930203012692637 ≤ p ∧ p < 29173639808770109 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b52 b53
  have m27 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 29173639808770109 ≤ p ∧ p < 30317821803021437 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b54 b55
  have m28 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 30317821803021437 ≤ p ∧ p < 31726363303350029 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b56 b57
  have m29 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 31726363303350029 ≤ p ∧ p < 33188626762302917 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b58 b59
  have m30 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 33188626762302917 ≤ p ∧ p < 34734794973771797 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b60 b61
  have m31 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 34734794973771797 ≤ p ∧ p < 36434360859066629 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b62 b63
  have m32 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 36434360859066629 ≤ p ∧ p < 38369300394091949 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b64 b65
  have m33 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 38369300394091949 ≤ p ∧ p < 40346066943171413 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b66 b67
  have m34 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 40346066943171413 ≤ p ∧ p < 42618152839443029 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b68 b69
  have m35 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 42618152839443029 ≤ p ∧ p < 44600459366843477 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b70 b71
  have m36 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 44600459366843477 ≤ p ∧ p < 46584037454501333 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b72 b73
  have m37 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 46584037454501333 ≤ p ∧ p < 49259540849429333 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b74 b75
  have m38 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 49259540849429333 ≤ p ∧ p < 52012730553642077 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b76 b77
  have m39 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 52012730553642077 ≤ p ∧ p < 55101530956952933 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b78 b79
  have m40 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 55101530956952933 ≤ p ∧ p < 58469229145590437 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b80 b81
  have m41 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 58469229145590437 ≤ p ∧ p < 61573556181599117 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b82 b83
  have m42 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 61573556181599117 ≤ p ∧ p < 64977230240334437 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b84 b85
  have m43 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 64977230240334437 ≤ p ∧ p < 68780395772090957 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b86 b87
  have m44 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 68780395772090957 ≤ p ∧ p < 73167568598244677 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b88 b89
  have m45 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 73167568598244677 ≤ p ∧ p < 77444483496328493 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b90 b91
  have m46 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 77444483496328493 ≤ p ∧ p < 81966234084689453 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b92 b93
  have m47 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 81966234084689453 ≤ p ∧ p < 87823684288794197 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b94 b95
  have m48 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 87823684288794197 ≤ p ∧ p < 94427062723092917 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b96 b97
  have m49 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 94427062723092917 ≤ p ∧ p < 100782638618067389 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b98 b99
  have m50 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 100782638618067389 ≤ p ∧ p < 109047168065265797 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b100 b101
  have m51 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 109047168065265797 ≤ p ∧ p < 116913857164250429 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b102 b103
  have m52 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 116913857164250429 ≤ p ∧ p < 126825748650062717 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b104 b105
  have m53 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 126825748650062717 ≤ p ∧ p < 137244919929576749 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b106 b107
  have m54 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 137244919929576749 ≤ p ∧ p < 147929263437479309 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b108 b109
  have m55 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 147929263437479309 ≤ p ∧ p < 162485122649706413 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b110 b111
  have m56 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 162485122649706413 ≤ p ∧ p < 177170099590895429 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b112 b113
  have m57 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 177170099590895429 ≤ p ∧ p < 199531314918413333 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b114 b115
  have m58 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 199531314918413333 ≤ p ∧ p < 222001140594394709 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b116 b117
  have m59 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 222001140594394709 ≤ p ∧ p < 252663083468034509 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b118 b119
  have m60 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 252663083468034509 ≤ p ∧ p < 298416375070182437 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b120 b121
  have m61 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 298416375070182437 ≤ p ∧ p < 355370059538482757 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b122 b123
  have m62 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 355370059538482757 ≤ p ∧ p < 439003588020296309 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b124 b125
  have m63 : ∃ P : Finset ℕ, P.card = 128 ∧ ∀ p ∈ P, 439003588020296309 ≤ p ∧ p < 4611686018427387904 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) b126 b127
  have m64 : ∃ P : Finset ℕ, P.card = 256 ∧ ∀ p ∈ P, 10000000000000000 ≤ p ∧ p < 10787690232862013 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m0 m1
  have m65 : ∃ P : Finset ℕ, P.card = 256 ∧ ∀ p ∈ P, 10787690232862013 ≤ p ∧ p < 11553001478891429 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m2 m3
  have m66 : ∃ P : Finset ℕ, P.card = 256 ∧ ∀ p ∈ P, 11553001478891429 ≤ p ∧ p < 12510886695228917 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m4 m5
  have m67 : ∃ P : Finset ℕ, P.card = 256 ∧ ∀ p ∈ P, 12510886695228917 ≤ p ∧ p < 13597671650944853 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m6 m7
  have m68 : ∃ P : Finset ℕ, P.card = 256 ∧ ∀ p ∈ P, 13597671650944853 ≤ p ∧ p < 14583171973366589 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m8 m9
  have m69 : ∃ P : Finset ℕ, P.card = 256 ∧ ∀ p ∈ P, 14583171973366589 ≤ p ∧ p < 15611518185287093 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m10 m11
  have m70 : ∃ P : Finset ℕ, P.card = 256 ∧ ∀ p ∈ P, 15611518185287093 ≤ p ∧ p < 16897219536107909 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m12 m13
  have m71 : ∃ P : Finset ℕ, P.card = 256 ∧ ∀ p ∈ P, 16897219536107909 ≤ p ∧ p < 18360867158788373 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m14 m15
  have m72 : ∃ P : Finset ℕ, P.card = 256 ∧ ∀ p ∈ P, 18360867158788373 ≤ p ∧ p < 19816186214302013 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m16 m17
  have m73 : ∃ P : Finset ℕ, P.card = 256 ∧ ∀ p ∈ P, 19816186214302013 ≤ p ∧ p < 21329137914106349 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m18 m19
  have m74 : ∃ P : Finset ℕ, P.card = 256 ∧ ∀ p ∈ P, 21329137914106349 ≤ p ∧ p < 23201172438734309 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m20 m21
  have m75 : ∃ P : Finset ℕ, P.card = 256 ∧ ∀ p ∈ P, 23201172438734309 ≤ p ∧ p < 25476972408884957 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m22 m23
  have m76 : ∃ P : Finset ℕ, P.card = 256 ∧ ∀ p ∈ P, 25476972408884957 ≤ p ∧ p < 27930203012692637 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m24 m25
  have m77 : ∃ P : Finset ℕ, P.card = 256 ∧ ∀ p ∈ P, 27930203012692637 ≤ p ∧ p < 30317821803021437 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m26 m27
  have m78 : ∃ P : Finset ℕ, P.card = 256 ∧ ∀ p ∈ P, 30317821803021437 ≤ p ∧ p < 33188626762302917 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m28 m29
  have m79 : ∃ P : Finset ℕ, P.card = 256 ∧ ∀ p ∈ P, 33188626762302917 ≤ p ∧ p < 36434360859066629 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m30 m31
  have m80 : ∃ P : Finset ℕ, P.card = 256 ∧ ∀ p ∈ P, 36434360859066629 ≤ p ∧ p < 40346066943171413 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m32 m33
  have m81 : ∃ P : Finset ℕ, P.card = 256 ∧ ∀ p ∈ P, 40346066943171413 ≤ p ∧ p < 44600459366843477 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m34 m35
  have m82 : ∃ P : Finset ℕ, P.card = 256 ∧ ∀ p ∈ P, 44600459366843477 ≤ p ∧ p < 49259540849429333 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m36 m37
  have m83 : ∃ P : Finset ℕ, P.card = 256 ∧ ∀ p ∈ P, 49259540849429333 ≤ p ∧ p < 55101530956952933 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m38 m39
  have m84 : ∃ P : Finset ℕ, P.card = 256 ∧ ∀ p ∈ P, 55101530956952933 ≤ p ∧ p < 61573556181599117 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m40 m41
  have m85 : ∃ P : Finset ℕ, P.card = 256 ∧ ∀ p ∈ P, 61573556181599117 ≤ p ∧ p < 68780395772090957 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m42 m43
  have m86 : ∃ P : Finset ℕ, P.card = 256 ∧ ∀ p ∈ P, 68780395772090957 ≤ p ∧ p < 77444483496328493 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m44 m45
  have m87 : ∃ P : Finset ℕ, P.card = 256 ∧ ∀ p ∈ P, 77444483496328493 ≤ p ∧ p < 87823684288794197 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m46 m47
  have m88 : ∃ P : Finset ℕ, P.card = 256 ∧ ∀ p ∈ P, 87823684288794197 ≤ p ∧ p < 100782638618067389 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m48 m49
  have m89 : ∃ P : Finset ℕ, P.card = 256 ∧ ∀ p ∈ P, 100782638618067389 ≤ p ∧ p < 116913857164250429 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m50 m51
  have m90 : ∃ P : Finset ℕ, P.card = 256 ∧ ∀ p ∈ P, 116913857164250429 ≤ p ∧ p < 137244919929576749 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m52 m53
  have m91 : ∃ P : Finset ℕ, P.card = 256 ∧ ∀ p ∈ P, 137244919929576749 ≤ p ∧ p < 162485122649706413 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m54 m55
  have m92 : ∃ P : Finset ℕ, P.card = 256 ∧ ∀ p ∈ P, 162485122649706413 ≤ p ∧ p < 199531314918413333 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m56 m57
  have m93 : ∃ P : Finset ℕ, P.card = 256 ∧ ∀ p ∈ P, 199531314918413333 ≤ p ∧ p < 252663083468034509 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m58 m59
  have m94 : ∃ P : Finset ℕ, P.card = 256 ∧ ∀ p ∈ P, 252663083468034509 ≤ p ∧ p < 355370059538482757 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m60 m61
  have m95 : ∃ P : Finset ℕ, P.card = 256 ∧ ∀ p ∈ P, 355370059538482757 ≤ p ∧ p < 4611686018427387904 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m62 m63
  have m96 : ∃ P : Finset ℕ, P.card = 512 ∧ ∀ p ∈ P, 10000000000000000 ≤ p ∧ p < 11553001478891429 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m64 m65
  have m97 : ∃ P : Finset ℕ, P.card = 512 ∧ ∀ p ∈ P, 11553001478891429 ≤ p ∧ p < 13597671650944853 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m66 m67
  have m98 : ∃ P : Finset ℕ, P.card = 512 ∧ ∀ p ∈ P, 13597671650944853 ≤ p ∧ p < 15611518185287093 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m68 m69
  have m99 : ∃ P : Finset ℕ, P.card = 512 ∧ ∀ p ∈ P, 15611518185287093 ≤ p ∧ p < 18360867158788373 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m70 m71
  have m100 : ∃ P : Finset ℕ, P.card = 512 ∧ ∀ p ∈ P, 18360867158788373 ≤ p ∧ p < 21329137914106349 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m72 m73
  have m101 : ∃ P : Finset ℕ, P.card = 512 ∧ ∀ p ∈ P, 21329137914106349 ≤ p ∧ p < 25476972408884957 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m74 m75
  have m102 : ∃ P : Finset ℕ, P.card = 512 ∧ ∀ p ∈ P, 25476972408884957 ≤ p ∧ p < 30317821803021437 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m76 m77
  have m103 : ∃ P : Finset ℕ, P.card = 512 ∧ ∀ p ∈ P, 30317821803021437 ≤ p ∧ p < 36434360859066629 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m78 m79
  have m104 : ∃ P : Finset ℕ, P.card = 512 ∧ ∀ p ∈ P, 36434360859066629 ≤ p ∧ p < 44600459366843477 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m80 m81
  have m105 : ∃ P : Finset ℕ, P.card = 512 ∧ ∀ p ∈ P, 44600459366843477 ≤ p ∧ p < 55101530956952933 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m82 m83
  have m106 : ∃ P : Finset ℕ, P.card = 512 ∧ ∀ p ∈ P, 55101530956952933 ≤ p ∧ p < 68780395772090957 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m84 m85
  have m107 : ∃ P : Finset ℕ, P.card = 512 ∧ ∀ p ∈ P, 68780395772090957 ≤ p ∧ p < 87823684288794197 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m86 m87
  have m108 : ∃ P : Finset ℕ, P.card = 512 ∧ ∀ p ∈ P, 87823684288794197 ≤ p ∧ p < 116913857164250429 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m88 m89
  have m109 : ∃ P : Finset ℕ, P.card = 512 ∧ ∀ p ∈ P, 116913857164250429 ≤ p ∧ p < 162485122649706413 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m90 m91
  have m110 : ∃ P : Finset ℕ, P.card = 512 ∧ ∀ p ∈ P, 162485122649706413 ≤ p ∧ p < 252663083468034509 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m92 m93
  have m111 : ∃ P : Finset ℕ, P.card = 512 ∧ ∀ p ∈ P, 252663083468034509 ≤ p ∧ p < 4611686018427387904 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m94 m95
  have m112 : ∃ P : Finset ℕ, P.card = 1024 ∧ ∀ p ∈ P, 10000000000000000 ≤ p ∧ p < 13597671650944853 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m96 m97
  have m113 : ∃ P : Finset ℕ, P.card = 1024 ∧ ∀ p ∈ P, 13597671650944853 ≤ p ∧ p < 18360867158788373 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m98 m99
  have m114 : ∃ P : Finset ℕ, P.card = 1024 ∧ ∀ p ∈ P, 18360867158788373 ≤ p ∧ p < 25476972408884957 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m100 m101
  have m115 : ∃ P : Finset ℕ, P.card = 1024 ∧ ∀ p ∈ P, 25476972408884957 ≤ p ∧ p < 36434360859066629 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m102 m103
  have m116 : ∃ P : Finset ℕ, P.card = 1024 ∧ ∀ p ∈ P, 36434360859066629 ≤ p ∧ p < 55101530956952933 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m104 m105
  have m117 : ∃ P : Finset ℕ, P.card = 1024 ∧ ∀ p ∈ P, 55101530956952933 ≤ p ∧ p < 87823684288794197 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m106 m107
  have m118 : ∃ P : Finset ℕ, P.card = 1024 ∧ ∀ p ∈ P, 87823684288794197 ≤ p ∧ p < 162485122649706413 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m108 m109
  have m119 : ∃ P : Finset ℕ, P.card = 1024 ∧ ∀ p ∈ P, 162485122649706413 ≤ p ∧ p < 4611686018427387904 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m110 m111
  have m120 : ∃ P : Finset ℕ, P.card = 2048 ∧ ∀ p ∈ P, 10000000000000000 ≤ p ∧ p < 18360867158788373 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m112 m113
  have m121 : ∃ P : Finset ℕ, P.card = 2048 ∧ ∀ p ∈ P, 18360867158788373 ≤ p ∧ p < 36434360859066629 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m114 m115
  have m122 : ∃ P : Finset ℕ, P.card = 2048 ∧ ∀ p ∈ P, 36434360859066629 ≤ p ∧ p < 87823684288794197 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m116 m117
  have m123 : ∃ P : Finset ℕ, P.card = 2048 ∧ ∀ p ∈ P, 87823684288794197 ≤ p ∧ p < 4611686018427387904 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m118 m119
  have m124 : ∃ P : Finset ℕ, P.card = 4096 ∧ ∀ p ∈ P, 10000000000000000 ≤ p ∧ p < 36434360859066629 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m120 m121
  have m125 : ∃ P : Finset ℕ, P.card = 4096 ∧ ∀ p ∈ P, 36434360859066629 ≤ p ∧ p < 4611686018427387904 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m122 m123
  have m126 : ∃ P : Finset ℕ, P.card = 8192 ∧ ∀ p ∈ P, 10000000000000000 ≤ p ∧ p < 4611686018427387904 ∧ p.Prime ∧ Odd p ∧ p-1 ∣ 4*M := Assemble.join (by decide) (by decide) m124 m125
  exact m126


namespace Rate
open Finset

/-- The product lower bound contributes 16·8191 decimal powers.
Four of them absorb the factor 8192 with strict slack. -/
theorem small {C X : ℕ} (hX : 0 < X) (hC : C ≤ 10^131052)
    (P : Finset ℕ) (pc : P.card = 8192)
    (hp : ∀ p ∈ P, p.Prime ∧ 10000000000000000 ≤ p)
    (A : Finset ℕ) (sub : A ⊆ Icc 1 X)
    (h : ∀ m ∈ A, (P.filter (fun p => ¬ p ∣ m)).card ≤ 1) :
    C * A.card < X := by
  have nonempty : P.Nonempty := card_pos.mp (by rw [pc]; decide)
  have bound := Count.cover (by decide : 0 < 10000000000000000) P hp nonempty A sub h
  rw [pc] at bound
  have gap : C*8192 < 10000000000000000^(8192-1) := by
    calc
      _ ≤ 10^131052 * 8192 := Nat.mul_le_mul_right _ hC
      _ < 10^131052 * 10^4 := Nat.mul_lt_mul_of_pos_left
        (by decide : 8192 < 10^4) (pow_pos (by decide : 0 < (10 : ℕ)) _)
      _ = 10000000000000000^(8192-1) := by
        rw [← pow_add, show (10000000000000000 : ℕ) = 10^16 by decide, ← pow_mul,
          show (16 : ℕ)*(8192-1) = 131052+4 by decide]
  apply Nat.lt_of_mul_lt_mul_left (a := 10000000000000000^(8192-1))
  calc
    _ = C * (10000000000000000^(8192-1) * A.card) := Nat.mul_left_comm _ _ _
    _ ≤ C * (8192 * X) := Nat.mul_le_mul_left _ bound
    _ = C*8192 * X := (Nat.mul_assoc _ _ _).symm
    _ < 10000000000000000^(8192-1) * X := Nat.mul_lt_mul_of_pos_right gap hX

end Rate

/-- Uniform in the cutoff X. -/
theorem density_bound {C X : ℕ} (hX : 0 < X) (hC : C ≤ 10^131052) :
    C * ((Icc 1 X).filter fun m =>
      727991791087211312789015422315817550099873243266027612335569076022700465396313397062968553441064420384550501786313799276749783642052155382564799589974762986727067048308401778077891667102171615651997294402329200758044312600305395169911642471746361873642717947 ∣ m ∧
      ((range (4*m+2)).filter fun p : ℕ =>
        p.Prime ∧ Odd p ∧ p-1 ∣ 4*m ∧ Nat.Coprime p (4*m/(p-1))).card ≤ 1).card < X := by
  obtain ⟨P,pc,hp⟩ := pool
  refine Rate.small hX hC P pc (fun p h => ⟨(hp p h).2.2.1,(hp p h).1⟩)
    _ (filter_subset _ _) ?_
  intro m hm
  obtain ⟨mem,hd,few⟩ := mem_filter.mp hm
  exact (card_le_card (Forced.missing (mem_Icc.mp mem).1 hd P
    (fun p h => (hp p h).2.2))).trans few

theorem forced_size {m : ℕ} (hm : 0 < m) (hd : 727991791087211312789015422315817550099873243266027612335569076022700465396313397062968553441064420384550501786313799276749783642052155382564799589974762986727067048308401778077891667102171615651997294402329200758044312600305395169911642471746361873642717947 ∣ m) :
    10 ^ (16 * (8192 - ((range (4*m+2)).filter fun p : ℕ =>
      p.Prime ∧ Odd p ∧ p-1 ∣ 4*m ∧ Nat.Coprime p (4*m/(p-1))).card)) ≤ m := by
  obtain ⟨P,pc,hp⟩ := pool
  rw [← pc, pow_mul]
  exact Forced.many hm hd P (fun p h => (hp p h).2.2) (fun p h => (hp p h).1)

end Three

namespace World

theorem pair {A B m : ℕ} (hm : 0 < m) (small : m < 10^131056)
    (either : (¬ ∃ a b : ℕ, a ≠ b ∧ IsTodaPrime m a ∧ IsTodaPrime m b) → A ∣ m ∨ B ∣ m)
    (equiv : ((Finset.range (4*m+2)).filter (fun p =>
      p.Prime ∧ Odd p ∧ p-1 ∣ 4*m ∧ Nat.Coprime p (4*m/(p-1)))).card ≤ 1 ↔
      ¬ ∃ a b : ℕ, a ≠ b ∧ IsTodaPrime m a ∧ IsTodaPrime m b)
    (first : A ∣ m → 10^(16 * (8192 - ((range (4*m+2)).filter (fun p =>
      p.Prime ∧ Odd p ∧ p-1 ∣ 4*m ∧ Nat.Coprime p (4*m/(p-1)))).card)) ≤ m)
    (second : B ∣ m → 10^(26 * (5120 - ((range (4*m+2)).filter (fun p =>
      p.Prime ∧ Odd p ∧ p-1 ∣ 4*m ∧ Nat.Coprime p (4*m/(p-1)))).card)) ≤ m) :
    ∃ a b : ℕ, a ≠ b ∧ IsTodaPrime m a ∧ IsTodaPrime m b := by
  by_contra bad
  have few := equiv.mpr bad
  have bound {d e : ℕ} (he : d ≤ e) (lb : 10^e ≤ m) (interval : m ∈ Set.Ioo 0 (10^d : ℕ)) :
      False := interval.2.not_ge (Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 10) he) lb)
  rcases either bad with h | h
  · have step : 131056 ≤ 16 * (8192 - 1) := by decide
    exact bound (step.trans (Nat.mul_le_mul_left 16 (Nat.sub_le_sub_left few 8192))) (first h) ⟨hm, small⟩
  · have step : 131056 ≤ 26 * (5120 - 1) := by decide
    exact bound (step.trans (Nat.mul_le_mul_left 26 (Nat.sub_le_sub_left few 5120))) (second h) ⟨hm, small⟩

end World

namespace Global
open Finset

/-- Count a cover by two sets of multiples, allowing overlap. -/
theorem bound {A B X : ℕ} (f : ℕ → Prop) [DecidablePred f]
    (cover : ∀ m ∈ Icc 1 X, f m → A ∣ m ∨ B ∣ m)
    (left : 10^131052 * ((Icc 1 X).filter fun m => A ∣ m ∧ f m).card < X)
    (right : 10^133090 * ((Icc 1 X).filter fun m => B ∣ m ∧ f m).card < X) :
    5 * 10^131051 * ((Icc 1 X).filter f).card < X := by
  let S := (Icc 1 X).filter fun m => A ∣ m ∧ f m
  let T := (Icc 1 X).filter fun m => B ∣ m ∧ f m
  have incl : (Icc 1 X).filter f ⊆ S ∪ T := by
    intro m hm
    obtain ⟨hx,hf⟩ := mem_filter.mp hm
    rcases cover m hx hf with ha | hb
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hx,ha,hf⟩))
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hx,hb,hf⟩))
  have count := (card_le_card incl).trans (card_union_le S T)
  have exps : (10 : ℕ)^131052 ≤ 10^133090 :=
    pow_le_pow_right₀ (by decide : 1 ≤ (10 : ℕ)) (by decide : 131052 ≤ 133090)
  have other : 10^131052 * T.card < X :=
    lt_of_le_of_lt (Nat.mul_le_mul_right T.card exps) right
  have scale : (2 : ℕ) * (5 * 10^131051) = 10^131052 := by
    rw [← Nat.mul_assoc, show (2 : ℕ)*5 = 10 by decide, ← pow_succ',
      show (131051 : ℕ)+1 = 131052 by decide]
  apply Nat.lt_of_mul_lt_mul_left (a := 2)
  calc
    _ = 10^131052 * ((Icc 1 X).filter f).card := by rw [← Nat.mul_assoc 2, scale]
    _ ≤ 10^131052 * (S.card + T.card) := Nat.mul_le_mul_left _ count
    _ = 10^131052 * S.card + 10^131052 * T.card := Nat.mul_add _ _ _
    _ < X + X := Nat.add_lt_add left other
    _ = 2*X := (two_mul X).symm

end Global

namespace Toda

open Finset

/-- McKean's Conjecture 1.3 holds on all positive integers having
at most 131056 decimal digits. -/
theorem through {m : ℕ} (hm : 0 < m) (small : m < 10^131056) :
    ∃ a b : ℕ, a ≠ b ∧ IsTodaPrime m a ∧ IsTodaPrime m b :=
  World.pair hm small OMA.R_arxiv_2511_19744_R3.arithmetic_support
    (OMA.R_arxiv_2511_19744_R3.card_le_one_iff_no_pair hm) (Three.forced_size hm) (forced_size hm)

/-- At every positive cutoff the proportion of exceptions is strictly
less than 2 / 10^131052. -/
theorem rare {X : ℕ} (hX : 0 < X) :
    5 * 10^131051 * ((Icc 1 X).filter fun m =>
      ((range (4*m+2)).filter fun p : ℕ => p.Prime ∧ Odd p ∧ p-1 ∣ 4*m ∧
        Nat.Coprime p (4*m/(p-1))).card ≤ 1).card < X := by
  let f := fun m : ℕ => ((range (4*m+2)).filter fun p : ℕ => p.Prime ∧ Odd p ∧
    p-1 ∣ 4*m ∧ Nat.Coprime p (4*m/(p-1))).card ≤ 1
  refine Global.bound f ?_ (Three.density_bound hX le_rfl) (density_bound hX le_rfl)
  intro m h few
  exact OMA.R_arxiv_2511_19744_R3.arithmetic_support ((OMA.R_arxiv_2511_19744_R3.card_le_one_iff_no_pair (mem_Icc.mp h).1).mp few)

end Toda

theorem main : H1 → H2 → OMA.R_arxiv_2511_19744_R3.H3 := by
  intro one two C X₀
  refine ⟨X₀+1, Nat.le_succ _, ?_⟩
  let M : ℕ := 406243367493841979793895954534636025425559608633637293738832341731362624742298325872806776451902486663286021491825599539182945271492445886715200395343320588797926081396575791865631764567287135655578755165
  let f := fun m : ℕ => M ∣ m ∧ ((range (4*m+2)).filter fun p : ℕ =>
    p.Prime ∧ Odd p ∧ p-1 ∣ 4*m ∧ Nat.Coprime p (4*m/(p-1))).card ≤ 1
  have empty : ((Icc 1 (X₀+1)).filter f) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro m h
    obtain ⟨mem,⟨k,rfl⟩,few⟩ := mem_filter.mp h
    have pos : 0 < M*k := (mem_Icc.mp mem).1
    have hk : 0 < k := Nat.pos_of_mul_pos_left pos
    exact (OMA.R_arxiv_2511_19744_R3.card_le_one_iff_no_pair pos).mp few (pointwise one two k hk)
  change C * ((Icc 1 (X₀+1)).filter f).card < X₀+1
  rw [empty,card_empty,Nat.mul_zero]
  exact Nat.succ_pos _

end OMA.R_arxiv_2511_19744_R3_H3_R1
