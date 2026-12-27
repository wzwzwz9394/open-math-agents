import OMAReductions.R_oeis_a334543_R1

/-!
# A fifth-power sieve for prime pairs in progressions

Restrict first to moduli divisible by the gap. At cutoff z keep primes n
whose shift n + 6*k has least prime factor at least z and is below z^5.
It has at most four prime factors counted with multiplicity. An odd count
therefore detects a prime or a product of three primes, including repetitions.

The three inputs concern availability, parity and an ordered triple count.
Together they give at least one prime partner per twelve survivors, and
arbitrarily large witnesses in the original progression. They are estimates
to be proved. In particular the parity estimate is a substantive obstacle.
-/

namespace OMA.R_oeis_a334543_R1_H2_R1

open Finset
open scoped Classical

private theorem coprimeTransport {a b m : ℕ} (h : a ≡ b [MOD m]) (hb : b.Coprime m) :
    a.Coprime m := by
  rw [Nat.coprime_iff_gcd_eq_one, h.gcd_eq]
  exact hb.gcd_eq_one

/-- A prime in the original class above the gap is a unit modulo the gap,
as is its translate. This permits a refinement even when M and h overlap. -/
theorem normalizeGap {M r h : ℕ} (hm : 0 < M) (six : 6 ∣ M) (res : r % 6 = 5)
    (hh : 0 < h) (left : r.Coprime M) (right : (r+h).Coprime M) :
    ∃ s < M*h, s ≡ r [MOD M] ∧ s % 6 = 5 ∧ s.Coprime (M*h) ∧ (s+h).Coprime (M*h) := by
  obtain ⟨p,hp,prime,cong⟩ := Nat.forall_exists_prime_gt_and_modEq h hm.ne' left
  have unit : p.Coprime h :=
    prime.coprime_iff_not_dvd.mpr (fun hd => (Nat.le_of_dvd hh hd).not_gt hp)
  have first := (coprimeTransport cong left).mul_right unit
  have second := (coprimeTransport (cong.add_right h) right).mul_right
    (Nat.coprime_add_self_left.mpr unit)
  have reduce := Nat.mod_modEq p (M*h)
  have original := (reduce.of_dvd (dvd_mul_right M h)).trans cong
  have mod6 : p % (M*h) % 6 = r % 6 := original.of_dvd six
  exact ⟨_,Nat.mod_lt p (Nat.mul_pos hm hh),original,mod6.trans res,
    coprimeTransport reduce first,coprimeTransport (reduce.add_right h) second⟩

private theorem productBound (z : ℕ) (xs : List ℕ) (lo : ∀ x ∈ xs, z ≤ x) :
    z ^ xs.length ≤ xs.prod := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.length_cons, pow_succ', List.prod_cons]
    exact Nat.mul_le_mul (lo a (by simp)) (ih (fun x hx => lo x (by simp [hx])))

/-- The strict upper cutoff also excludes the boundary z^5 when z is prime. -/
theorem oddRough {z y : ℕ} (hz : 2 ≤ z) (hy : 1 < y) (small : y < z^5)
    (rough : z ≤ y.minFac) (odd : y.primeFactorsList.length % 2 = 1) :
    y.Prime ∨ ∃ u v w : ℕ, z ≤ u ∧ u ≤ v ∧ v ≤ w ∧
      u.Prime ∧ v.Prime ∧ w.Prime ∧ y = u*v*w := by
  have prod := Nat.prod_primeFactorsList (show y ≠ 0 by omega)
  have bound (p : ℕ) (hp : p ∈ y.primeFactorsList) : z ≤ p :=
    rough.trans (Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList hp).two_le
      (Nat.dvd_of_mem_primeFactorsList hp))
  have low := productBound z y.primeFactorsList bound
  rw [prod] at low
  have few : y.primeFactorsList.length < 5 := by
    by_contra! h
    exact small.not_ge ((Nat.pow_le_pow_right (by omega : 0 < z) h).trans low)
  rcases (show y.primeFactorsList.length = 1 ∨ y.primeFactorsList.length = 3 by omega) with h | h
  · obtain ⟨p,eq⟩ := List.length_eq_one_iff.mp h
    have hp := Nat.prime_of_mem_primeFactorsList (show p ∈ y.primeFactorsList by simp [eq])
    rw [eq, List.prod_singleton] at prod
    exact Or.inl (prod ▸ hp)
  · obtain ⟨u,v,w,eq⟩ := List.length_eq_three.mp h
    have order := (Nat.primeFactorsList_sorted y).pairwise
    rw [eq, List.pairwise_cons, List.pairwise_cons] at order
    have hu : u ∈ y.primeFactorsList := by simp [eq]
    have hv : v ∈ y.primeFactorsList := by simp [eq]
    have hw : w ∈ y.primeFactorsList := by simp [eq]
    refine Or.inr ⟨u,v,w,bound u hu,order.1 v (by simp),order.2.1 w (by simp),
      Nat.prime_of_mem_primeFactorsList hu,Nat.prime_of_mem_primeFactorsList hv,
      Nat.prime_of_mem_primeFactorsList hw,?_⟩
    simpa [eq, mul_assoc] using prod.symm

/-- The two relative estimates imply a quantitative lower bound on prime partners. -/
theorem extractPairs (S : Finset ℕ) (h z : ℕ) (hz : 2 ≤ z)
    (sifted : ∀ n ∈ S, 1 < n+h ∧ n+h < z^5 ∧ z ≤ (n+h).minFac)
    (parity : S.card ≤ 3 * (S.filter fun n => (n+h).primeFactorsList.length % 2 = 1).card)
    (triples : 4 * (S.filter fun n => ∃ u v w : ℕ, z ≤ u ∧ u ≤ v ∧ v ≤ w ∧
        u.Prime ∧ v.Prime ∧ w.Prime ∧ n+h = u*v*w).card ≤ S.card) :
    S.card ≤ 12 * (S.filter fun n => (n+h).Prime).card := by
  let odd := S.filter fun n => (n+h).primeFactorsList.length % 2 = 1
  let primes := S.filter fun n => (n+h).Prime
  let three := S.filter fun n => ∃ u v w : ℕ, z ≤ u ∧ u ≤ v ∧ v ≤ w ∧
    u.Prime ∧ v.Prime ∧ w.Prime ∧ n+h = u*v*w
  have sub : odd ⊆ primes ∪ three := by
    intro n hn
    obtain ⟨mem,ho⟩ := mem_filter.mp hn
    obtain ⟨hy,small,rough⟩ := sifted n mem
    rcases oddRough hz hy small rough ho with prime | product
    · exact mem_union_left _ (mem_filter.mpr ⟨mem,prime⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem,product⟩)
  have count := (card_le_card sub).trans (card_union_le primes three)
  change S.card ≤ 3 * odd.card at parity
  change 4 * three.card ≤ S.card at triples
  change S.card ≤ 12 * primes.card
  omega

/-- Sieve availability at arbitrarily large cutoffs. -/
def H1 : Prop :=
  ∀ k M r : ℕ, 1 ≤ k → 0 < M → 6 * k ∣ M → r < M → r % 6 = 5 →
    r.Coprime M → (r + 6 * k).Coprime M →
    ∀ B : ℕ, ∃ z ≥ B,
      let S := (range (z^5)).filter fun n =>
        M ≤ n ∧ n % M = r ∧ n.Prime ∧ n + 6 * k < z^5 ∧ z ≤ (n + 6 * k).minFac
      S.Nonempty

/-- At least a third of the survivors have odd total prime multiplicity in the shift. -/
def H2 : Prop :=
  ∀ k M r : ℕ, 1 ≤ k → 0 < M → 6 * k ∣ M → r < M → r % 6 = 5 →
    r.Coprime M → (r + 6 * k).Coprime M →
    ∃ B : ℕ, ∀ z ≥ B,
      let S := (range (z^5)).filter fun n =>
        M ≤ n ∧ n % M = r ∧ n.Prime ∧ n + 6 * k < z^5 ∧ z ≤ (n + 6 * k).minFac
      S.card ≤ 3 * (S.filter fun n => (n + 6 * k).primeFactorsList.length % 2 = 1).card

/-- At most a quarter of the shifts are products of three ordered primes, allowing repeats. -/
def H3 : Prop :=
  ∀ k M r : ℕ, 1 ≤ k → 0 < M → 6 * k ∣ M → r < M → r % 6 = 5 →
    r.Coprime M → (r + 6 * k).Coprime M →
    ∃ B : ℕ, ∀ z ≥ B,
      let S := (range (z^5)).filter fun n =>
        M ≤ n ∧ n % M = r ∧ n.Prime ∧ n + 6 * k < z^5 ∧ z ≤ (n + 6 * k).minFac
      4 * (S.filter fun n => ∃ u v w : ℕ, z ≤ u ∧ u ≤ v ∧ v ≤ w ∧
        u.Prime ∧ v.Prime ∧ w.Prime ∧ n + 6 * k = u*v*w).card ≤ S.card

/-- The estimates yield pairs above any requested lower bound, even after
descending from a refined progression to the one originally specified. -/
theorem pairsAbove (available : H1) (parity : H2) (triples : H3)
    (k : ℕ) (hk : 1 ≤ k) (M r : ℕ) (hm : 0 < M) (six : 6 ∣ M) (res : r % 6 = 5)
    (left : r.Coprime M) (right : (r + 6 * k).Coprime M) (B : ℕ) :
    ∃ n : ℕ, B ≤ n ∧ n % M = r % M ∧ n.Prime ∧ (n + 6 * k).Prime := by
  let h := 6 * k
  have hh : 0 < h := by unfold h; omega
  let N := M * h
  have pos : 0 < N := Nat.mul_pos hm hh
  have divides : 6 * k ∣ N := dvd_mul_left h M
  obtain ⟨s,small,cong,mod6,first,second⟩ := normalizeGap hm six res hh left right
  obtain ⟨b₂,evenBound⟩ := parity k N s hk pos divides small mod6 first second
  obtain ⟨b₃,tripleBound⟩ := triples k N s hk pos divides small mod6 first second
  obtain ⟨z,hz,nonempty⟩ := available k N s hk pos divides small mod6 first second
    (max (max b₂ b₃) (max 2 (B+h)))
  let S := (range (z^5)).filter fun n =>
    N ≤ n ∧ n % N = s ∧ n.Prime ∧ n+h < z^5 ∧ z ≤ (n+h).minFac
  have sifted (n : ℕ) (hn : n ∈ S) : 1 < n+h ∧ n+h < z^5 ∧ z ≤ (n+h).minFac := by
    obtain ⟨_,_,_,prime,bounds⟩ := mem_filter.mp hn
    exact ⟨prime.one_lt.trans_le (Nat.le_add_right n h),bounds⟩
  have count := extractPairs S h z (by omega) sifted (evenBound z (by omega))
    (tripleBound z (by omega))
  have positive : 0 < S.card := card_pos.mpr nonempty
  obtain ⟨n,hn⟩ := card_pos.mp (show 0 < (S.filter fun n => (n+h).Prime).card by omega)
  obtain ⟨mem,prime'⟩ := mem_filter.mp hn
  obtain ⟨_,_,modN,prime,_,rough⟩ := mem_filter.mp mem
  have high := rough.trans (Nat.minFac_le (by omega : 0 < n+h))
  have toS : n ≡ s [MOD N] := modN.trans (Nat.mod_eq_of_lt small).symm
  exact ⟨n,by omega,(toS.of_dvd (dvd_mul_right M h)).trans cong,prime,prime'⟩

theorem main : H1 → H2 → H3 → OMA.R_oeis_a334543_R1.H2 := by
  intro available parity triples k hk M r hm six res left right
  exact pairsAbove available parity triples k hk M r hm six res left right M

end OMA.R_oeis_a334543_R1_H2_R1
