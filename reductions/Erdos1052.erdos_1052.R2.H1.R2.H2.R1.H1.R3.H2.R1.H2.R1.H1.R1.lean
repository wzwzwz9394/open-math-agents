import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R3_H2_R1_H2_R1

-- Credit: @ywy0728qq-eng
/-
For a unitary perfect n put F(q) = 1 + q^v_q(n) for each prime q dividing n.
We count three exceptional sets of odd primes in terms of the factors F(q).

* A prime divides two different factors.
* A prime square divides a factor from 2 or from an odd exponent.
* A prime square divides a factor from an odd base with even exponent,
  and a second odd prime divides that same factor.

Outside these three sets a repeated prime p has a unique source q, and
F(q) = 2 p^v_p(n). Thus each nonexceptional block x has the successor
2x-1, itself a square block. No three successive blocks can all be squares:
if x = a^2 > 1, then 4x-3 lies strictly between (2a-1)^2 and (2a)^2.
Consequently every block is at distance at most two from an exception.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R3_H2_R1_H2_R1_H1_R1

open Finset OMA.R_Erdos1052_erdos_1052_R2

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    let P := n.primeFactors
    let F := fun q : ℕ => 1 + q ^ n.factorization q
    ((P.erase 2).filter (fun p =>
      ∃ q ∈ P, ∃ r ∈ P, q ≠ r ∧ p ∣ F q ∧ p ∣ F r)).card ≤ A

def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    let P := n.primeFactors
    let F := fun q : ℕ => 1 + q ^ n.factorization q
    ((P.erase 2).filter (fun p =>
      ∃ q ∈ P, (q = 2 ∨ ¬Even (n.factorization q)) ∧ p^2 ∣ F q)).card ≤ B

def H3 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    let P := n.primeFactors
    let F := fun q : ℕ => 1 + q ^ n.factorization q
    ((P.erase 2).filter (fun p =>
      ∃ q ∈ P, q ≠ 2 ∧ Even (n.factorization q) ∧ p^2 ∣ F q ∧
        ∃ r ∈ (F q).primeFactors, r ≠ 2 ∧ r ≠ p)).card ≤ C

/-- No pair of squares above one can occur two successor steps apart. -/
theorem square_gap (a b : ℕ) (ha : 1 < a^2) (he : b^2 + 3 = 4*a^2) : False := by
  have ha' : 1 < a := by
    by_contra! h
    exact (not_le_of_gt ha) ((Nat.pow_le_pow_left h 2).trans_eq (one_pow 2))
  by_cases h : 2*a ≤ b
  · have hsq := Nat.pow_le_pow_left h 2
    nlinarith
  · have h' : b+1 ≤ 2*a := by omega
    obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ 2*a)
    have hbc : b ≤ c := by omega
    have hsq := Nat.pow_le_pow_left hbc 2
    have ht : (2*a)^2 = (1+c)^2 := by rw [hc]
    nlinarith

theorem cover_by_exceptions (X E : Finset ℕ) (hX : ∀ x ∈ X, 1 < x)
    (step : ∀ x ∈ X, x ∉ E → ∃ y ∈ X, y+1 = 2*x ∧ ∃ a : ℕ, y = a^2) :
    X.card ≤ 3 * E.card := by
  let g := fun x : ℕ => (x+1)/2
  have sub : X ⊆ E ∪ E.image g ∪ (E.image g).image g := by
    intro x hx
    by_cases xe : x ∈ E
    · exact mem_union_left _ (mem_union_left _ xe)
    obtain ⟨y, hy, ey, a, ha⟩ := step x hx xe
    have gy : g y = x := by dsimp [g]; omega
    by_cases ye : y ∈ E
    · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨y, ye, gy⟩))
    obtain ⟨z, hz, ez, _⟩ := step y hy ye
    have ze : z ∈ E := by
      by_contra hze
      obtain ⟨w, _, ew, b, hb⟩ := step z hz hze
      have := hX y hy
      exact square_gap a b (by omega) (by omega)
    have gz : g z = y := by dsimp [g]; omega
    exact mem_union_right _ (mem_image.mpr ⟨y, mem_image.mpr ⟨z, ze, gz⟩, gy⟩)
  have h₁ := (card_le_card sub).trans (card_union_le ..)
  have h₂ := card_union_le E (E.image g)
  have h₃ : (E.image g).card ≤ E.card := card_image_le
  have h₄ : ((E.image g).image g).card ≤ (E.image g).card := card_image_le
  omega

/-- One plus the square of an odd number has valuation exactly one at 2. -/
theorem one_add_square_two (a : ℕ) (ha : Odd a) : (1+a^2).factorization 2 = 1 := by
  obtain ⟨t, ht⟩ := ha
  let u := 2*(t*t+t)+1
  have hu : ¬2 ∣ u := by dsimp [u]; omega
  have e : 1+a^2 = 2*u := by rw [ht]; dsimp [u]; ring
  rw [e, Nat.factorization_mul (by decide : (2:ℕ) ≠ 0) (by dsimp [u]; omega),
    Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hu,
    Nat.prime_two.factorization, Finsupp.single_apply, if_pos rfl, add_zero]

/-- For a nonexceptional p, valuation conservation and the absence of
other odd divisors identify the source block exactly. -/
theorem square_source {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hne : p ≠ 2) (he : n.factorization p ≠ 1) :
    let P := n.primeFactors
    let F := fun q : ℕ => 1 + q ^ n.factorization q
    (¬ ∃ q ∈ P, ∃ r ∈ P, q ≠ r ∧ p ∣ F q ∧ p ∣ F r) →
    (¬ ∃ q ∈ P, (q = 2 ∨ ¬Even (n.factorization q)) ∧ p^2 ∣ F q) →
    (¬ ∃ q ∈ P, q ≠ 2 ∧ Even (n.factorization q) ∧ p^2 ∣ F q ∧
        ∃ r ∈ (F q).primeFactors, r ≠ 2 ∧ r ≠ p) →
    ∃ q ∈ P, q ≠ 2 ∧ n.factorization q ≠ 1 ∧ F q = 2*p^n.factorization p ∧
      ∃ a : ℕ, q^n.factorization q = a^2 := by
  intro P F hA hB hC
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpn := Nat.dvd_of_mem_primeFactors hp
  have hp2 : 2 ≤ n.factorization p := by
    have := hpp.factorization_pos_of_dvd hn.2.ne' hpn
    omega
  have hpnot : ¬p ∣ 2 := fun d =>
    hne ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp d)
  have hf (q : ℕ) : F q ≠ 0 := by dsimp [F]; omega
  have prod : (∏ q ∈ P, F q) = 2*n :=
    (sum_udiv_eq_prod hn.2.ne').symm.trans (sum_udiv_of_isUnitaryPerfect hn).2
  have hdiv : p ∣ (∏ q ∈ P, F q) := by
    rw [prod]
    exact dvd_mul_of_dvd_right hpn _
  obtain ⟨q, hq, hd⟩ := (hpp.prime.dvd_finsetProd_iff _).mp hdiv
  have val : n.factorization p = (F q).factorization p := by
    calc
      _ = (2*n).factorization p := by
        rw [Nat.factorization_mul (by decide : (2:ℕ) ≠ 0) hn.2.ne', Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd hpnot, zero_add]
      _ = ∑ r ∈ P, (F r).factorization p := by
        rw [← prod, Nat.factorization_prod_apply (fun r _ => hf r)]
      _ = _ := by
        apply sum_eq_single q
        · intro r hr hrq
          exact Nat.factorization_eq_zero_of_not_dvd
            (fun d => hA ⟨q, hq, r, hr, Ne.symm hrq, hd, d⟩)
        · exact fun h => (h hq).elim
  have sqdvd : p^2 ∣ F q :=
    (hpp.pow_dvd_iff_le_factorization (hf q)).mpr (val ▸ hp2)
  have q2 : q ≠ 2 := fun e => hB ⟨q, hq, Or.inl e, sqdvd⟩
  have qev : Even (n.factorization q) := by
    by_contra h
    exact hB ⟨q, hq, Or.inr h, sqdvd⟩
  have no_other : ¬ ∃ r ∈ (F q).primeFactors, r ≠ 2 ∧ r ≠ p :=
    fun h => hC ⟨q, hq, q2, qev, sqdvd, h⟩
  have prime := Nat.prime_of_mem_primeFactors (show q ∈ n.primeFactors from hq)
  obtain ⟨k, hk⟩ := qev
  have sq : q^n.factorization q = (q^k)^2 := by rw [hk, pow_add, sq]
  have odd : Odd (q^k) := (prime.odd_of_ne_two q2).pow
  have two : (F q).factorization 2 = 1 := by
    dsimp [F]
    rw [sq]
    exact one_add_square_two _ odd
  have supp : (F q).primeFactors = {2, p} := by
    ext r
    constructor
    · intro hr
      by_cases h : r = 2
      · exact mem_insert.mpr (Or.inl h)
      have e : r = p := by
        by_contra ne
        exact no_other ⟨r, hr, h, ne⟩
      exact mem_insert.mpr (Or.inr (mem_singleton.mpr e))
    · intro hr
      rcases mem_insert.mp hr with h | h
      · rw [h, ← Nat.support_factorization, Finsupp.mem_support_iff, two]
        decide
      · rw [mem_singleton.mp h]
        exact Nat.mem_primeFactors.mpr ⟨hpp, hd, hf q⟩
  have exactF := prod_primeFactors_pow_self (hf q)
  rw [supp, prod_insert (by simp [Ne.symm hne] : (2:ℕ) ∉ ({p} : Finset ℕ)),
    prod_singleton, two, pow_one, ← val] at exactF
  exact ⟨q, hq, q2, by omega, exactF.symm, q^k, sq⟩

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R3_H2_R1_H2_R1.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩ ⟨C, hC⟩
  refine ⟨3*(A+B+C), ?_⟩
  intro n hn hfour
  let P := n.primeFactors
  let V := fun p : ℕ => p ^ n.factorization p
  let F := fun p : ℕ => 1 + V p
  let R := P.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  let D := (P.erase 2).filter (fun p =>
    ∃ q ∈ P, ∃ r ∈ P, q ≠ r ∧ p ∣ F q ∧ p ∣ F r)
  let I := (P.erase 2).filter (fun p =>
    ∃ q ∈ P, (q = 2 ∨ ¬Even (n.factorization q)) ∧ p^2 ∣ F q)
  let J := (P.erase 2).filter (fun p =>
    ∃ q ∈ P, q ≠ 2 ∧ Even (n.factorization q) ∧ p^2 ∣ F q ∧
      ∃ r ∈ (F q).primeFactors, r ≠ 2 ∧ r ≠ p)
  let E := (D ∪ I ∪ J).image V
  have hE : E.card ≤ A+B+C := by
    apply card_image_le.trans
    apply (card_union_le ..).trans
    exact Nat.add_le_add ((card_union_le ..).trans
      (Nat.add_le_add (hA n hn hfour) (hB n hn hfour))) (hC n hn hfour)
  have info (p : ℕ) (hp : p ∈ R) : 1 < V p ∧ (V p).primeFactors = {p} := by
    have hm : p ∈ n.primeFactors := (mem_filter.mp hp).1
    have prime := Nat.prime_of_mem_primeFactors hm
    have ne := (prime.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hm)).ne'
    exact ⟨Nat.one_lt_pow ne prime.one_lt, Nat.primeFactors_prime_pow ne prime⟩
  have inj : Set.InjOn V ↑R := by
    intro p hp q hq he
    have := congrArg Nat.primeFactors he
    rw [(info p hp).2, (info q hq).2] at this
    simpa using this
  have big : ∀ x ∈ R.image V, 1 < x := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    exact (info p hp).1
  change R.card ≤ _
  rw [← card_image_of_injOn inj]
  apply le_trans _ (Nat.mul_le_mul_left 3 hE)
  apply cover_by_exceptions _ _ big
  intro x hx hne
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
  obtain ⟨hm, h2, he⟩ := mem_filter.mp hp
  have hp' : p ∈ P.erase 2 := mem_erase.mpr ⟨h2, hm⟩
  have out : p ∉ D ∪ I ∪ J := fun h => hne (mem_image.mpr ⟨p, h, rfl⟩)
  have d : p ∉ D := fun h => out (mem_union_left _ (mem_union_left _ h))
  have i : p ∉ I := fun h => out (mem_union_left _ (mem_union_right _ h))
  have j : p ∉ J := fun h => out (mem_union_right _ h)
  obtain ⟨q, hq, q2, q1, eq, sq⟩ := square_source hn hm h2 he
    (fun h => d (mem_filter.mpr ⟨hp', h⟩))
    (fun h => i (mem_filter.mpr ⟨hp', h⟩))
    (fun h => j (mem_filter.mpr ⟨hp', h⟩))
  have qr : q ∈ R := mem_filter.mpr ⟨hq, q2, q1⟩
  refine ⟨V q, mem_image.mpr ⟨q, qr, rfl⟩, ?_, sq⟩
  rw [add_comm]
  exact eq

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R3_H2_R1_H2_R1_H1_R1
