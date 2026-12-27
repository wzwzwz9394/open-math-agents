import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R3_H2_R1_H2_R1_H2_R1

-- Credit: @ywy0728qq-eng
/-
Let T and R be the simple and repeated odd primes of n. We have to
count the p in T for which p+1 is hit by some member of R.

First retain at least half the rows, with no p dividing another row r+1:
the least p can hit at most one row by the product formula, and cannot
be hit by a larger odd prime. On this independent set take a minimal
cover by columns q in R. Every column has a private row f(q), so the
divisibility matrix on the chosen rows and columns is the identity.

H1 bounds one column only for high valuations. H2 and H3 concern only
these identity submatrices. The product formula either puts the whole
q-power into the private row or forces a second source outside all the
private rows. No sum of the repeated exponents needs to be bounded.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R3_H2_R1_H2_R1_H2_R1_H1_R1

open Finset OMA.R_Erdos1052_erdos_1052_R2

def H1 : Prop :=
  ∃ L A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    let T := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    ∀ q ∈ n.primeFactors, q ≠ 2 → L < n.factorization q →
      ∀ W ⊆ T, (∀ p ∈ W, q ∣ p+1) → (∀ p ∈ W, ∀ r ∈ W, ¬ p ∣ r+1) → W.card ≤ A

def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    let T := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q)
    ∀ Q ⊆ R, ∀ f : ℕ → ℕ,
      (∀ q ∈ Q, f q ∈ T ∧ ∀ s ∈ Q, (¬ f s ∣ f q + 1) ∧ (s ∣ f q + 1 ↔ s = q)) →
      (∀ q ∈ Q, q ^ n.factorization q ∣ f q + 1) → Q.card ≤ B

def H3 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    let T := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q)
    ∀ Q ⊆ R, ∀ f : ℕ → ℕ,
      (∀ q ∈ Q, f q ∈ T ∧ ∀ s ∈ Q, (¬ f s ∣ f q + 1) ∧ (s ∣ f q + 1 ↔ s = q)) →
      (∀ q ∈ Q, (¬ q ^ n.factorization q ∣ f q + 1) ∧
        ∃ r ∈ n.primeFactors, q ∣ 1 + r ^ n.factorization r ∧ ∀ s ∈ Q, r ≠ f s) →
      Q.card ≤ C

/-- Greedily keep a row and remove at most one other row. -/
theorem independent_half (T : Finset ℕ)
    (odd : ∀ p ∈ T, Odd p) (big : ∀ p ∈ T, 1 < p)
    (one : ∀ p ∈ T, (T.filter (fun r => p ∣ r+1)).card ≤ 1) (P : Finset ℕ) :
    P ⊆ T → ∃ W ⊆ P, P.card ≤ 2 * W.card ∧ ∀ p ∈ W, ∀ r ∈ W, ¬ p ∣ r+1 := by
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    intro sub
    by_cases h : P.Nonempty
    · let x := P.min' h
      have hx : x ∈ P := P.min'_mem h
      let D := insert x (T.filter (fun r => x ∣ r+1))
      have dx : x ∈ D := mem_insert_self _ _
      have dc : D.card ≤ 2 :=
        (card_insert_le ..).trans (Nat.add_le_add_right (one x (sub hx)) 1)
      have sm : P \ D ⊂ P :=
        (ssubset_iff_of_subset sdiff_subset).mpr ⟨x, hx, fun hm => (mem_sdiff.mp hm).2 dx⟩
      obtain ⟨W, hw, size, ind⟩ := ih (P \ D) sm (Subset.trans sdiff_subset sub)
      have xp : x ∉ W := fun h' => (mem_sdiff.mp (hw h')).2 dx
      have wp : W ⊆ P := Subset.trans hw sdiff_subset
      refine ⟨insert x W, insert_subset hx wp, ?_, ?_⟩
      · have inc : P ⊆ (P \ D) ∪ D := by
          intro p hp
          by_cases hd : p ∈ D
          · exact mem_union_right _ hd
          · exact mem_union_left _ (mem_sdiff.mpr ⟨hp, hd⟩)
        have := (card_le_card inc).trans (card_union_le ..)
        rw [card_insert_of_notMem xp]
        omega
      · intro p hp r hr hd
        rcases mem_insert.mp hp with hpx | hp
        · subst p
          rcases mem_insert.mp hr with hrx | hr
          · subst r
            have d : x ∣ 1 := (Nat.dvd_add_right (dvd_refl x)).mp hd
            exact (not_le_of_gt (big x (sub hx))) (Nat.le_of_dvd (by decide) d)
          · exact (mem_sdiff.mp (hw hr)).2
              (mem_insert_of_mem (mem_filter.mpr ⟨sub (wp hr), hd⟩))
        · rcases mem_insert.mp hr with hrx | hr
          · subst r
            have less : x < p := lt_of_le_of_ne (P.min'_le _ (wp hp))
              (fun e => xp (e.symm ▸ hp))
            have le := Nat.le_of_dvd (by omega : 0 < x+1) hd
            obtain ⟨a, ha⟩ := odd x (sub hx)
            obtain ⟨b, hb⟩ := odd p (sub (wp hp))
            omega
          · exact ind p hp r hr hd
    · have e : P = ∅ := not_nonempty_iff_eq_empty.mp h
      subst P
      exact ⟨∅, Subset.rfl, by simp, by simp⟩

/-- A minimal subcover has a private row for every chosen column. -/
theorem private_cover (W R : Finset ℕ) (cover : ∀ p ∈ W, ∃ q ∈ R, q ∣ p+1) :
    ∃ Q ⊆ R, (∀ p ∈ W, ∃ q ∈ Q, q ∣ p+1) ∧
      ∃ f : ℕ → ℕ, ∀ q ∈ Q, f q ∈ W ∧ ∀ s ∈ Q, (s ∣ f q + 1 ↔ s = q) := by
  let C := R.powerset.filter (fun Q : Finset ℕ => ∀ p ∈ W, ∃ q ∈ Q, q ∣ p+1)
  have cr : R ∈ C := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, cover⟩
  obtain ⟨Q, hQ, least⟩ := C.exists_min_image Finset.card ⟨R, cr⟩
  obtain ⟨sub, hit⟩ := mem_filter.mp hQ
  have qr := mem_powerset.mp sub
  have witness : ∀ q ∈ Q, ∃ p ∈ W, ∀ s ∈ Q, (s ∣ p+1 ↔ s = q) := by
    intro q hq
    have miss : ¬ ∀ p ∈ W, ∃ r ∈ Q.erase q, r ∣ p+1 := by
      intro hc
      have h := least (Q.erase q)
        (mem_filter.mpr ⟨mem_powerset.mpr (Subset.trans (erase_subset _ _) qr), hc⟩)
      exact (not_le_of_gt (card_erase_lt_of_mem hq)) h
    push Not at miss
    obtain ⟨p, hp, no⟩ := miss
    have only (r : ℕ) (hr : r ∈ Q) (div : r ∣ p+1) : r = q := by
      by_contra ne
      exact no r (mem_erase.mpr ⟨ne, hr⟩) div
    obtain ⟨r, hr, hd⟩ := hit p hp
    refine ⟨p, hp, fun s hs => ⟨only s hs, ?_⟩⟩
    intro eq
    rw [eq, ← only r hr hd]
    exact hd
  choose! f hf using witness
  exact ⟨Q, qr, hit, f, hf⟩

/-- The valuation of an odd prime is distributed among all source factors. -/
theorem balance {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h2 : q ≠ 2) :
    (∑ r ∈ n.primeFactors, (1 + r ^ n.factorization r).factorization q) =
      n.factorization q := by
  have nz : ∀ r ∈ n.primeFactors, 1 + r ^ n.factorization r ≠ 0 := by
    intro r _
    omega
  have prod : (∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r)) = 2*n :=
    (sum_udiv_eq_prod hn.2.ne').symm.trans (sum_udiv_of_isUnitaryPerfect hn).2
  rw [← Nat.factorization_prod_apply nz, prod,
    Nat.factorization_mul (by decide : (2:ℕ) ≠ 0) hn.2.ne', Finsupp.add_apply,
    Nat.prime_two.factorization, Finsupp.single_apply, if_neg (Ne.symm h2), zero_add]

theorem column_bound {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q.Prime) (h2 : q ≠ 2) (W : Finset ℕ)
    (rows : W ⊆ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)) (hits : ∀ p ∈ W, q ∣ p+1) :
    W.card ≤ n.factorization q := by
  calc
    W.card = ∑ _ ∈ W, 1 := by simp
    _ ≤ ∑ p ∈ W, (1 + p ^ n.factorization p).factorization q := by
      apply sum_le_sum
      intro p hp
      rw [(mem_filter.mp (rows hp)).2.2, pow_one, add_comm]
      exact hq.factorization_pos_of_dvd (by omega) (hits p hp)
    _ ≤ ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization q :=
      sum_le_sum_of_subset_of_nonneg (fun _ h => (mem_filter.mp (rows h)).1)
        (fun _ _ _ => Nat.zero_le _)
    _ = n.factorization q := balance hn h2

/-- A private row not receiving the entire power needs an external source. -/
theorem other_source {n q p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q.Prime) (h2 : q ≠ 2) (hp : p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1))
    (small : ¬ q ^ n.factorization q ∣ p+1) :
    ∃ r ∈ n.primeFactors, q ∣ 1 + r ^ n.factorization r ∧ r ≠ p := by
  by_contra absent
  apply small
  apply (hq.pow_dvd_iff_le_factorization (by omega : p+1 ≠ 0)).mpr
  have only : (∑ r ∈ n.primeFactors, (1 + r ^ n.factorization r).factorization q) =
      (1 + p ^ n.factorization p).factorization q := by
    apply sum_eq_single p
    · intro r hr ne
      exact Nat.factorization_eq_zero_of_not_dvd (fun h => absent ⟨r, hr, h, ne⟩)
    · exact fun h => (h (mem_filter.mp hp).1).elim
  rw [balance hn h2, (mem_filter.mp hp).2.2, pow_one, add_comm] at only
  exact only.le

/-- Odd factors outside the simple support are repeated factors of n. -/
theorem repeated_hit {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)) (hq : q ∈ (p+1).primeFactors)
    (h2 : q ≠ 2) (out : q ∉ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)) :
    q ∈ n.primeFactors.filter (fun r => r ≠ 2 ∧ 2 ≤ n.factorization r) := by
  let F := fun r : ℕ => 1 + r ^ n.factorization r
  have prod : (∏ r ∈ n.primeFactors, F r) = 2*n :=
    (sum_udiv_eq_prod hn.2.ne').symm.trans (sum_udiv_of_isUnitaryPerfect hn).2
  have dvd : F p ∣ 2*n := by
    rw [← prod]
    exact dvd_prod_of_mem F (mem_filter.mp hp).1
  have prime := Nat.prime_of_mem_primeFactors hq
  have eq : F p = p+1 := by dsimp [F]; rw [(mem_filter.mp hp).2.2, pow_one, add_comm]
  rw [eq] at dvd
  have dn : q ∣ n := (prime.dvd_mul.mp ((Nat.dvd_of_mem_primeFactors hq).trans dvd)).resolve_left
    (fun d => h2 ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp d))
  have qm : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨prime, dn, hn.2.ne'⟩
  have pos := prime.factorization_pos_of_dvd hn.2.ne' dn
  have ne : n.factorization q ≠ 1 := fun e => out (mem_filter.mpr ⟨qm, h2, e⟩)
  exact mem_filter.mpr ⟨qm, h2, by omega⟩

set_option maxHeartbeats 1300000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R3_H2_R1_H2_R1_H2_R1.H1 := by
  rintro ⟨L, A, hA⟩ ⟨B, hB⟩ ⟨C, hC⟩
  refine ⟨2 * ((B+C) * max L A), ?_⟩
  intro n hn hfour T
  let R := n.primeFactors.filter (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q)
  let P := T.filter (fun p => ∃ q ∈ (p+1).primeFactors, q ≠ 2 ∧ q ∉ T)
  have prime (p : ℕ) (hp : p ∈ T) := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
  have one (p : ℕ) (hp : p ∈ T) : (T.filter (fun r => p ∣ r+1)).card ≤ 1 := by
    have h := OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R3_H2_R1_H2_R1_H2_R1.count_hits hn {p} (singleton_subset_iff.mpr hp)
    simpa [T] using h
  obtain ⟨W, wp, many, ind⟩ := independent_half T
    (fun p hp => (prime p hp).odd_of_ne_two (mem_filter.mp hp).2.1)
    (fun p hp => (prime p hp).one_lt) one P (filter_subset _ _)
  have wt : W ⊆ T := Subset.trans wp (filter_subset _ _)
  have cover : ∀ p ∈ W, ∃ q ∈ R, q ∣ p+1 := by
    intro p hp
    obtain ⟨ht, q, hq, h2, out⟩ := mem_filter.mp (wp hp)
    exact ⟨q, repeated_hit hn ht hq h2 out, Nat.dvd_of_mem_primeFactors hq⟩
  obtain ⟨Q, qr, hit, f, privateRow⟩ := private_cover W R cover
  let U := Q.filter (fun q => q ^ n.factorization q ∣ f q + 1)
  let V := Q.filter (fun q => ¬ q ^ n.factorization q ∣ f q + 1)
  have block (D : Finset ℕ) (sub : D ⊆ Q) :
      ∀ q ∈ D, f q ∈ T ∧ ∀ s ∈ D, (¬ f s ∣ f q + 1) ∧ (s ∣ f q + 1 ↔ s = q) := by
    intro q hq
    obtain ⟨hw, only⟩ := privateRow q (sub hq)
    exact ⟨wt hw, fun s hs => ⟨ind _ (privateRow s (sub hs)).1 _ hw, only s (sub hs)⟩⟩
  have uq : U ⊆ Q := filter_subset _ _
  have vq : V ⊆ Q := filter_subset _ _
  have ub : U.card ≤ B :=
    hB n hn hfour U (Subset.trans uq qr) f (block U uq) (fun _ h => (mem_filter.mp h).2)
  have vb : V.card ≤ C := by
    apply hC n hn hfour V (Subset.trans vq qr) f (block V vq)
    intro q hq
    have small := (mem_filter.mp hq).2
    have qm := mem_filter.mp (qr (vq hq))
    obtain ⟨r, hr, div, ne⟩ := other_source hn (Nat.prime_of_mem_primeFactors qm.1)
      qm.2.1 (wt (privateRow q (vq hq)).1) small
    refine ⟨small, r, hr, div, ?_⟩
    intro s hs eq
    have he : q ∣ f s + 1 := by
      rw [eq, (mem_filter.mp (wt (privateRow s (vq hs)).1)).2.2, pow_one, add_comm] at div
      exact div
    have same : q = s := ((privateRow s (vq hs)).2 q (vq hq)).mp he
    exact ne (eq.trans (congrArg f same.symm))
  have size : Q.card ≤ B + C := by
    have both : Q ⊆ U ∪ V := by
      intro q hq
      by_cases h : q ^ n.factorization q ∣ f q + 1
      · exact mem_union_left _ (mem_filter.mpr ⟨hq, h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hq, h⟩)
    exact (card_le_card both).trans ((card_union_le ..).trans (Nat.add_le_add ub vb))
  let D := fun q : ℕ => W.filter (fun p => q ∣ p+1)
  have cols (q : ℕ) (hq : q ∈ Q) : (D q).card ≤ max L A := by
    obtain ⟨hm, h2, _⟩ := mem_filter.mp (qr hq)
    have dw : D q ⊆ W := filter_subset _ _
    have dt : D q ⊆ T := Subset.trans dw wt
    have hd : ∀ p ∈ D q, q ∣ p+1 := fun _ h => (mem_filter.mp h).2
    by_cases low : n.factorization q ≤ L
    · exact (column_bound hn (Nat.prime_of_mem_primeFactors hm) h2 _ dt hd).trans
        (low.trans (le_max_left _ _))
    · exact (hA n hn hfour q hm h2 (by omega) (D q) dt hd
        (fun p hp r hr => ind p (dw hp) r (dw hr))).trans (le_max_right _ _)
  have union : W ⊆ Q.biUnion D := by
    intro p hp
    obtain ⟨q, hq, hd⟩ := hit p hp
    exact mem_biUnion.mpr ⟨q, hq, mem_filter.mpr ⟨hp, hd⟩⟩
  exact many.trans (Nat.mul_le_mul_left 2 ((card_le_card union).trans
    ((card_biUnion_le_card_mul Q D _ cols).trans (Nat.mul_le_mul_right _ size))))

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R3_H2_R1_H2_R1_H2_R1_H1_R1
