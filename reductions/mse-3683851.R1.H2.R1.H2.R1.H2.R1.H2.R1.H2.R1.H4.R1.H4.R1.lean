import OMAReductions.R_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1

def H1 : Prop :=
  ∀ n k : ℕ,
    let S := (Finset.range k).filter
      (fun i => ∀ p ∈ (n + i).primeFactors, p < k)
    let A := (Finset.range k).filter Nat.Prime
    (∀ i < k, 1 < n + i ∧ ¬ (n + i).Prime) → k ^ 2 < n →
    30 ≤ k → k ≤ 37 →
    (∃ i ∈ S, (n + i) ∣ (S.erase i).lcm (fun j => max (i - j) (j - i))) →
    S.card ≤ A.card

def H2 : Prop :=
  ∀ n k : ℕ,
    let S := (Finset.range k).filter
      (fun i => ∀ p ∈ (n + i).primeFactors, p < k)
    let A := (Finset.range k).filter Nat.Prime
    (∀ i < k, 1 < n + i ∧ ¬ (n + i).Prime) → k ^ 2 < n →
    38 ≤ k → k ≤ 41 →
    (∃ i ∈ S, (n + i) ∣ (S.erase i).lcm (fun j => max (i - j) (j - i))) →
    S.card ≤ A.card

def H3 : Prop :=
  ∀ n k : ℕ,
    let S := (Finset.range k).filter
      (fun i => ∀ p ∈ (n + i).primeFactors, p < k)
    let A := (Finset.range k).filter Nat.Prime
    (∀ i < k, 1 < n + i ∧ ¬ (n + i).Prime) → k ^ 2 < n →
    42 ≤ k → k ≤ 43 →
    (∃ i ∈ S, (n + i) ∣ (S.erase i).lcm (fun j => max (i - j) (j - i))) →
    S.card ≤ A.card

def H4 : Prop :=
  ∀ n k : ℕ,
    let S := (Finset.range k).filter
      (fun i => ∀ p ∈ (n + i).primeFactors, p < k)
    let A := (Finset.range k).filter Nat.Prime
    (∀ i < k, 1 < n + i ∧ ¬ (n + i).Prime) → k ^ 2 < n →
    44 ≤ k →
    (∃ i ∈ S, (n + i) ∣ (S.erase i).lcm (fun j => max (i - j) (j - i))) →
    0 ∈ S → k - 1 ∈ S → S.card = A.card + 1 → False

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H4 := by
  let smallPrimes (k : ℕ) : Finset ℕ := (Finset.range k).filter Nat.Prime

  let smoothIndices (n k : ℕ) : Finset ℕ :=
    (Finset.range k).filter (fun i => ∀ p ∈ (n + i).primeFactors, p < k)

  let intervalLCM (k : ℕ) : ℕ := (Finset.Icc 1 (k - 1)).lcm id

  let distance (i j : ℕ) : ℕ := max (i - j) (j - i)

  let otherSmooth (n k i : ℕ) : Finset ℕ := (smoothIndices n k).erase i

  let HasAnchor (n k : ℕ) : Prop :=
    ∃ i ∈ smoothIndices n k, (n + i) ∣ (otherSmooth n k i).lcm (distance i)

  have otherSmooth_ne (n k i j : ℕ) (hj : j ∈ otherSmooth n k i) : j ≠ i :=
    (Finset.mem_erase.mp hj).1

  have distance_pos {i j : ℕ} (hne : j ≠ i) : 0 < distance i j := by
    unfold distance
    omega

  have dvd_distance {n i j q : ℕ} (hi : q ∣ n + i) (hj : q ∣ n + j) :
      q ∣ distance i j := by
    by_cases hij : i ≤ j
    · have hd := Nat.dvd_sub hj hi
      rwa [show n + j - (n + i) = distance i j by unfold distance; omega] at hd
    · have hd := Nat.dvd_sub hi hj
      rwa [show n + i - (n + j) = distance i j by unfold distance; omega] at hd

  -- Choose one smooth term of maximal valuation for each small prime.
  -- An excess term is outside the image of this choice.
  have anchor_of_excess (n k : ℕ) (hn : 0 < n)
      (hexcess : (smallPrimes k).card < (smoothIndices n k).card) :
      HasAnchor n k := by
    classical
    have hne := Finset.card_pos.mp (Nat.zero_lt_of_lt hexcess)
    have hmax : ∀ p : ℕ, ∃ j ∈ smoothIndices n k,
        ∀ j' ∈ smoothIndices n k, (n + j').factorization p ≤ (n + j).factorization p :=
      fun p => Finset.exists_max_image _ (fun j => (n + j).factorization p) hne
    choose J hJmem hJmax using hmax
    have hcard : ((smallPrimes k).image J).card < (smoothIndices n k).card :=
      Finset.card_image_le.trans_lt hexcess
    obtain ⟨i, hi, hiJ⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    refine ⟨i, hi, ?_⟩
    have hm : n + i ≠ 0 := by omega
    have hL : (otherSmooth n k i).lcm (distance i) ≠ 0 := by
      rw [ne_eq, Finset.lcm_eq_zero_iff]
      rintro ⟨j, hj, hz⟩
      exact (distance_pos (otherSmooth_ne n k i j hj)).ne' hz
    rw [← Nat.factorization_prime_le_iff_dvd hm hL]
    intro p hp
    by_cases hpi : p ∈ (n + i).primeFactors
    · have hpS : p ∈ smallPrimes k :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((Finset.mem_filter.mp hi).2 p hpi), hp⟩
      have hJi : J p ≠ i := fun he => hiJ (Finset.mem_image.mpr ⟨p, hpS, he⟩)
      have hJother : J p ∈ otherSmooth n k i := Finset.mem_erase.mpr ⟨hJi, hJmem p⟩
      have hdiv : p ^ (n + i).factorization p ∣ distance i (J p) :=
        dvd_distance (Nat.ordProj_dvd _ _)
          ((Nat.pow_dvd_pow p (hJmax p i hi)).trans (Nat.ordProj_dvd _ _))
      exact (hp.pow_dvd_iff_le_factorization hL).mp
        (hdiv.trans (Finset.dvd_lcm (f := distance i) hJother))
    · have hzero : (n + i).factorization p = 0 := by
        rwa [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hpi
      rw [hzero]
      exact Nat.zero_le _

  have lift_subwindow (n k s : ℕ) (A : Finset ℕ)
      (hsub : A ⊆ smoothIndices n (k + 1))
      (hfit : ∀ i ∈ A, s ≤ i ∧ i < s + k)
      (hshort : (smoothIndices (n + s) k).card ≤ (smallPrimes k).card) :
      A.card ≤ (smallPrimes (k + 1)).card := by
    classical
    let B := A.filter (fun i => k ∈ (n + i).primeFactors)
    let C := A.filter (fun i => k ∉ (n + i).primeFactors)
    have hsplit : B.card + C.card = A.card := Finset.card_filter_add_card_filter_not _
    have hC : C.card ≤ (smoothIndices (n + s) k).card := by
      refine Finset.card_le_card_of_injOn (fun i => i - s) ?_ ?_
      · intro i hi
        obtain ⟨hiA, hnot⟩ := Finset.mem_filter.mp hi
        obtain ⟨his, hik⟩ := hfit i hiA
        have he : n + s + (i - s) = n + i := by omega
        change i - s ∈ smoothIndices (n + s) k
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
        intro p hp
        rw [he] at hp
        have hpk := (Finset.mem_filter.mp (hsub hiA)).2 p hp
        have hne : p ≠ k := fun h => hnot (h ▸ hp)
        omega
      · intro i hi j hj he
        have hiA := (Finset.mem_filter.mp hi).1
        have hjA := (Finset.mem_filter.mp hj).1
        have his := (hfit i hiA).1
        have hjs := (hfit j hjA).1
        simp only at he
        omega
    have hπ : (smallPrimes (k + 1)).card = (smallPrimes k).card +
        if k.Prime then 1 else 0 := by
      unfold smallPrimes
      rw [Finset.range_add_one, Finset.filter_insert]
      have hnot : k ∉ (Finset.range k).filter Nat.Prime := by simp
      by_cases hp : k.Prime <;> simp [hp, Finset.card_insert_of_notMem hnot]
    have hB : B.card ≤ if k.Prime then 1 else 0 := by
      by_cases hp : k.Prime
      · rw [if_pos hp]
        apply Finset.card_le_one.mpr
        intro i hi j hj
        obtain ⟨hiA, hip⟩ := Finset.mem_filter.mp hi
        obtain ⟨hjA, hjp⟩ := Finset.mem_filter.mp hj
        obtain ⟨his, hik⟩ := hfit i hiA
        obtain ⟨hjs, hjk⟩ := hfit j hjA
        by_contra hne
        have hkd := dvd_distance (Nat.dvd_of_mem_primeFactors hip) (Nat.dvd_of_mem_primeFactors hjp)
        have hle := Nat.le_of_dvd (distance_pos (Ne.symm hne)) hkd
        unfold distance at hle
        omega
      · rw [if_neg hp]
        have hBempty : B = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi =>
          hp (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hi).2)
        simp [hBempty]
    rw [hπ]
    omega
  intro h1 h2 h3 h4
  have general : ∀ k : ℕ, 30 ≤ k → ∀ n : ℕ, k ^ 2 < n →
      (∀ i < k, 1 < n + i ∧ ¬ (n + i).Prime) →
      (smoothIndices n k).card ≤ (smallPrimes k).card := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk n hn hc
      by_contra h
      have ha := anchor_of_excess n k (by omega) (Nat.lt_of_not_le h)
      apply h
      by_cases h37 : k ≤ 37
      · exact h1 n k hc hn hk h37 ha
      by_cases h41 : k ≤ 41
      · exact h2 n k hc hn (by omega) h41 ha
      by_cases h43 : k ≤ 43
      · exact h3 n k hc hn (by omega) h43 ha
      let t := k - 1
      have ht : t < k := by omega
      have hkt : k = t + 1 := by omega
      have shrink (s : ℕ) (hs : s ≤ 1) (A : Finset ℕ) (hsub : A ⊆ smoothIndices n k)
          (hfit : ∀ i ∈ A, s ≤ i ∧ i < s + t) :
          A.card ≤ (smallPrimes k).card := by
        have htn : t ^ 2 < n + s := by
          have := (Nat.pow_le_pow_left ht.le 2).trans_lt hn
          omega
        have htc : ∀ i < t, 1 < n + s + i ∧ ¬ (n + s + i).Prime := by
          intro i hi
          simpa only [Nat.add_assoc] using hc (s + i) (by omega)
        have hb := ih t ht (by omega) (n + s) htn htc
        rw [hkt] at hsub ⊢
        exact lift_subwindow n t s A hsub hfit hb
      by_cases hleft : 0 ∈ smoothIndices n k
      · by_cases hright : k - 1 ∈ smoothIndices n k
        · let A := (smoothIndices n k).erase (k - 1)
          have hA : A.card ≤ (smallPrimes k).card := by
            apply shrink 0 (by decide) A (Finset.erase_subset _ _)
            intro i hi
            obtain ⟨hne, himem⟩ := Finset.mem_erase.mp hi
            have hik := Finset.mem_range.mp (Finset.mem_filter.mp himem).1
            omega
          have hcard : A.card + 1 = (smoothIndices n k).card := Finset.card_erase_add_one hright
          have hcount : (smoothIndices n k).card = (smallPrimes k).card + 1 := by omega
          exact (h4 n k hc hn (by omega) ha hleft hright hcount).elim
        · apply shrink 0 (by decide) _ Finset.Subset.rfl
          intro i hi
          have hik := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
          have hne : i ≠ k - 1 := fun he => hright (he ▸ hi)
          omega
      · apply shrink 1 (by decide) _ Finset.Subset.rfl
        intro i hi
        have hik := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
        have hne : i ≠ 0 := fun he => hleft (he ▸ hi)
        omega
  exact fun n k hc hn _ hk => general k hk n hn hc

end OMA.R_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1
