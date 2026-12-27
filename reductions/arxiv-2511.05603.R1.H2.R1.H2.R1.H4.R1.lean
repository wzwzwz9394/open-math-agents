import OMAReductions.R_arxiv_2511_05603_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_arxiv_2511_05603_R1_H2_R1_H2_R1_H4_R1

private def squarePrimes (n : ℕ) : Finset ℕ :=
  (Finset.Ioo (n ^ 2) ((n + 1) ^ 2)).filter Nat.Prime

private theorem mem_squarePrimes {n p : ℕ} :
    p ∈ squarePrimes n ↔ p.Prime ∧ p.sqrt = n := by
  simp only [squarePrimes, Finset.mem_filter, Finset.mem_Ioo]
  constructor
  · rintro ⟨⟨hl, hu⟩, hp⟩
    exact ⟨hp, (Nat.eq_sqrt'.2 ⟨hl.le, hu⟩).symm⟩
  · rintro ⟨hp, hs⟩
    obtain ⟨hl, hu⟩ := Nat.eq_sqrt'.1 hs.symm
    have hne : n ^ 2 ≠ p := fun he => Nat.Prime.not_prime_pow le_rfl (he.symm ▸ hp)
    exact ⟨⟨lt_of_le_of_ne hl hne, hu⟩, hp⟩

private noncomputable def bucket (k : ℕ) : ℕ := (Nat.nth Nat.Prime k).sqrt

private theorem primeIndex : StrictMono (Nat.nth Nat.Prime) :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

private theorem bucket_mono : Monotone bucket :=
  fun _ _ h => Nat.sqrt_le_sqrt (primeIndex.monotone h)

private theorem two_indices {n : ℕ} (h : 2 ≤ (squarePrimes n).card) :
    ∃ i j : ℕ, i < j ∧ bucket i = n ∧ bucket j = n := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 h
  obtain ⟨hap, has⟩ := mem_squarePrimes.1 ha
  obtain ⟨hbp, hbs⟩ := mem_squarePrimes.1 hb
  let i := Nat.count Nat.Prime a
  let j := Nat.count Nat.Prime b
  have hi : Nat.nth Nat.Prime i = a := Nat.nth_count hap
  have hj : Nat.nth Nat.Prime j = b := Nat.nth_count hbp
  have hsi : bucket i = n := by simpa only [bucket, hi] using has
  have hsj : bucket j = n := by simpa only [bucket, hj] using hbs
  have hne : i ≠ j := by
    intro he
    exact hab (hi.symm.trans (congrArg (Nat.nth Nat.Prime) he |>.trans hj))
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨i, j, hlt, hsi, hsj⟩
  · exact ⟨j, i, hgt, hsj, hsi⟩

/-- The finite extension through 73728. -/
def H1 : Prop :=
  ∀ n : ℕ, 65536 < n → n ≤ 73728 →
    2 ≤ ((Finset.Ioo (n ^ 2) ((n + 1) ^ 2)).filter Nat.Prime).card

/-- After the cutoff, exclude four consecutive primes with square-root
indices less than n, n, n + 1, and n + 1. -/
def H2 : Prop :=
  ∀ k : ℕ,
    let n := (Nat.nth Nat.Prime (k + 1)).sqrt
    73728 < n →
    (Nat.nth Nat.Prime k).sqrt < n →
    (Nat.nth Nat.Prime (k + 2)).sqrt = n + 1 →
    n + 1 < (Nat.nth Nat.Prime (k + 3)).sqrt

theorem tail_iff : H2 ↔
    ∀ p : ℕ, p.Prime → 73728 < p.sqrt →
    2 ≤ ((Finset.Ioo ((p.sqrt + 1) ^ 2) ((p.sqrt + 2) ^ 2)).filter Nat.Prime).card →
    ∃ q : ℕ, q.Prime ∧ q.sqrt = p.sqrt ∧ q ≠ p := by
  constructor
  · intro hstep p hp hcut hnext
    change (∀ k, 73728 < bucket (k + 1) → bucket k < bucket (k + 1) →
      bucket (k + 2) = bucket (k + 1) + 1 →
      bucket (k + 1) + 1 < bucket (k + 3)) at hstep
    let i := Nat.count Nat.Prime p
    have hi : Nat.nth Nat.Prime i = p := Nat.nth_count hp
    have his : bucket i = p.sqrt := by simp only [bucket, hi]
    have hin : i ≠ 0 := by
      intro he
      have hp2 : p = 2 := by simpa only [he, Nat.nth_prime_zero_eq_two] using hi.symm
      rw [hp2] at hcut
      have hs : Nat.sqrt 2 < 2 := Nat.sqrt_lt'.2 (by decide)
      omega
    let k := i - 1
    have hik : k + 1 = i := by dsimp [k]; omega
    have hcur : bucket (k + 1) = p.sqrt := hik ▸ his
    by_contra hpartner
    have hnot : ∀ j, j ≠ i → bucket j ≠ p.sqrt := by
      intro j hj hroot
      exact hpartner ⟨Nat.nth Nat.Prime j, Nat.prime_nth_prime j, hroot,
        fun he => hj (primeIndex.injective (he.trans hi.symm))⟩
    have hprev : bucket k < p.sqrt := by
      apply lt_of_le_of_ne
      · rw [← his]
        exact bucket_mono (by omega)
      · exact hnot k (by omega)
    have hnext_gt : p.sqrt < bucket (k + 2) := by
      apply lt_of_le_of_ne
      · rw [← his]
        exact bucket_mono (by omega)
      · exact (hnot (k + 2) (by omega)).symm
    have hc : 2 ≤ (squarePrimes (p.sqrt + 1)).card := by
      simpa only [squarePrimes, Nat.add_assoc, Nat.reduceAdd] using hnext
    obtain ⟨j, l, hjl, hj, hl⟩ := two_indices hc
    have hij : i < j := by
      by_contra! h
      have := bucket_mono h
      omega
    have hnext_le : bucket (k + 2) ≤ p.sqrt + 1 := by
      rw [← hj]
      exact bucket_mono (by omega)
    have hthird : bucket (k + 3) ≤ p.sqrt + 1 := by
      rw [← hl]
      exact bucket_mono (by omega)
    have hstep' : bucket (k + 1) + 1 < bucket (k + 3) :=
      hstep k (by rw [hcur]; exact hcut) (by rw [hcur]; exact hprev)
        (by omega)
    omega
  · intro htail
    change ∀ k, 73728 < bucket (k + 1) → bucket k < bucket (k + 1) →
      bucket (k + 2) = bucket (k + 1) + 1 → bucket (k + 1) + 1 < bucket (k + 3)
    intro k hcut hprev hnext
    by_contra! hthird
    let p := Nat.nth Nat.Prime (k + 1)
    let n := bucket (k + 1)
    have hthird' : bucket (k + 3) = n + 1 := by
      have h := bucket_mono (show k + 2 ≤ k + 3 by omega)
      change bucket (k + 2) = n + 1 at hnext
      change bucket (k + 3) ≤ n + 1 at hthird
      omega
    have hcount : 2 ≤ (squarePrimes (n + 1)).card := Finset.one_lt_card.2
      ⟨Nat.nth Nat.Prime (k + 2), mem_squarePrimes.2 ⟨Nat.prime_nth_prime _, hnext⟩,
        Nat.nth Nat.Prime (k + 3), mem_squarePrimes.2 ⟨Nat.prime_nth_prime _, hthird'⟩,
        (primeIndex (by omega)).ne⟩
    have hc : 2 ≤ ((Finset.Ioo ((p.sqrt + 1) ^ 2)
        ((p.sqrt + 2) ^ 2)).filter Nat.Prime).card := by
      simpa only [squarePrimes, p, n, bucket, Nat.add_assoc, Nat.reduceAdd] using hcount
    obtain ⟨q, hq, hroot, hne⟩ := htail p (Nat.prime_nth_prime _) hcut hc
    let j := Nat.count Nat.Prime q
    have hj : Nat.nth Nat.Prime j = q := Nat.nth_count hq
    have hjs : bucket j = n := by simpa only [n, p, bucket, hj] using hroot
    have hjne : j ≠ k + 1 := fun he => hne (hj.symm.trans (congrArg (Nat.nth Nat.Prime) he))
    rcases (show j ≤ k ∨ k + 2 ≤ j by omega) with hlow | hhigh
    · have h := bucket_mono hlow
      change bucket k < n at hprev
      omega
    · have h := bucket_mono hhigh
      omega

theorem main : H1 → H2 → OMA.R_arxiv_2511_05603_R1_H2_R1_H2_R1.H4 := by
  intro hfinite hpattern p hp hn hnext
  by_cases hsmall : p.sqrt ≤ 73728
  · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (hfinite p.sqrt hn hsmall)
    obtain ⟨hap, has⟩ := mem_squarePrimes.1 ha
    obtain ⟨hbp, hbs⟩ := mem_squarePrimes.1 hb
    by_cases he : a = p
    · exact ⟨b, hbp, hbs, fun he' => hab (he.trans he'.symm)⟩
    · exact ⟨a, hap, has, he⟩
  · exact tail_iff.1 hpattern p hp (by omega) hnext

end OMA.R_arxiv_2511_05603_R1_H2_R1_H2_R1_H4_R1
