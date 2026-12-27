import OMAReductions.R_oeis_a351496_R1_H2_R2
import Mathlib

-- Credit: @jmillertasirio
open Finset OMA.S_oeis_a351496 OMA.R_oeis_a351496_R1_H2_R2

-- A live pair consists of the runner-up and the maximum.
private def live (s u : ℕ) : Prop :=
  0 < s ∧ s ≤ u ∧ ∃ p : ℕ, p.Prime ∧ p ∣ u ∧ ¬ p ∣ s

private abbrev Pair := {t : ℕ × ℕ // live t.1 t.2}

-- Carry one prime forward, and introduce a fresh one above the old maximum.
private theorem advance (t : Pair) : ∃ w : Pair,
    w.val.1 = t.val.2 ∧ t.val.2 < w.val.2 ∧
    1 < Nat.gcd w.val.2 t.val.2 ∧ Nat.gcd w.val.2 t.val.1 = 1 := by
  obtain ⟨⟨s, u⟩, hs, hsu, p, hp, hu, hps⟩ := t
  obtain ⟨q, hq, hprime⟩ := Nat.exists_infinite_primes (u + 1)
  have hpos := hs.trans_le hsu
  have hlt : u < p * q := (show u < q from hq).trans_le (Nat.le_mul_of_pos_left q hp.pos)
  have hqu : ¬ q ∣ u := fun h ↦ (Nat.le_of_dvd hpos h).not_gt hq
  have hqs : ¬ q ∣ s := fun h ↦ (Nat.le_of_dvd hs h).not_gt (hsu.trans_lt hq)
  exact ⟨⟨(u, p*q), hpos, hlt.le, q, hprime, dvd_mul_left _ _, hqu⟩, rfl, hlt,
    hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (hpos.trans hlt))
      (Nat.dvd_gcd (dvd_mul_right _ _) hu)),
    Nat.Coprime.mul_left (hp.coprime_iff_not_dvd.mpr hps)
      (hprime.coprime_iff_not_dvd.mpr hqs)⟩

theorem OMA.solution : OMA.R_oeis_a351496_R1_H2_R2.H1 := by
  intro f k hk pos inj rule hprime
  have hs : 0 < second f (k+1) := by
    have aux (i : ℕ) (h : 1 ≤ i) (hi : i ≤ k) (hne : f i ≠ largest f (k+1)) :
        0 < second f (k+1) :=
      (pos i h hi).trans_le (le_sup (f := id)
        (mem_erase.mpr ⟨hne, mem_image_of_mem f (mem_Icc.mpr ⟨h, by omega⟩)⟩))
    by_cases h : f 1 = largest f (k+1)
    · apply aux 2 (by decide) hk
      intro he
      exact (by decide : 1 ≠ 2) (inj 1 2 le_rfl (by omega) (by decide) hk (h.trans he.symm))
    exact aux 1 le_rfl (by omega) h
  have hle : second f (k+1) ≤ largest f (k+1) := sup_mono (erase_subset _ _)
  let start : Pair := ⟨(second f (k+1), largest f (k+1)), hs, hle, hprime⟩
  let a : ℕ → Pair := Nat.rec start (fun _ t ↦ (advance t).choose)
  let g (i : ℕ) := if i ≤ k then f i else (a (i-k)).val.2
  have old (i : ℕ) (h : i ≤ k) : g i = f i := if_pos h
  have hist (i : ℕ) (h : i ≤ k+1) :
      second g i = second f i ∧ largest g i = largest f i := by
    have he : (Icc 1 (i-1)).image g = (Icc 1 (i-1)).image f := by
      apply image_congr
      intro j hj
      have := (mem_Icc.mp hj).2
      exact old j (by omega)
    simp only [second, largest, he, and_self]
  have pair (j : ℕ) : second g (k+j+1) = (a j).val.1 ∧
      largest g (k+j+1) = (a j).val.2 := by
    induction j with
    | zero => exact hist (k+1) le_rfl
    | succ j ih =>
      obtain ⟨he, hlt, _⟩ := (advance (a j)).choose_spec
      have hg : g (k+j+1) = (a (j+1)).val.2 := by
        simp only [g, if_neg (by omega : ¬ k+j+1 ≤ k), show k+j+1-k = j+1 by omega]
      have hl : largest g (k+j+1) < g (k+j+1) := by rw [ih.2, hg]; exact hlt
      have hs' : second g (k+j+1) < g (k+j+1) := by
        rw [ih.1, hg]
        exact (a j).property.2.1.trans_lt hlt
      have hm := move_step (by omega : 1 ≤ k+j+1) hs' hl.ne'
      rw [min_eq_left hl.le, max_eq_right hl.le, ih.2, hg] at hm
      exact ⟨hm.1.trans he.symm, hm.2⟩
  have tail (i : ℕ) (hi : k < i) : largest g i < g i ∧
      1 < Nat.gcd (g i) (largest g i) ∧ Nat.gcd (g i) (second g i) = 1 := by
    obtain ⟨j, rfl⟩ : ∃ j, i = k+j+1 := ⟨i-k-1, by omega⟩
    rw [(pair j).1, (pair j).2]
    have hg : g (k+j+1) = (a (j+1)).val.2 := by
      simp only [g, if_neg (by omega : ¬ k+j+1 ≤ k), show k+j+1-k = j+1 by omega]
    rw [hg]
    exact (advance (a j)).choose_spec.2
  have distinct (i j : ℕ) (hi : 1 ≤ i) (h : i < j) : g i ≠ g j := by
    by_cases hj : j ≤ k
    · rw [old i (by omega), old j hj]
      exact fun e ↦ h.ne (inj i j hi (by omega) (by omega) hj e)
    exact (lt_of_le_of_lt (le_sup (f := id)
      (mem_image_of_mem g (mem_Icc.mpr ⟨hi, by omega⟩))) (tail j (by omega)).1).ne
  refine ⟨g, ⟨?_, ?_, ?_⟩, fun i _ hi ↦ old i hi⟩
  · intro i hi
    by_cases h : i ≤ k
    · rw [old i h]; exact pos i hi h
    exact Nat.pos_of_ne_zero (Nat.ne_of_gt ((Nat.zero_le _).trans_lt (tail i (by omega)).1))
  · intro i hi j hj he
    rcases lt_trichotomy i j with h|h|h
    · exact (distinct i j hi h he).elim
    · exact h
    · exact (distinct j i hj h he.symm).elim
  · intro i hi
    by_cases h : i ≤ k
    · rw [old i h, (hist i (by omega)).1, (hist i (by omega)).2]
      exact rule i hi h
    exact (tail i (by omega)).2
