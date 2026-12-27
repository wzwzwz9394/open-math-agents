import OMAReductions.R_Erdos428_erdos_428_R1

/-!
# Translating one interval of primes to build finite packings

Use even centers 2B. Keep only offsets at most B, but test their
prefix counts through 4B. Moving the center to 2C preserves every
retained offset if the primes in [B, 2B) stay prime under the shift.
For larger prefixes it suffices to test scales 4B, 8B, 16B, ... up to C.
Each reflected block at these scales lies beyond every previous center.
-/

namespace OMA.R_Erdos428_erdos_428_R1_H1_R1

open Finset Nat

private def kept (t : Finset ℕ) (B x : ℕ) : Finset ℕ :=
  (Icc 1 (min x B)).filter fun a => ∀ n ∈ t, a < n → (n - a).Prime

private lemma scale {B z : ℕ} (hb : 0 < B) (hz : 4 * B ≤ z) :
    ∃ j : ℕ, 4 * B * 2 ^ j ≤ z ∧ z < 2 * (4 * B * 2 ^ j) := by
  induction z using Nat.strong_induction_on with
  | h z ih =>
    by_cases h : 4 * B ≤ z / 2
    · obtain ⟨j, lo, hi⟩ := ih (z / 2) (by omega) h
      refine ⟨j + 1, ?_⟩
      rw [pow_succ, ← mul_assoc]
      omega
    · exact ⟨0, by simp only [pow_zero, mul_one]; omega⟩

private lemma preserve {t : Finset ℕ} {B C x : ℕ} (hbc : B ≤ C)
    (shift : ∀ p : ℕ, B ≤ p → p < 2 * B → p.Prime → (p + 2 * (C - B)).Prime) :
    kept (insert (2 * B) t) B x ⊆ kept (insert (2 * C) (insert (2 * B) t)) C x := by
  intro a ha
  obtain ⟨ha, hp⟩ := mem_filter.mp ha
  obtain ⟨al, au⟩ := mem_Icc.mp ha
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨al, by omega⟩, ?_⟩
  intro n hn han
  rcases mem_insert.mp hn with rfl | hn
  · have h := shift (2 * B - a) (by omega) (by omega)
      (hp _ (mem_insert_self ..) (by omega))
    rwa [show 2 * B - a + 2 * (C - B) = 2 * C - a by omega] at h
  · exact hp n hn han

private lemma reflect_block {t : Finset ℕ} {B C x y : ℕ}
    (old : ∀ n ∈ t, n ≤ 2 * B) (hb : 0 < B)
    (lo : 4 * B ≤ y) (hi : y ≤ min x C) :
    primeCounting (2 * C - y / 2 - 1) - primeCounting (2 * C - y - 1) ≤
      (kept (insert (2 * C) t) C x).card := by
  let U := primesLE (2 * C - y / 2 - 1)
  let V := primesLE (2 * C - y - 1)
  have sub : V ⊆ U := by
    intro p hp
    obtain ⟨h, pr⟩ := mem_primesLE.mp hp
    exact mem_primesLE.mpr ⟨by omega, pr⟩
  rw [← primesLE_card_eq_primeCounting, ← primesLE_card_eq_primeCounting,
    ← card_sdiff_of_subset sub]
  have bounds (p : ℕ) (hp : p ∈ U \ V) :
      2 * C - y ≤ p ∧ p < 2 * C - y / 2 ∧ p.Prime := by
    obtain ⟨hu, hv⟩ := mem_sdiff.mp hp
    obtain ⟨h, pr⟩ := mem_primesLE.mp hu
    have hlow : ¬ p ≤ 2 * C - y - 1 := fun hle => hv (mem_primesLE.mpr ⟨hle, pr⟩)
    exact ⟨by omega, by omega, pr⟩
  apply card_le_card_of_injOn (fun p => 2 * C - p)
  · intro p hp
    change 2 * C - p ∈ kept (insert (2 * C) t) C x
    obtain ⟨pl, pu, pr⟩ := bounds p hp
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    intro n hn ha
    rcases mem_insert.mp hn with rfl | hn
    · rwa [show 2 * C - (2 * C - p) = p by omega]
    · have := old n hn
      omega
  · intro p hp q hq eq
    have := bounds p hp
    have := bounds q hq
    dsimp at eq
    omega

/-- A single prime translation with lower bounds on short dyadic blocks.
The shift may depend on B and on the requested lower bound L. -/
def H1 : Prop :=
  ∃ D N : ℕ, 0 < D ∧ ∀ B ≥ N, ∀ L : ℕ, ∃ C ≥ L,
    (∀ p : ℕ, B ≤ p → p < 2 * B → p.Prime → (p + 2 * (C - B)).Prime) ∧
    ∀ j : ℕ, let y := 4 * B * 2 ^ j
             y ≤ C → y ^ 4 < C ^ 3 →
             primeCounting (8 * y) ≤ D *
               (primeCounting (2 * C - y / 2 - 1) - primeCounting (2 * C - y - 1))

/-- A uniform prime count on long intervals, independent of the shift.
Here the interval has length at least half of C to the power 3/4. -/
def H2 : Prop :=
  ∃ D N : ℕ, 0 < D ∧ ∀ C ≥ N, ∀ y : ℕ, y ≤ C → C ^ 3 ≤ y ^ 4 →
    primeCounting (8 * y) ≤ D *
      (primeCounting (2 * C - y / 2 - 1) - primeCounting (2 * C - y - 1))

theorem main : H1 → H2 → OMA.R_Erdos428_erdos_428_R1.H1 := by
  rintro ⟨d, n, hd, short⟩ ⟨e, m, _, long⟩
  let D := max d e
  let b := n + 1
  let N := 4 * b + 1
  have pack (k : ℕ) : ∃ B ≥ b, ∃ t : Finset ℕ, k ≤ t.card ∧ (∀ u ∈ t, u ≤ 2 * B) ∧
      2 * B ∈ t ∧ ∀ x ≥ N, x ≤ 4 * B → primeCounting x ≤ D * (kept t B x).card := by
    induction k with
    | zero =>
      refine ⟨b, le_rfl, {2 * b}, by simp, by simp, by simp, ?_⟩
      intro x hx h
      unfold N at hx
      omega
    | succ k ih =>
      obtain ⟨B, hB, t, size, old, top, test⟩ := ih
      have hb : 0 < B := by unfold b at hB; omega
      obtain ⟨C, hc, shift, blocks⟩ := short B (by unfold b at hB; omega) (4 * B + m)
      have fresh : 2 * C ∉ t := fun h => by have := old _ h; omega
      refine ⟨C, by omega, insert (2 * C) t, ?_, ?_, mem_insert_self .., ?_⟩
      · rw [card_insert_of_notMem fresh]
        omega
      · intro u hu
        rcases mem_insert.mp hu with rfl | h
        · exact le_rfl
        · have := old _ h
          omega
      intro x hx hu
      by_cases small : x ≤ 4 * B
      · have sub := preserve (t := t) (x := x) (by omega : B ≤ C) shift
        rw [insert_eq_of_mem top] at sub
        exact (test x hx small).trans (Nat.mul_le_mul_left D (card_le_card sub))
      obtain ⟨j, hj, hj'⟩ := scale (z := min x C) hb (by omega)
      let y := 4 * B * 2 ^ j
      have low : 4 * B ≤ y := Nat.le_mul_of_pos_right _ (by positivity)
      have high : y ≤ C := hj.trans (min_le_right ..)
      have cover : x ≤ 8 * y := by change min x C < 2 * y at hj'; omega
      apply (monotone_primeCounting cover).trans
      refine le_trans ?_ (Nat.mul_le_mul_left D (reflect_block old hb low hj))
      rcases lt_or_ge (y ^ 4) (C ^ 3) with hs | hl
      · exact (blocks j high hs).trans (Nat.mul_le_mul_right _ (le_max_left d e))
      · exact (long C (by omega) y high hl).trans (Nat.mul_le_mul_right _ (le_max_right d e))
  refine ⟨D, N, hd.trans_le (le_max_left ..), fun k => ?_⟩
  obtain ⟨B, _, t, size, old, _, test⟩ := pack k
  refine ⟨t, size, ?_⟩
  rintro x hx ⟨u, hu, hxu⟩
  have := old u hu
  refine (test x hx (by omega)).trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro a ha
  obtain ⟨ha, hp⟩ := mem_filter.mp ha
  obtain ⟨al, au⟩ := mem_Icc.mp ha
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨al, by omega⟩, hp⟩

end OMA.R_Erdos428_erdos_428_R1_H1_R1
