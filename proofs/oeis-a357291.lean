import OMAStatements.S_oeis_a357291
import Mathlib

open OMA.S_oeis_a357291 Finset

theorem C (n : ℕ) : literalCount n = ∑ z ∈ range (n + 1), ∑ c ∈ range z, ((z - c - 2) / 2 - (z - c - 1) / 3) * 2 ^ c := by
  let D := (range (n + 1)).sigma fun z => (range z).sigma fun c => (Ioc ((z - c - 1) / 3) ((z - c - 2) / 2)).sigma fun v => (Ioo v (v + c + 1)).powerset
  trans #D
  refine (Nat.subtype_card (D.image fun ⟨z, c, v, T⟩ => insert (z - c - 1 - 2 * v) (insert v (insert z T))) fun s => ?_).trans (card_image_of_injOn ?_)
  simp [D]
  constructor
  rintro ⟨z, c, v, T, h, i, j, k, rfl⟩
  exact ⟨z - c - 1 - 2 * v, v, z, by omega, by grind [Frame]⟩
  rintro ⟨u, v, z, h, F⟩
  exact ⟨z, z - u - 2 * v - 1, v, {w ∈ s | v < w ∧ u + v + w < z}, by grind [Frame], by ext; grind [Frame]⟩
  rintro ⟨z, c, v, T⟩ h ⟨z', c', v', T'⟩ h' e
  simp [D, Set.subset_def, Finset.ext_iff] at h h' e
  have : z = z' ∧ v = v' ∧ c = c' := by grind (splits := 60) [e z, e z', e v, e v', e (z - c - 1 - 2 * v), e (z' - c' - 1 - 2 * v')]
  have : T = T' := by ext a; grind [e a]
  grind
  simp [D, add_assoc]

theorem B (n : ℕ) : (literalCount n : ℤ) = (4 * 2 ^ n - 7 * n ^ 2 + 14 * n + 42) / 84 ∧ ((∑ c ∈ range (n + 1), ((n + 1 - c - 2) / 2 - (n + 1 - c - 1) / 3) * 2 ^ c : ℕ) : ℤ) = (4 * 2 ^ n - 14 * n + 26) / 84 := by
  rw [C]
  induction n with
  | zero => simp
  | succ n h =>
    rw [sum_range_succ _ (n + 1), sum_range_succ' _ (n + 1)]
    simp [pow_succ (2 : ℤ), ← mul_assoc, ← sum_mul] at *
    rw [h.1, h.2]
    clear h
    obtain ⟨q, r, _, rfl⟩ : ∃ q r, r < 6 ∧ n = 6 * q + r := ⟨n / 6, n % 6, by omega⟩
    have : (64 : ℤ) ^ q % 21 = 1 := by
      induction q <;> grind
    simp [pow_add, pow_mul]
    interval_cases r <;> grind

theorem OMA.solution : type_of% @OMA.S_oeis_a357291.main := by
  intro n
  rw [(B n).1, round_eq]
  exact (Rat.floor_intCast_div_natCast _ 84).symm.trans (by simp; ring_nf)
