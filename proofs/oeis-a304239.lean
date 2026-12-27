import OMAStatements.S_oeis_a304239
import Mathlib

open OMA.S_oeis_a304239

theorem OMA.a304239_m : ∀ k < 39, 3 ≤ k → mertens k ≠ 0 ∧ |mertens k| ≤ 4 ∧ (k < 31 → |mertens k| < 4) := by
  decide +kernel
theorem OMA.a304239_v : mertens 0 = 0 ∧ mertens 1 = 1 ∧ mertens 2 = 0 ∧ |mertens 31| = 4 ∧
    mertens 39 = 0 := by decide +kernel

theorem OMA.a304239_one : isIndex 1 := by
  obtain ⟨h0, h1, h2, -, -⟩ := OMA.a304239_v
  refine ⟨0, 2, by norm_num, by norm_num, h0, h2, fun k a b => ?_, fun k a b => ?_,
    fun k a b => by omega⟩
  all_goals (obtain rfl : k = 1 := (by omega); simp [h1])

theorem OMA.a304239_31 : isIndex 31 := by
  obtain ⟨-, -, h2, h31, h39⟩ := OMA.a304239_v
  exact ⟨2, 39, by norm_num, by norm_num, h2, h39, fun k a b => (OMA.a304239_m k b (by omega)).1,
    fun k a b => h31 ▸ (OMA.a304239_m k b (by omega)).2.1,
    fun k a b => h31 ▸ (OMA.a304239_m k (by omega) (by omega)).2.2 b⟩

theorem OMA.a304239_not (k : ℕ) (hk : k < 31) (hk1 : k ≠ 1) : ¬ isIndex k := by
  obtain ⟨-, -, h2, h31, -⟩ := OMA.a304239_v
  rintro ⟨a, b, hak, hkb, ha, hb, hz, hmax, -⟩
  have h2' : ¬ (a < 2 ∧ 2 < b) := fun h => hz 2 h.1 h.2 h2
  rcases Nat.lt_or_ge k 3 with hk3 | hk3
  · interval_cases k <;> omega
  · have ha2 : a = 0 ∨ a = 2 := by
      by_contra hc
      exact (OMA.a304239_m a (by omega) (by omega)).1 ha
    have hb39 : 39 ≤ b := by
      by_contra hc
      exact (OMA.a304239_m b (by omega) (by omega)).1 hb
    rcases ha2 with rfl | rfl
    · exact h2' ⟨by omega, by omega⟩
    · have := hmax 31 (by omega) (by omega)
      have h4 := (OMA.a304239_m k (by omega) hk3).2.2 hk
      linarith

open Classical in
theorem OMA.solution : type_of% @OMA.S_oeis_a304239.main := by
  have c1 : Nat.count isIndex 1 = 0 := by
    rw [Nat.count_eq_card_filter_range, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro k hk
    rw [Finset.mem_range] at hk
    exact OMA.a304239_not k (by omega) (by omega)
  have c31 : Nat.count isIndex 31 = 1 := by
    rw [Nat.count_eq_card_filter_range, Finset.card_eq_one]
    refine ⟨1, ?_⟩
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨hk, hp⟩
      by_contra hne
      exact OMA.a304239_not k hk hne hp
    · rintro rfl
      exact ⟨by norm_num, OMA.a304239_one⟩
  exact ⟨c1 ▸ Nat.nth_count OMA.a304239_one, c31 ▸ Nat.nth_count OMA.a304239_31⟩
