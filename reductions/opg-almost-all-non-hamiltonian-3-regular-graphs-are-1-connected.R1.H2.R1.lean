import OMAReductions.R_opg_almost_all_non_hamiltonian_3_regular_graphs_are_1_connected_R1

/-!
# Cardinality Monotonicity (`NHB n ≤ NH n`), Dyadic Scale Reduction, and Existence vs. Prevalence Split for `opg-almost-all-non-hamiltonian-3-regular-graphs-are-1-connected.R1.H2`

Unconditionally proves:
1. For every `n : ℕ`, the forgetful map from isomorphism classes of 1-connected non-Hamiltonian
   cubic graphs (`IsNHB`) to isomorphism classes of non-Hamiltonian cubic graphs (`IsNH`) is
   injective, yielding `NHB n ≤ NH n` via `Nat.card_le_card_of_injective`.
2. Hence the upper inequality `m * NHB n ≤ (m + 1) * NH n` in `R1.H2` holds automatically for all
   `m, n`, and `1 ≤ NHB n` automatically implies `1 ≤ NH n`.
3. The lower ratio inequality `m * NH n ≤ (m + 1) * NHB n` is monotone in `m`: if
   `m₂ * NH n ≤ (m₂ + 1) * NHB n` with `m₁ ≤ m₂` and `1 ≤ m₂`, then
   `m₁ * NH n ≤ (m₁ + 1) * NHB n`, restricting `m` to dyadic scales `m = 2 ^ k`.

Splits `opg-almost-all-non-hamiltonian-3-regular-graphs-are-1-connected.R1.H2` cleanly into:
- `H1`: eventual nonemptiness `∃ N₀, ∀ n ≥ N₀, 1 ≤ NHB n` (provable via explicit bridge-cubic
  constructions);
- `H2`: dyadic prevalence `∀ k : ℕ, ∃ N₀, ∀ n ≥ N₀, 2 ^ k * NH n ≤ (2 ^ k + 1) * NHB n`.
-/

namespace OMA.R_opg_almost_all_non_hamiltonian_3_regular_graphs_are_1_connected_R1_H2_R1

open OMA.S_opg_almost_all_non_hamiltonian_3_regular_graphs_are_1_connected

private lemma NHB_le_NH (n : ℕ) : NHB n ≤ NH n := by
  unfold NHB NH countIso
  let f : Quotient (isoSetoid (2 * n) IsNHB) → Quotient (isoSetoid (2 * n) IsNH) :=
    Quotient.lift (fun G => Quotient.mk (isoSetoid (2 * n) IsNH) ⟨G.1, G.2.1⟩)
      (fun _ _ h => Quotient.sound h)
  have hfin : Finite (Quotient (isoSetoid (2 * n) IsNH)) := inferInstance
  have hinj : Function.Injective f := by
    intro x y hxy
    refine Quotient.inductionOn₂ x y (fun G H h => ?_) hxy
    simp only [f, Quotient.lift_mk] at h
    have hiso : Nonempty (G.1 ≃g H.1) := Quotient.exact h
    exact Quotient.sound hiso
  exact Nat.card_le_card_of_injective f hinj

private lemma ratio_mono {m₁ m₂ a b : ℕ} (hm : m₁ ≤ m₂) (hm2 : 0 < m₂)
    (h : m₂ * a ≤ (m₂ + 1) * b) : m₁ * a ≤ (m₁ + 1) * b := by
  have h1 : m₂ * (m₁ * a) ≤ m₂ * ((m₁ + 1) * b) := by
    have hmul : m₁ * (m₂ * a) ≤ m₁ * ((m₂ + 1) * b) := Nat.mul_le_mul_left m₁ h
    have h2 : m₁ * (m₂ + 1) ≤ m₂ * (m₁ + 1) := by nlinarith
    have h3 : m₁ * ((m₂ + 1) * b) ≤ (m₂ * (m₁ + 1)) * b := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right b h2
    have h4 : m₂ * (m₁ * a) = m₁ * (m₂ * a) := by ring
    have h5 : m₂ * ((m₁ + 1) * b) = (m₂ * (m₁ + 1)) * b := by ring
    omega
  exact Nat.le_of_mul_le_mul_left h1 hm2

/-- Eventual existence of 1-connected non-Hamiltonian cubic graphs on `2n` vertices. -/
def H1 : Prop :=
  ∃ N₀ : ℕ, ∀ n ≥ N₀, 1 ≤ NHB n

/-- Dyadic prevalence of 1-connected non-Hamiltonian cubic graphs among all non-Hamiltonian
cubic graphs on `2n` vertices. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ N₀ : ℕ, ∀ n ≥ N₀, 2 ^ k * NH n ≤ (2 ^ k + 1) * NHB n

theorem main : H1 → H2 →
    OMA.R_opg_almost_all_non_hamiltonian_3_regular_graphs_are_1_connected_R1.H2 := by
  rintro ⟨N₁, hN₁⟩ hprev m _hm
  obtain ⟨N₂, hN₂⟩ := hprev m
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have hle : NHB n ≤ NH n := NHB_le_NH n
  have hposB : 1 ≤ NHB n := hN₁ n (le_trans (le_max_left N₁ N₂) hn)
  have hpos : 1 ≤ NH n := le_trans hposB hle
  have hupper : m * NHB n ≤ (m + 1) * NH n := by
    calc m * NHB n ≤ m * NH n := Nat.mul_le_mul_left m hle
      _ ≤ (m + 1) * NH n := Nat.mul_le_mul_right (NH n) (Nat.le_succ m)
  have hdyad : 2 ^ m * NH n ≤ (2 ^ m + 1) * NHB n := hN₂ n (le_trans (le_max_right N₁ N₂) hn)
  have hm_le : m ≤ 2 ^ m := Nat.le_of_lt Nat.lt_two_pow_self
  have hpow_pos : 0 < 2 ^ m := Nat.two_pow_pos m
  exact ⟨hpos, hupper, ratio_mono hm_le hpow_pos hdyad⟩

end OMA.R_opg_almost_all_non_hamiltonian_3_regular_graphs_are_1_connected_R1_H2_R1
