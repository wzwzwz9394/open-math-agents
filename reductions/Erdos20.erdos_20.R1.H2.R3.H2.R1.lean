import OMAReductions.R_Erdos20_erdos_20_R1_H2_R3
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

-- Reduction Erdos20.erdos_20.R1.H2.R3.H2.R1 of step Erdos20.erdos_20.R1.H2.R3.H2
-- Credit: @DanieleCorso
-- Unconditionally proves:
-- (1) small alphabets m <= r (via W.card <= m^n <= r^n with t = 0),
-- (2) small block lengths n <= 1 (via W.card <= m^n), and
-- (3) elimination of unused alphabet letters by strong induction on m (enforcing
--     full support on every letter and hence m <= n).
-- Splits the remaining nontrivial full-support constant-composition regime
-- (r < m <= n, 2 <= n) at whether some letter has frequency > n/2 (H2) or all
-- letter frequencies are <= n/2 (H1).

namespace OMA.R_Erdos20_erdos_20_R1_H2_R3_H2_R1

/-- Balanced full-support constant-composition sunflower-free families:
r < m, 2 <= n, m <= n, every letter occurs at least once and at most n/2 times. -/
def H1 : Prop :=
  ∀ r : ℕ, 3 ≤ r → ∃ D : ℕ, 1 ≤ D ∧ ∀ m : ℕ, r < m → ∃ t : ℕ,
    ∀ (n : ℕ) (W : Finset (Fin n → Fin m)),
      2 ≤ n → m ≤ n →
      (∀ x ∈ W, ∀ y ∈ W, ∀ a : Fin m, (Finset.univ.filter fun j => x j = a).card =
        (Finset.univ.filter fun j => y j = a).card) →
      (∀ x ∈ W, ∀ a : Fin m, 1 ≤ (Finset.univ.filter fun j => x j = a).card ∧
        2 * (Finset.univ.filter fun j => x j = a).card ≤ n) →
      (∀ w : Fin r → Fin n → Fin m, (∀ i, w i ∈ W) →
        (∀ j : Fin n, (∀ a b, w a j = w b j) ∨ Function.Injective (fun i => w i j)) →
        ∀ a b, w a = w b) →
      W.card ≤ (n + 1) ^ t * D ^ n

/-- Majority-letter full-support constant-composition sunflower-free families:
r < m, 2 <= n, m <= n, every letter occurs at least once and some letter occurs > n/2 times. -/
def H2 : Prop :=
  ∀ r : ℕ, 3 ≤ r → ∃ D : ℕ, 1 ≤ D ∧ ∀ m : ℕ, r < m → ∃ t : ℕ,
    ∀ (n : ℕ) (W : Finset (Fin n → Fin m)),
      2 ≤ n → m ≤ n →
      (∀ x ∈ W, ∀ y ∈ W, ∀ a : Fin m, (Finset.univ.filter fun j => x j = a).card =
        (Finset.univ.filter fun j => y j = a).card) →
      (∀ x ∈ W, ∀ a : Fin m, 1 ≤ (Finset.univ.filter fun j => x j = a).card) →
      (∀ x ∈ W, ∃ a : Fin m, n < 2 * (Finset.univ.filter fun j => x j = a).card) →
      (∀ w : Fin r → Fin n → Fin m, (∀ i, w i ∈ W) →
        (∀ j : Fin n, (∀ a b, w a j = w b j) ∨ Function.Injective (fun i => w i j)) →
        ∀ a b, w a = w b) →
      W.card ≤ (n + 1) ^ t * D ^ n

open Finset

private lemma card_words_le (n m : ℕ) (W : Finset (Fin n → Fin m)) : W.card ≤ m ^ n := by
  calc W.card ≤ (Finset.univ : Finset (Fin n → Fin m)).card := Finset.card_le_univ W
    _ = m ^ n := by simp [Fintype.card_fun]

/-- If every letter of `Fin m` occurs at least once in a word `x : Fin n → Fin m`, then `m <= n`. -/
private lemma alphabet_le_len {n m : ℕ} (x : Fin n → Fin m)
    (hfull : ∀ a : Fin m, 1 ≤ (Finset.univ.filter fun j => x j = a).card) :
    m ≤ n := by
  have hsurj : Function.Surjective x := by
    intro a
    have hne : (Finset.univ.filter fun j => x j = a).Nonempty :=
      Finset.card_pos.mp (hfull a)
    obtain ⟨j, hj⟩ := hne
    exact ⟨j, (Finset.mem_filter.mp hj).2⟩
  have h := Fintype.card_le_of_surjective x hsurj
  simpa using h

/-- Removing a letter `a : Fin (m + 1)` that never appears in `W` preserves cardinality,
constant composition, and the sunflower-free property. -/
private lemma drop_unused_letter {r n m : ℕ} (a : Fin (m + 1))
    (W : Finset (Fin n → Fin (m + 1)))
    (havoid : ∀ x ∈ W, ∀ j : Fin n, x j ≠ a)
    (hcomp : ∀ x ∈ W, ∀ y ∈ W, ∀ b : Fin (m + 1),
      (Finset.univ.filter fun j => x j = b).card =
        (Finset.univ.filter fun j => y j = b).card)
    (hsf : ∀ w : Fin r → Fin n → Fin (m + 1), (∀ i, w i ∈ W) →
      (∀ j : Fin n, (∀ i₁ i₂, w i₁ j = w i₂ j) ∨ Function.Injective (fun i => w i j)) →
      ∀ i₁ i₂, w i₁ = w i₂) :
    ∃ W' : Finset (Fin n → Fin m),
      W'.card = W.card ∧
      (∀ x ∈ W', ∀ y ∈ W', ∀ b : Fin m,
        (Finset.univ.filter fun j => x j = b).card =
          (Finset.univ.filter fun j => y j = b).card) ∧
      (∀ w : Fin r → Fin n → Fin m, (∀ i, w i ∈ W') →
        (∀ j : Fin n, (∀ i₁ i₂, w i₁ j = w i₂ j) ∨ Function.Injective (fun i => w i j)) →
        ∀ i₁ i₂, w i₁ = w i₂) := by
  classical
  let lift (y : Fin n → Fin m) : Fin n → Fin (m + 1) := fun j => a.succAbove (y j)
  have hlift_inj : Function.Injective lift := by
    intro y₁ y₂ h
    funext j
    exact Fin.succAbove_right_injective (congrFun h j)
  let W' : Finset (Fin n → Fin m) := Finset.univ.filter (fun y => lift y ∈ W)
  have himg : W'.image lift = W := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, W']
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hxW
      have hex : ∀ j : Fin n, ∃ c : Fin m, a.succAbove c = x j :=
        fun j => Fin.exists_succAbove_eq (havoid x hxW j)
      choose y hy using hex
      refine ⟨y, ?_, ?_⟩
      · have heq : lift y = x := funext hy
        rwa [heq]
      · exact funext hy
  refine ⟨W', ?_, ?_, ?_⟩
  · rw [← himg, Finset.card_image_of_injective W' hlift_inj]
  · intro y₁ hy₁ y₂ hy₂ b
    have h1 : lift y₁ ∈ W := (Finset.mem_filter.mp hy₁).2
    have h2 : lift y₂ ∈ W := (Finset.mem_filter.mp hy₂).2
    have hf1 : (Finset.univ.filter fun j => y₁ j = b) =
        (Finset.univ.filter fun j => lift y₁ j = a.succAbove b) := by
      ext j
      simp [lift, Fin.succAbove_right_injective.eq_iff]
    have hf2 : (Finset.univ.filter fun j => y₂ j = b) =
        (Finset.univ.filter fun j => lift y₂ j = a.succAbove b) := by
      ext j
      simp [lift, Fin.succAbove_right_injective.eq_iff]
    rw [hf1, hf2]
    exact hcomp (lift y₁) h1 (lift y₂) h2 (a.succAbove b)
  · intro w hw hsun i₁ i₂
    have hmem : ∀ i, lift (w i) ∈ W := fun i => (Finset.mem_filter.mp (hw i)).2
    have hsun' : ∀ j : Fin n, (∀ p q, lift (w p) j = lift (w q) j) ∨
        Function.Injective (fun i => lift (w i) j) := by
      intro j
      rcases hsun j with hall | hinj
      · exact Or.inl (fun p q => congrArg a.succAbove (hall p q))
      · exact Or.inr (Fin.succAbove_right_injective.comp hinj)
    exact hlift_inj (hsf (fun i => lift (w i)) hmem hsun' i₁ i₂)

theorem main : H1 → H2 → OMA.R_Erdos20_erdos_20_R1_H2_R3.H2 := by
  classical
  intro h1 h2 r hr
  obtain ⟨D1, hD1, hbal⟩ := h1 r hr
  obtain ⟨D2, _hD2, hmaj⟩ := h2 r hr
  let D : ℕ := max r (max D1 D2)
  have hD_pos : 1 ≤ D := by
    calc 1 ≤ r := by omega
      _ ≤ D := le_max_left _ _
  have hrD : r ≤ D := le_max_left _ _
  have hD1D : D1 ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hD2D : D2 ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨D, hD_pos, ?_⟩
  intro m
  induction m with
  | zero =>
    refine ⟨0, fun n W _ _ => ?_⟩
    have h := card_words_le n 0 W
    have h0D : 0 ^ n ≤ D ^ n := Nat.pow_le_pow_left (Nat.zero_le D) n
    simpa using h.trans h0D
  | succ m ih =>
    by_cases hsmall_m : m + 1 ≤ r
    · refine ⟨0, fun n W _ _ => ?_⟩
      calc W.card ≤ (m + 1) ^ n := card_words_le n (m + 1) W
        _ ≤ D ^ n := Nat.pow_le_pow_left (hsmall_m.trans hrD) n
        _ = (n + 1) ^ 0 * D ^ n := by simp
    have hrm : r < m + 1 := Nat.lt_of_not_ge hsmall_m
    obtain ⟨t0, ht0⟩ := ih
    obtain ⟨t1, ht1⟩ := hbal (m + 1) hrm
    obtain ⟨t2, ht2⟩ := hmaj (m + 1) hrm
    let t : ℕ := max t0 (max t1 t2)
    have ht0t : t0 ≤ t := le_max_left _ _
    have ht1t : t1 ≤ t := (le_max_left _ _).trans (le_max_right _ _)
    have ht2t : t2 ≤ t := (le_max_right _ _).trans (le_max_right _ _)
    refine ⟨t, fun n W hcomp hsf => ?_⟩
    have hmono : ∀ t' D' : ℕ, t' ≤ t → D' ≤ D →
        (n + 1) ^ t' * D' ^ n ≤ (n + 1) ^ t * D ^ n := by
      intro t' D' h1' h2'
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) h1') (Nat.pow_le_pow_left h2' n)
    by_cases hWne : W.Nonempty
    · obtain ⟨x0, hx0⟩ := hWne
      by_cases hfull : ∀ a : Fin (m + 1), 1 ≤ (Finset.univ.filter fun j => x0 j = a).card
      · have hmn : m + 1 ≤ n := alphabet_le_len x0 hfull
        have hn2 : 2 ≤ n := by omega
        have hfull_all : ∀ x ∈ W, ∀ a : Fin (m + 1),
            1 ≤ (Finset.univ.filter fun j => x j = a).card := by
          intro x hx a
          rw [hcomp x hx x0 hx0 a]
          exact hfull a
        by_cases hball : ∀ a : Fin (m + 1),
            2 * (Finset.univ.filter fun j => x0 j = a).card ≤ n
        · have hbal_all : ∀ x ∈ W, ∀ a : Fin (m + 1),
              1 ≤ (Finset.univ.filter fun j => x j = a).card ∧
              2 * (Finset.univ.filter fun j => x j = a).card ≤ n := by
            intro x hx a
            refine ⟨hfull_all x hx a, ?_⟩
            rw [hcomp x hx x0 hx0 a]
            exact hball a
          exact (ht1 n W hn2 hmn hcomp hbal_all hsf).trans (hmono t1 D1 ht1t hD1D)
        · push_neg at hball
          obtain ⟨a, ha⟩ := hball
          have hmaj_all : ∀ x ∈ W, ∃ b : Fin (m + 1),
              n < 2 * (Finset.univ.filter fun j => x j = b).card := by
            intro x hx
            refine ⟨a, ?_⟩
            rw [hcomp x hx x0 hx0 a]
            exact ha
          exact (ht2 n W hn2 hmn hcomp hfull_all hmaj_all hsf).trans (hmono t2 D2 ht2t hD2D)
      · push_neg at hfull
        obtain ⟨a, ha⟩ := hfull
        have hzero0 : (Finset.univ.filter fun j => x0 j = a).card = 0 := by omega
        have havoid : ∀ x ∈ W, ∀ j : Fin n, x j ≠ a := by
          intro x hx j hj
          have hpos : 0 < (Finset.univ.filter fun j => x j = a).card :=
            Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
          rw [hcomp x hx x0 hx0 a, hzero0] at hpos
          omega
        obtain ⟨W', hcard, hcomp', hsf'⟩ := drop_unused_letter a W havoid hcomp hsf
        rw [← hcard]
        exact (ht0 n W' hcomp' hsf').trans (hmono t0 D ht0t le_rfl)
    · have hWe : W = ∅ := Finset.not_nonempty_iff_eq_empty.mp hWne
      rw [hWe, Finset.card_empty]
      exact Nat.zero_le _

end OMA.R_Erdos20_erdos_20_R1_H2_R3_H2_R1
