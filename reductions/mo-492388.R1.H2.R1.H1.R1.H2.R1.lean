import OMAReductions.R_mo_492388_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open Set

namespace OMA.R_mo_492388_R1_H2_R1_H1_R1_H2_R1

/-- Lift a win on comparable plays with no repeated finite-change class. A win on the
code space covers any point whose codes eventually stop changing. -/
def H1 : Prop :=
  let M (T : Set ℝ) := {A : Set ℝ // A.Countable ∧ A ⊆ T}
  let W (T : Set ℝ) := ∃ F : ℕ → Set ℝ → Set ℝ → Finset ℝ,
    ∀ A : ℕ → Set ℝ, (∀ n, (A n).Countable) → (∀ n, A n ⊆ T) →
      ∀ x, (∀ n, x ∈ A n) → ∃ n, x ∈ F n (A n) (A (n + 1))
  let L {T : Set ℝ} (A B : M T) := (A.val \ B.val).Finite
  let e {T : Set ℝ} (A : M T) := (Set.countable_iff_exists_injective.mp A.property.1).choose
  let R {T U : Set ℝ} (c : (A : M T) → A.val ↪ U) :=
    ∃ F : ℕ → M T → M T → Finset ℝ,
      ∀ A : ℕ → M T,
        (∀ i j, i ≠ j → ¬ (L (A i) (A j) ∧ L (A j) (A i))) →
        (∀ n, L (A n) (A (n + 1)) ∨ L (A (n + 1)) (A n)) →
        (∀ n, ((A n).val ∩ (A (n + 1)).val).Infinite) →
        ∀ x (hx : ∀ n, x ∈ (A n).val),
          (∀ n, n < e (A n) ⟨x, hx n⟩) →
          (¬ ∃ k y, ∀ n ≥ k, c (A n) ⟨x, hx n⟩ = y) →
          ∃ n, x ∈ F n (A n) (A (n + 1))
  ∀ (T U : Set ℝ) (c : (A : M T) → A.val ↪ U), W U → R c → W T

/-- Indexed drift bounds on comparable moves give a win on the full game. -/
def H2 : Prop :=
  let M (T : Set ℝ) := {A : Set ℝ // A.Countable ∧ A ⊆ T}
  let W (T : Set ℝ) := ∃ F : ℕ → Set ℝ → Set ℝ → Finset ℝ,
    ∀ A : ℕ → Set ℝ, (∀ n, (A n).Countable) → (∀ n, A n ⊆ T) →
      ∀ x, (∀ n, x ∈ A n) → ∃ n, x ∈ F n (A n) (A (n + 1))
  let B (T : Set ℝ) := ∃ (r : M T → ℝ → ℕ) (p : ℝ → ℕ) (d : M T → M T → ℕ → ℕ),
    (∀ A B, Monotone (d A B)) ∧ (∀ A k, {x | x ∈ A.val ∧ r A x ≤ k}.Finite) ∧
    ∀ A B, A.val ⊆ B.val ∨ B.val ⊆ A.val →
      {x | x ∈ A.val ∧ x ∈ B.val ∧ r A x + d A B (p x) < r B x}.Finite
  ∀ T, B T → W T

/-- The reduced game at regular cardinals. -/
def H3 : Prop :=
  let M (T : Set ℝ) := {A : Set ℝ // A.Countable ∧ A ⊆ T}
  let W (T : Set ℝ) := ∃ F : ℕ → Set ℝ → Set ℝ → Finset ℝ,
    ∀ A : ℕ → Set ℝ, (∀ n, (A n).Countable) → (∀ n, A n ⊆ T) →
      ∀ x, (∀ n, x ∈ A n) → ∃ n, x ∈ F n (A n) (A (n + 1))
  let B (T : Set ℝ) := ∃ (r : M T → ℝ → ℕ) (p : ℝ → ℕ) (d : M T → M T → ℕ → ℕ),
    (∀ A B, Monotone (d A B)) ∧ (∀ A k, {x | x ∈ A.val ∧ r A x ≤ k}.Finite) ∧
    ∀ A B, A.val ⊆ B.val ∨ B.val ⊆ A.val →
      {x | x ∈ A.val ∧ x ∈ B.val ∧ r A x + d A B (p x) < r B x}.Finite
  let L {T : Set ℝ} (A B : M T) := (A.val \ B.val).Finite
  let e {T : Set ℝ} (A : M T) := (Set.countable_iff_exists_injective.mp A.property.1).choose
  let R {T U : Set ℝ} (c : (A : M T) → A.val ↪ U) :=
    ∃ F : ℕ → M T → M T → Finset ℝ,
      ∀ A : ℕ → M T,
        (∀ i j, i ≠ j → ¬ (L (A i) (A j) ∧ L (A j) (A i))) →
        (∀ n, L (A n) (A (n + 1)) ∨ L (A (n + 1)) (A n)) →
        (∀ n, ((A n).val ∩ (A (n + 1)).val).Infinite) →
        ∀ x (hx : ∀ n, x ∈ (A n).val),
          (∀ n, n < e (A n) ⟨x, hx n⟩) →
          (¬ ∃ k y, ∀ n ≥ k, c (A n) ⟨x, hx n⟩ = y) →
          ∃ n, x ∈ F n (A n) (A (n + 1))
  ∀ T : Set ℝ, Cardinal.aleph Ordinal.omega0 < Cardinal.mk T →
    Cardinal.aleph0 < (Cardinal.mk T).ord.cof →
    (∀ U : Set ℝ, U ⊆ T → Cardinal.mk U < Cardinal.mk T → W U) →
    (¬ ∃ f : Set ℝ → ℝ → ℕ,
      (∀ A : Set ℝ, A.Countable → A ⊆ T → ∀ k : ℕ, {x | x ∈ A ∧ f A x ≤ k}.Finite) ∧
      ∀ A B : Set ℝ, A.Countable → B.Countable → A ⊆ T → B ⊆ T →
        {x | x ∈ A ∧ x ∈ B ∧ f A x ≠ f B x}.Finite) →
    (∀ S : ℕ → Set ℝ, (∀ i, W (S i)) → ¬ T ⊆ ⋃ i, S i) →
    ¬ B T → (Cardinal.mk T).ord.cof = Cardinal.mk T →
    ∃ U : Set ℝ, U ⊆ T ∧ Cardinal.mk U < Cardinal.mk T ∧
      ∃ c : (A : M T) → A.val ↪ U, R c

/-- The reduced game at singular cardinals of uncountable cofinality. -/
def H4 : Prop :=
  let M (T : Set ℝ) := {A : Set ℝ // A.Countable ∧ A ⊆ T}
  let W (T : Set ℝ) := ∃ F : ℕ → Set ℝ → Set ℝ → Finset ℝ,
    ∀ A : ℕ → Set ℝ, (∀ n, (A n).Countable) → (∀ n, A n ⊆ T) →
      ∀ x, (∀ n, x ∈ A n) → ∃ n, x ∈ F n (A n) (A (n + 1))
  let B (T : Set ℝ) := ∃ (r : M T → ℝ → ℕ) (p : ℝ → ℕ) (d : M T → M T → ℕ → ℕ),
    (∀ A B, Monotone (d A B)) ∧ (∀ A k, {x | x ∈ A.val ∧ r A x ≤ k}.Finite) ∧
    ∀ A B, A.val ⊆ B.val ∨ B.val ⊆ A.val →
      {x | x ∈ A.val ∧ x ∈ B.val ∧ r A x + d A B (p x) < r B x}.Finite
  let L {T : Set ℝ} (A B : M T) := (A.val \ B.val).Finite
  let e {T : Set ℝ} (A : M T) := (Set.countable_iff_exists_injective.mp A.property.1).choose
  let R {T U : Set ℝ} (c : (A : M T) → A.val ↪ U) :=
    ∃ F : ℕ → M T → M T → Finset ℝ,
      ∀ A : ℕ → M T,
        (∀ i j, i ≠ j → ¬ (L (A i) (A j) ∧ L (A j) (A i))) →
        (∀ n, L (A n) (A (n + 1)) ∨ L (A (n + 1)) (A n)) →
        (∀ n, ((A n).val ∩ (A (n + 1)).val).Infinite) →
        ∀ x (hx : ∀ n, x ∈ (A n).val),
          (∀ n, n < e (A n) ⟨x, hx n⟩) →
          (¬ ∃ k y, ∀ n ≥ k, c (A n) ⟨x, hx n⟩ = y) →
          ∃ n, x ∈ F n (A n) (A (n + 1))
  ∀ T : Set ℝ, Cardinal.aleph Ordinal.omega0 < Cardinal.mk T →
    Cardinal.aleph0 < (Cardinal.mk T).ord.cof →
    (∀ U : Set ℝ, U ⊆ T → Cardinal.mk U < Cardinal.mk T → W U) →
    (¬ ∃ f : Set ℝ → ℝ → ℕ,
      (∀ A : Set ℝ, A.Countable → A ⊆ T → ∀ k : ℕ, {x | x ∈ A ∧ f A x ≤ k}.Finite) ∧
      ∀ A B : Set ℝ, A.Countable → B.Countable → A ⊆ T → B ⊆ T →
        {x | x ∈ A ∧ x ∈ B ∧ f A x ≠ f B x}.Finite) →
    (∀ S : ℕ → Set ℝ, (∀ i, W (S i)) → ¬ T ⊆ ⋃ i, S i) →
    ¬ B T → (Cardinal.mk T).ord.cof < Cardinal.mk T →
    ∃ U : Set ℝ, U ⊆ T ∧ Cardinal.mk U < Cardinal.mk T ∧
      ∃ c : (A : M T) → A.val ↪ U, R c

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_492388_R1_H2_R1_H1_R1.H2 := by
  classical
  intro h1 h2 h3 h4 T hbig hcof hsm hco hcover
  by_cases hb : ∃ (r : {A : Set ℝ // A.Countable ∧ A ⊆ T} → ℝ → ℕ) (p : ℝ → ℕ)
      (d : {A : Set ℝ // A.Countable ∧ A ⊆ T} → {A : Set ℝ // A.Countable ∧ A ⊆ T} → ℕ → ℕ),
    (∀ A B, Monotone (d A B)) ∧ (∀ A k, {x | x ∈ A.val ∧ r A x ≤ k}.Finite) ∧
    ∀ A B, A.val ⊆ B.val ∨ B.val ⊆ A.val →
      {x | x ∈ A.val ∧ x ∈ B.val ∧ r A x + d A B (p x) < r B x}.Finite
  · exact h2 T hb
  have h := if he : (Cardinal.mk T).ord.cof = Cardinal.mk T then
      h3 T hbig hcof hsm hco hcover hb he
    else h4 T hbig hcof hsm hco hcover hb (lt_of_le_of_ne (Ordinal.cof_ord_le _) he)
  obtain ⟨U, hU, hlt, c, hc⟩ := h
  exact h1 T U c (hsm U hU hlt) hc

end OMA.R_mo_492388_R1_H2_R1_H1_R1_H2_R1
