import OMAReductions.R_Erdos601_erdos_601_variants_omega_1_omega_plus_2_R1

namespace OMA.R_Erdos601_erdos_601_variants_omega_1_omega_plus_2_R1_H2_R1

open Ordinal SimpleGraph

/-- Normal spanning forest construction. In each component choose a root, delete it,
and root each remaining component at a neighbour of the deleted vertex. A vertex
surviving every finite stage would determine a ray of successive roots. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V),
    (¬ ∃ f : ℕ → V, Function.Injective f ∧ ∀ n, G.Adj (f n) (f (n + 1))) →
    ∃ (p : V → V) (d : V → ℕ),
      (∀ x, p x ≠ x → G.Adj (p x) x ∧ d x = d (p x) + 1) ∧
      ∀ x y, G.Adj x y → (∃ n : ℕ, p^[n] x = y) ∨ (∃ n : ℕ, p^[n] y = x)

/-- Ordinal antichain problem for a single parent map. The depth drops by one
towards the roots and there is no infinite sequence of proper children. -/
def H2 : Prop :=
  ∀ (p : (ω_ 1 ^ (ω + 2) : Ordinal.{0}).ToType →
      (ω_ 1 ^ (ω + 2) : Ordinal.{0}).ToType)
    (d : (ω_ 1 ^ (ω + 2) : Ordinal.{0}).ToType → ℕ),
    (∀ x, p x ≠ x → d x = d (p x) + 1) →
    (¬ ∃ f : ℕ → (ω_ 1 ^ (ω + 2) : Ordinal.{0}).ToType,
      ∀ n, p (f (n + 1)) = f n ∧ f n ≠ f (n + 1)) →
    ∃ s : Set (ω_ 1 ^ (ω + 2) : Ordinal.{0}).ToType,
      typeLT s = (ω_ 1 ^ (ω + 2) : Ordinal.{0}) ∧
      ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ∀ n : ℕ, p^[n] x ≠ y

theorem main : H1 → H2 →
    OMA.R_Erdos601_erdos_601_variants_omega_1_omega_plus_2_R1.H2 := by
  intro forest extract G hray _ _
  obtain ⟨p, d, step, cover⟩ := forest _ G hray
  have branchless : ¬ ∃ f : ℕ → (ω_ 1 ^ (ω + 2) : Ordinal.{0}).ToType,
      ∀ n, p (f (n + 1)) = f n ∧ f n ≠ f (n + 1) := by
    rintro ⟨f, hf⟩
    have along (n : ℕ) : G.Adj (f n) (f (n + 1)) ∧ d (f (n + 1)) = d (f n) + 1 := by
      obtain ⟨he, hn⟩ := hf n
      have h := step (f (n + 1)) (by rw [he]; exact hn)
      rw [he] at h
      exact h
    have inc : StrictMono (fun n => d (f n)) := by
      apply strictMono_nat_of_lt_succ
      intro n
      change d (f n) < d (f (n + 1))
      rw [(along n).2]
      exact Nat.lt_succ_self _
    exact hray ⟨f, fun _ _ h => inc.injective (congrArg d h), fun n => (along n).1⟩
  obtain ⟨s, ht, anti⟩ := extract p d (fun x hx => (step x hx).2) branchless
  refine ⟨s, ?_, ht⟩
  intro x hx y hy hne hadj
  rcases cover x y hadj with ⟨n, hn⟩ | ⟨n, hn⟩
  · exact anti x hx y hy hne n hn
  · exact anti y hy x hx (Ne.symm hne) n hn

end OMA.R_Erdos601_erdos_601_variants_omega_1_omega_plus_2_R1_H2_R1
