import OMAStatements.S_mo_242896

/-!
# Finite-Group Discharge for Coarse Embeddability into `ℓ²(ℕ)` (mo-242896)

For every finite group `G`, taking `S = Finset.univ` (`wordDist S g h ≤ 1`) and `F = 0` makes both
divergence-to-infinity conditions false for all sequence pairs `(g, h)`, discharging `Finite G`
unconditionally and reducing `mo-242896` strictly to `Infinite G`.
-/

namespace OMA.R_mo_242896_R1

open Filter OMA.S_mo_242896

/-- Unconditional Hilbert-space coarse embeddability of every finite group `G`. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G], Finite G →
    ∃ (S : Finset G) (F : G → lp (fun _ : ℕ => ℝ) 2),
      Subgroup.closure (S : Set G) = ⊤ ∧
      ∀ g h : ℕ → G,
        Tendsto (fun n => ‖F (g n) - F (h n)‖) atTop atTop ↔
          Tendsto (fun n => wordDist S (g n) (h n)) atTop atTop

/-- Coarse embeddability into `ℓ²(ℕ)` of infinite finitely generated residually finite groups. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Infinite G] [Group.FG G] [Group.ResiduallyFinite G],
    ∃ (S : Finset G) (F : G → lp (fun _ : ℕ => ℝ) 2),
      Subgroup.closure (S : Set G) = ⊤ ∧
      ∀ g h : ℕ → G,
        Tendsto (fun n => ‖F (g n) - F (h n)‖) atTop atTop ↔
          Tendsto (fun n => wordDist S (g n) (h n)) atTop atTop

theorem main : H1 → H2 → type_of% @OMA.S_mo_242896.main := by
  intro h1 h2 G _ _ _
  by_cases hinf : Infinite G
  · exact @h2 G _ hinf _ _
  · exact h1 G (not_infinite_iff_finite.mp hinf)

end OMA.R_mo_242896_R1
