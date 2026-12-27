import OMAReductions.R_mo_474516_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
# Sub-reduction of mo-474516.R1.H3.R1.H3.R1.H3.R1.H3.R1.H4 to amenable groups

- `H1`: finitely generated ideal coinvariants `L / (I_G * L)` for all left ideals `L` force `G`
  to satisfy the Folner condition. (For a non-amenable `G` there is an injective map
  `ℤ[G]^(d+1) → ℤ[G]^d`, in the style of Bartholdi. So `ℤ[G]^d` contains a free submodule of
  infinite rank, whose coinvariants are not finitely generated.)
- `H2`: saturated-chain stabilization gives a stage `N` such that for every subgroup `T`
  above `H N`, each homomorphism from `T` to an abelian group that kills `H N` is trivial.
- `H3`: the core contradiction for amenable `G`, with this relative perfectness at stage `0`.
-/

namespace OMA.R_mo_474516_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1

/-- H1: finitely generated ideal coinvariants imply the Folner condition. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G],
    (∀ L : Ideal (MonoidAlgebra ℤ G),
      ∃ s : Finset (MonoidAlgebra ℤ G),
        (∀ x ∈ s, x ∈ L) ∧
        ∀ x ∈ L, ∃ y ∈ Submodule.span ℤ (s : Set (MonoidAlgebra ℤ G)),
          x - y ∈ Ideal.span {z : MonoidAlgebra ℤ G | ∃ g : G, z = MonoidAlgebra.single g (1 : ℤ) - 1} * L) →
    ∀ (S : Finset G) (n : ℕ), ∃ F : Finset G, F.Nonempty ∧
      ∀ E : Finset G, (∀ e ∈ E, ∃ x ∈ F, ∃ s ∈ S, e = x * s) →
        n * E.card ≤ (n + 1) * F.card

/-- H2: saturated-chain stabilization implies that the tail of an exhausting chain is
relatively perfect in every larger subgroup. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] (H : ℕ → Subgroup G),
    (∀ n, H n < H (n + 1)) →
    (⨆ n, H n = ⊤) →
    (∀ (J : ℕ → Ideal (MonoidAlgebra ℤ G)),
      (∀ n, J n ≤ J (n + 1)) →
      (∀ n (m : ℕ), m ≠ 0 → ∀ x : MonoidAlgebra ℤ G, (m : ℤ) • x ∈ J n → x ∈ J n) →
      ∃ N : ℕ, ∀ n ≥ N, J (n + 1) ≤ J n ⊔
        (Ideal.span {z : MonoidAlgebra ℤ G | ∃ g : G, z = MonoidAlgebra.single g (1 : ℤ) - 1} *
          J (n + 1))) →
    ∃ N : ℕ, ∀ T : Subgroup G, H N ≤ T → ∀ (A : Type) [CommGroup A] (φ : T →* A),
      (∀ h : T, (h : G) ∈ H N → φ h = 1) → ∀ t : T, φ t = 1

/-- H3: core contradiction for amenable groups. -/
def H3 : Prop :=
  ∀ (G : Type) [Group G] [Countable G] (H : ℕ → Subgroup G),
    let I : Ideal (MonoidAlgebra ℤ G) :=
      Ideal.span {z | ∃ g : G, z = MonoidAlgebra.single g (1 : ℤ) - 1}
    (∀ n, (H n).FG) →
    (∀ n, H n < H (n + 1)) →
    (⨆ n, H n = ⊤) →
    (∀ J : Ideal (MonoidAlgebra ℤ G),
      ∃ s : Finset (MonoidAlgebra ℤ G),
        (∀ x ∈ s, x ∈ J) ∧
        ∀ x ∈ J, ∃ y ∈ Submodule.span ℤ (s : Set (MonoidAlgebra ℤ G)), x - y ∈ I * J) →
    (∀ S : Subgroup G, Group.FG (Abelianization S)) →
    (∀ (J : ℕ → Ideal (MonoidAlgebra ℤ G)),
      (∀ n, J n ≤ J (n + 1)) →
      (∀ n (m : ℕ), m ≠ 0 → ∀ x : MonoidAlgebra ℤ G, (m : ℤ) • x ∈ J n → x ∈ J n) →
      ∃ N : ℕ, ∀ n ≥ N, J (n + 1) ≤ J n ⊔ (I * J (n + 1))) →
    (∀ S : Subgroup G, Group.IsSolvable S → S.FG) →
    (∀ x ∈ I, ∃ (m : ℕ) (s : MonoidAlgebra ℤ G),
      m ≠ 0 ∧ s - (m : ℤ) • (1 : MonoidAlgebra ℤ G) ∈ I ∧
        s * x ∈ Ideal.span {z | ∃ h ∈ H 0, z = MonoidAlgebra.single h (1 : ℤ) - 1}) →
    (∀ (S : Finset G) (n : ℕ), ∃ F : Finset G, F.Nonempty ∧
      ∀ E : Finset G, (∀ e ∈ E, ∃ x ∈ F, ∃ s ∈ S, e = x * s) →
        n * E.card ≤ (n + 1) * F.card) →
    (∀ T : Subgroup G, H 0 ≤ T → ∀ (A : Type) [CommGroup A] (φ : T →* A),
      (∀ h : T, (h : G) ∈ H 0 → φ h = 1) → ∀ t : T, φ t = 1) →
    False

private lemma mono_of_lt {G : Type} [Group G] {H : ℕ → Subgroup G}
    (hlt : ∀ n, H n < H (n + 1)) : Monotone H := by
  intro a b hab
  induction hab with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (hlt _).le

theorem main : H1 → H2 → H3 → OMA.R_mo_474516_R1_H3_R1_H3_R1_H3_R1_H3_R1.H4 := by
  intro h1 h2 h3 G _ _ H I L hfg hlt hsup _ hcoinv hab hsat _ _ _ _ _ hsolv htrap
  have hfol := h1 G hcoinv
  rcases h2 G H hlt hsup hsat with ⟨N, hN⟩
  have hmono := mono_of_lt hlt
  refine h3 G (fun k => H (N + k)) (fun k => hfg (N + k)) (fun k => hlt (N + k)) ?_
    hcoinv hab hsat hsolv ?_ hfol hN
  · apply le_antisymm le_top
    rw [← hsup]
    exact iSup_le fun n => (hmono (Nat.le_add_left n N)).trans (le_iSup (fun k => H (N + k)) n)
  · intro x hx
    rcases htrap x hx with ⟨m, s, hm, hs, hsx⟩
    refine ⟨m, s, hm, hs, ?_⟩
    refine Ideal.span_mono ?_ hsx
    rintro z ⟨h, hh, rfl⟩
    exact ⟨h, hmono (Nat.zero_le _) hh, rfl⟩

end OMA.R_mo_474516_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1
