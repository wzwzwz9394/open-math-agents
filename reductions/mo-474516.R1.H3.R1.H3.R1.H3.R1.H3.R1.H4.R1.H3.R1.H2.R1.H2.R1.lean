import OMAReductions.R_mo_474516_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
# Sub-reduction of mo-474516.R1.H3.R1.H3.R1.H3.R1.H3.R1.H4.R1.H3.R1.H2.R1.H2: two-chain condition and integral traps

- `H1`: if `J / (I J)` is finitely generated for each left ideal `J` of `ℤ[G]`, then
  (a) for an increasing chain `J n`, a decreasing chain `A n` and `x n ∈ J (n + 1) ∩ A n`, almost all
  `x n` are moved into `J n + A (n + 1)` by an element of augmentation 1;
  (b) for an exhausting chain of subgroups there is one index `N`, good for all moduli `q`, after
  which each `x ∈ I` is moved into `ℤ[G] I(H n) + q ℤ[G]` by an element of augmentation 1.
- `H2`: the amenable core with these two facts. It is still the open part of the source question.
-/

namespace OMA.R_mo_474516_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1

/-- H1: finitely generated coinvariants of all left ideals give a condition on two chains of left
ideals (one increasing, one decreasing), and an integral trap modulo each `q` for the tail of an
exhausting chain of subgroups. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G],
    let I : Ideal (MonoidAlgebra ℤ G) :=
      Ideal.span {z | ∃ g : G, z = MonoidAlgebra.single g (1 : ℤ) - 1}
    (∀ J : Ideal (MonoidAlgebra ℤ G),
      ∃ s : Finset (MonoidAlgebra ℤ G),
        (∀ x ∈ s, x ∈ J) ∧
        ∀ x ∈ J, ∃ y ∈ Submodule.span ℤ (s : Set (MonoidAlgebra ℤ G)), x - y ∈ I * J) →
    (∀ (J A : ℕ → Ideal (MonoidAlgebra ℤ G)) (x : ℕ → MonoidAlgebra ℤ G),
      Monotone J → Antitone A → (∀ n, x n ∈ J (n + 1)) → (∀ n, x n ∈ A n) →
      ∃ N : ℕ, ∀ n ≥ N, ∃ s : MonoidAlgebra ℤ G, s - 1 ∈ I ∧ s * x n ∈ J n ⊔ A (n + 1)) ∧
    (∀ H : ℕ → Subgroup G, Monotone H → (⨆ n, H n = ⊤) →
      ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ I, ∀ q : ℕ, q ≠ 0 → ∃ s z : MonoidAlgebra ℤ G,
        s - 1 ∈ I ∧ s * x - (q : ℤ) • z ∈
          Ideal.span {z | ∃ h ∈ H n, z = MonoidAlgebra.single h (1 : ℤ) - 1})

/-- H2: core contradiction for amenable groups, with the two-chain condition and integral traps. -/
def H2 : Prop :=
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
    (∀ n (T : Subgroup G), H n < T → (H n).relIndex T = 0) →
    (∀ T : Subgroup G, H 0 ≤ T → ∀ t : G,
      {q : G ⧸ T | ∃ h ∈ T, q = QuotientGroup.mk (h * t)}.Finite →
        T.relIndex (T ⊔ Subgroup.zpowers t) ≠ 0) →
    (∀ (J A : ℕ → Ideal (MonoidAlgebra ℤ G)) (x : ℕ → MonoidAlgebra ℤ G),
      Monotone J → Antitone A → (∀ n, x n ∈ J (n + 1)) → (∀ n, x n ∈ A n) →
      ∃ N : ℕ, ∀ n ≥ N, ∃ s : MonoidAlgebra ℤ G, s - 1 ∈ I ∧ s * x n ∈ J n ⊔ A (n + 1)) →
    (∀ n, ∀ x ∈ I, ∀ q : ℕ, q ≠ 0 → ∃ s z : MonoidAlgebra ℤ G,
      s - 1 ∈ I ∧ s * x - (q : ℤ) • z ∈
        Ideal.span {z | ∃ h ∈ H n, z = MonoidAlgebra.single h (1 : ℤ) - 1}) →
    False

theorem main : H1 → H2 → OMA.R_mo_474516_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 G _ _ H I hfg hlt hsup hcoinv hab hsat hsolv htrap hfol hperf hinf hdc
  have hmono : Monotone H := monotone_nat_of_le_succ fun n => (hlt n).le
  obtain ⟨htwo, hint⟩ := h1 G hcoinv
  obtain ⟨N, hN⟩ := hint H hmono hsup
  have h0 : H 0 ≤ H (0 + N) := hmono (Nat.zero_le _)
  refine h2 G (fun n => H (n + N)) (fun n => hfg _) (fun n => ?_) ?_ hcoinv hab hsat hsolv ?_ hfol
    ?_ (fun n => hinf _) (fun T hT => hdc T (h0.trans hT)) htwo (fun n => hN _ (Nat.le_add_left _ _))
  · have := hlt (n + N)
    rwa [show n + N + 1 = n + 1 + N by omega] at this
  · rw [← hsup]
    exact hmono.iSup_nat_add N
  · intro x hx
    obtain ⟨m, s, hm, hs, hsx⟩ := htrap x hx
    refine ⟨m, s, hm, hs, Ideal.span_mono ?_ hsx⟩
    rintro z ⟨h, hh, rfl⟩
    exact ⟨h, h0 hh, rfl⟩
  · intro T hT A _ φ hφ
    exact hperf T (h0.trans hT) A φ (fun h hh => hφ h (h0 hh))

end OMA.R_mo_474516_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1
