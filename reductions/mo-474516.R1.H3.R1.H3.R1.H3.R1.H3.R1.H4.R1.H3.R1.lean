import OMAReductions.R_mo_474516_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
# Sub-reduction of mo-474516.R1.H3.R1.H3.R1.H3.R1.H3.R1.H4.R1.H3 to chains without finite-index steps

- `H1`: finitely generated ideal coinvariants `L / (I_G * L)` for all left ideals `L` exclude every
  strictly increasing sequence of subgroups `K 0 < K 1 < ...` in which each index `[K (n+1) : K n]`
  is finite. (Let `N_i` be a sum of coset representatives of `K i / K 0`. The left ideal generated
  by all `[K i : K 0] - N_i` does not have finitely generated coinvariants.) In particular `G` has
  no infinite locally finite subgroup, and no subgroup such as `ℤ[1/2]`.
- `H2`: the amenable core, for a chain in which no `H n` has a proper overgroup of finite index.
  This core is the remaining open part of the source question.
-/

namespace OMA.R_mo_474516_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1

private lemma exists_reps {G : Type} [Group G] (K L : Subgroup G) (hKL : K < L) (hfin : K.relIndex L ≠ 0) :
    ∃ A : Finset G, (∀ t ∈ A, t ∈ L) ∧ 2 ≤ A.card ∧
      ∀ c ∈ L, ∃ t ∈ A, c * t ∈ K ∧ ∀ u ∈ A, c * u ∈ K → u = t := by
  classical
  let S : Subgroup L := K.subgroupOf L
  have hS : S.index ≠ 0 := hfin
  have : S.FiniteIndex := ⟨hS⟩
  have : Fintype (L ⧸ S) := Fintype.ofFinite _
  let f : L ⧸ S → G := fun q => (q.out : G)
  have hf : Function.Injective f := by
    intro a b hab
    have : a.out = b.out := Subtype.ext hab
    rw [← QuotientGroup.out_eq' a, ← QuotientGroup.out_eq' b, this]
  refine ⟨Finset.univ.image f, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp ht
    exact q.out.2
  · rw [Finset.card_image_of_injective _ hf, Finset.card_univ, ← Nat.card_eq_fintype_card]
    change 2 ≤ S.index
    have h1 : S.index ≠ 1 := by
      intro h
      have : K.relIndex L = 1 := h
      rw [Subgroup.relIndex_eq_one] at this
      exact absurd (lt_of_lt_of_le hKL this) (lt_irrefl _)
    omega
  · intro c hc
    let c' : L := ⟨c, hc⟩
    have key : ∀ q : L ⧸ S, c * f q ∈ K ↔ q = (QuotientGroup.mk c'⁻¹ : L ⧸ S) := by
      intro q
      have h1 : q = (QuotientGroup.mk q.out : L ⧸ S) := (QuotientGroup.out_eq' q).symm
      conv_rhs => rw [h1, eq_comm, QuotientGroup.eq, inv_inv]
      rfl
    refine ⟨f (QuotientGroup.mk c'⁻¹), Finset.mem_image_of_mem _ (Finset.mem_univ _),
      (key _).mpr rfl, ?_⟩
    intro u hu hcu
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hu
    rw [(key q).mp hcu]


private lemma fg_of_finite_relIndex {G : Type} [Group G] (B T : Subgroup G) (hB : B.FG)
    (hBT : B < T) (hfin : B.relIndex T ≠ 0) : T.FG := by
  classical
  obtain ⟨A, hAT, _, hA⟩ := exists_reps B T hBT hfin
  have hT : T = B ⊔ Subgroup.closure (A : Set G) := by
    apply le_antisymm
    · intro c hc
      obtain ⟨t, ht, h1, _⟩ := hA c⁻¹ (T.inv_mem hc)
      have h2 : c = t * (c⁻¹ * t)⁻¹ := by group
      rw [h2]
      exact Subgroup.mul_mem _
        ((le_sup_right : _ ≤ B ⊔ Subgroup.closure (A : Set G)) (Subgroup.subset_closure ht))
        ((le_sup_left : B ≤ _) (B.inv_mem h1))
    · exact sup_le hBT.le ((Subgroup.closure_le T).mpr fun t ht => hAT t ht)
  obtain ⟨S, hS⟩ := hB
  refine ⟨S ∪ A, ?_⟩
  rw [Finset.coe_union, Subgroup.closure_union, hS, ← hT]

private lemma exists_saturated {G : Type} [Group G]
    (hch : ∀ K : ℕ → Subgroup G, (∀ n, K n < K (n + 1)) →
      ¬ ∀ n, (K n).relIndex (K (n + 1)) ≠ 0)
    (A : Subgroup G) (hA : A.FG) :
    ∃ B : Subgroup G, A ≤ B ∧ B.FG ∧ ∀ T : Subgroup G, B < T → B.relIndex T = 0 := by
  classical
  by_contra hno
  push Not at hno
  let X := {B : Subgroup G // A ≤ B ∧ B.FG}
  have hstep : ∀ B : X, ∃ C : X, B.1 < C.1 ∧ B.1.relIndex C.1 ≠ 0 := by
    rintro ⟨B, hAB, hB⟩
    obtain ⟨T, hBT, hfin⟩ := hno B hAB hB
    exact ⟨⟨T, hAB.trans hBT.le, fg_of_finite_relIndex B T hB hBT hfin⟩, hBT, hfin⟩
  choose nx hnx1 hnx2 using hstep
  let K : ℕ → X := fun n => Nat.rec ⟨A, le_rfl, hA⟩ (fun _ B => nx B) n
  exact hch (fun n => (K n).1) (fun n => hnx1 (K n)) (fun n => hnx2 (K n))

/-- H1: finitely generated ideal coinvariants exclude strictly increasing sequences of subgroups
with finite successive indices. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G],
    (∀ L : Ideal (MonoidAlgebra ℤ G),
      ∃ s : Finset (MonoidAlgebra ℤ G),
        (∀ x ∈ s, x ∈ L) ∧
        ∀ x ∈ L, ∃ y ∈ Submodule.span ℤ (s : Set (MonoidAlgebra ℤ G)),
          x - y ∈ Ideal.span {z : MonoidAlgebra ℤ G | ∃ g : G, z = MonoidAlgebra.single g (1 : ℤ) - 1} * L) →
    ∀ K : ℕ → Subgroup G, (∀ n, K n < K (n + 1)) → ¬ ∀ n, (K n).relIndex (K (n + 1)) ≠ 0

/-- H2: core contradiction for amenable groups, when no member of the chain has a proper overgroup
of finite index. -/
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
    False

theorem main : H1 → H2 → OMA.R_mo_474516_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1.H3 := by
  intro h1 h2 G _ _ H I hfg hlt hsup hcoinv hab hsat hsolv htrap hfol hperf
  classical
  have hch := h1 G hcoinv
  have hmono : Monotone H := monotone_nat_of_le_succ fun n => (hlt n).le
  have hin : ∀ A : Subgroup G, A.FG → ∃ m, A ≤ H m := by
    rintro A ⟨S, rfl⟩
    have hmem : ∀ g : G, ∃ m, g ∈ H m := by
      intro g
      have hg : g ∈ ⨆ n, H n := by rw [hsup]; trivial
      exact (Subgroup.mem_iSup_of_directed hmono.directed_le).mp hg
    choose idx hidx using hmem
    exact ⟨S.sup idx, (Subgroup.closure_le _).mpr fun g hg =>
      hmono (Finset.le_sup (f := idx) hg) (hidx g)⟩
  let X := {B : Subgroup G // B.FG ∧ ∀ T : Subgroup G, B < T → B.relIndex T = 0}
  have hstep : ∀ (n : ℕ) (A : Subgroup G), A.FG → ∃ B : X, A < B.1 ∧ H n ≤ B.1 := by
    intro n A hA
    obtain ⟨m, hm⟩ := hin A hA
    obtain ⟨B, hB, hBfg, hBs⟩ := exists_saturated hch (H (max m n + 1)) (hfg _)
    refine ⟨⟨B, hBfg, hBs⟩, ?_, ?_⟩
    · exact lt_of_le_of_lt (hm.trans (hmono (le_max_left m n))) (lt_of_lt_of_le (hlt _) hB)
    · exact (hmono ((le_max_right m n).trans (Nat.le_succ _))).trans hB
  obtain ⟨B0, hB0, _⟩ := hstep 0 (H 0) (hfg 0)
  choose nx hnx1 hnx2 using fun (n : ℕ) (B : X) => hstep n B.1 B.2.1
  let K : ℕ → X := fun n => Nat.rec B0 (fun n B => nx n B) n
  have hK0 : H 0 ≤ (K 0).1 := hB0.le
  refine h2 G (fun n => (K n).1) (fun n => (K n).2.1) (fun n => hnx1 n (K n)) ?_
    hcoinv hab hsat hsolv ?_ hfol ?_ (fun n => (K n).2.2)
  · apply le_antisymm le_top
    rw [← hsup]
    exact iSup_le fun n => (hnx2 n (K n)).trans (le_iSup (fun k => (K k).1) (n + 1))
  · intro x hx
    rcases htrap x hx with ⟨m, s, hm, hs, hsx⟩
    refine ⟨m, s, hm, hs, ?_⟩
    refine Ideal.span_mono ?_ hsx
    rintro z ⟨h, hh, rfl⟩
    exact ⟨h, hK0 hh, rfl⟩
  · intro T hT A _ φ hφ t
    exact hperf T (hK0.trans hT) A φ (fun h hh => hφ h (hK0 hh)) t

end OMA.R_mo_474516_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1
