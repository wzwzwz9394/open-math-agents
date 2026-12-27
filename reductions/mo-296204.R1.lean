import OMAStatements.S_mo_296204

/-!
# Reduction mo-296204.R1

Separate positive recognition from the search for a disk that cannot
be covered by a finite packing. Two geometric implications are needed.
A global tiling must supply finite patches even though compactness alone
does not extract a finite subcover from a closed cover. Conversely the
patches need not be nested. Ask for a packing retaining points covered
eventually along any sequence of finite packings.

The local test still permits arbitrary translations and rotations and
uses the given even-odd region. No lattice, reflection, periodicity or
rational coordinates of placements are assumed. In particular the
positive recognition question is not settled by enumerating periodic
certificates without a completeness theorem.
Credit: @TheBeems
-/

namespace OMA.R_mo_296204_R1

open OMA.S_mo_296204

/-- Semidecision of positive instances, separately for each arity. -/
def H1 : Prop := ∀ n : ℕ, 2 < n → REPred (Tileable (n := n))

/-- Finite patch extraction from an actual tiling. -/
def H2 : Prop := ∀ n : ℕ, 2 < n → ∀ p : Polygon ℂ n, TilesPlane (region p) →
    ∀ k : ℕ, ∃ G : Set (Circle × ℂ), G.Finite ∧
      G.PairwiseDisjoint (fun g => interior (place (region p) g)) ∧
      ∀ z : ℂ, ‖z‖ ≤ (k : ℝ) → z ∈ ⋃ g ∈ G, place (region p) g

/-- Compactness requirement for packings, without a covering assumption. -/
def H3 : Prop := ∀ n : ℕ, 2 < n → ∀ p : Polygon ℂ n,
    ∀ F : ℕ → Set (Circle × ℂ), (∀ k, (F k).Finite) →
    (∀ k, (F k).PairwiseDisjoint (fun g => interior (place (region p) g))) →
    ∃ G : Set (Circle × ℂ), G.PairwiseDisjoint (fun g => interior (place (region p) g)) ∧
      ∀ z : ℂ, (∃ K : ℕ, ∀ k ≥ K, z ∈ ⋃ g ∈ F k, place (region p) g) →
        z ∈ ⋃ g ∈ G, place (region p) g

/-- Recognize collinearity or failure at some finite disk radius. -/
def H4 : Prop := ∀ n : ℕ, 2 < n → REPred (fun v : Fin n → ℕ × ℕ =>
  let p : Polygon ℂ n := ⟨fun i => (v i).1 + (v i).2 * Complex.I⟩
  ¬ (¬ Collinear ℝ (Set.range p.vertices) ∧
    ∀ k : ℕ, ∃ G : Set (Circle × ℂ), G.Finite ∧
      G.PairwiseDisjoint (fun g => interior (place (region p) g)) ∧
      ∀ z : ℂ, ‖z‖ ≤ (k : ℝ) → z ∈ ⋃ g ∈ G, place (region p) g))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_296204.main := by
  intro hpos extract retain detect n hn
  apply (ComputablePred.computable_iff_re_compl_re' (p := Tileable (n := n))).2
  refine ⟨hpos n hn, (detect n hn).of_eq ?_⟩
  intro v
  let p : Polygon ℂ n := ⟨fun i => (v i).1 + (v i).2 * Complex.I⟩
  apply not_congr
  constructor
  · rintro ⟨hcol, hall⟩
    choose F hf hd hc using hall
    obtain ⟨G, hG, hcover⟩ := retain n hn p F hf hd
    refine ⟨hcol, G, ?_, hG⟩
    apply Set.eq_univ_of_forall
    intro z
    apply hcover z
    obtain ⟨K, hK⟩ := exists_nat_ge ‖z‖
    refine ⟨K, ?_⟩
    intro k hk
    exact hc k z (hK.trans (by exact_mod_cast hk))
  · rintro ⟨hcol, htile⟩
    exact ⟨hcol, extract n hn p htile⟩

end OMA.R_mo_296204_R1
