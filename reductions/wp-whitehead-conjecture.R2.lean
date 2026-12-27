import OMAStatements.S_wp_whitehead_conjecture

-- Reduction wp-whitehead-conjecture.R2 of the Whitehead Conjecture
-- Credit: @GusEllerm

/-!
Four steps that follow the proof of the Whitehead conjecture by Laurent Bartholdi, Vasily Ionin,
Artem Kuzminskiy and Roman Mikhailov (arXiv:2612.22493), formalized in Lean by Vasily Ionin
(https://github.com/madoka-wizard/whitehead-conjecture at commit
1aae4aa7968e74661330b5635e371ce66493bca1, Apache-2.0). No code of that repository is used in this
file; the steps are stated in Mathlib terms so that each can be proved in a file of its own.

* `H1`: a system of equations over a group is solvable in a larger group when its exponent matrix is
  the identity.
* `H2`: `H1` implies that a map from a finite polygonal complex that is a counterexample can be made
  smaller, unless it violates an Euler inequality and has no balanced set of relators.
* `H3`: if counterexamples can be made smaller in this way, there are none.
* `H4`: if there are none, the conjecture holds.
-/

namespace OMA.R_wp_whitehead_conjecture_R2

open Topology unitInterval RelCWComplex

/-- Equations over groups. Take any group `G` and `m` equations `w i = 1` in `m` unknowns with
coefficients in `G`. If the exponent sum of unknown `j` in equation `i` is `1` for `i = j` and `0`
otherwise, then no nontrivial element of `G` dies in the group obtained by adding the unknowns and
the equations. -/
def H1 : Prop := ∀ (G : Type) [Group G] (m : ℕ) (w : Fin m → Monoid.Coprod G (FreeGroup (Fin m))),
    (∀ i, Abelianization.of (w i).snd = .of (.of i)) →
    ∀ g, .inl g ∈ Subgroup.normalClosure (Set.range w) → g = 1

/-- If the statement of `H1` holds, a counterexample can be made smaller until it satisfies an Euler
inequality.

`Q v e d s n b` is the 2-complex with `v` vertices, `e` edges (edge `a` runs from `s (a, false)` to
`s (a, true)`) and `d` faces. Face `k` is a square whose bottom side reads the word `b k` of `n k`
signed edges and whose other three sides are collapsed to a point.

`P B z` says that there is an essential map `f` from a finite connected complex `X` of this kind to
the presentation complex `Q 1 l m _ n w` of the words `w j`, where
* `f` sends edges to edges by `p` and faces to faces by `c`, keeping orientation and position;
* the words `w j` extend, with extra generators `U` and extra relators `q`, to a presentation of the
  trivial group whose relators are linearly independent in the free abelian group on the generators;
* the fundamental group of `X` does not map onto `ℤ`;
* `z t` counts the letters, and the different generators, in the relators covered by at least `t`
  faces;
* if `B` holds, then either `X` has at most as many vertices and faces as edges (counting those that
  occur in faces), or some nonempty set of relators uses only as many generators as it has members.

The conclusion: from `P True z` one gets `P False y` with `y` smaller than `z` at the last place
where they differ. -/
def H2 : Prop := (∀ (G : Type) [Group G] (m : ℕ) (w : Fin m → Monoid.Coprod G (FreeGroup (Fin m))),
    (∀ i, Abelianization.of (w i).snd = .of (.of i)) →
    ∀ g, .inl g ∈ Subgroup.normalClosure (Set.range w) → g = 1) →
  let Q := fun (v e d : ℕ) (s : Fin e × Bool → Fin v) (n : Fin d → ℕ)
      (b : ∀ k, Fin (n k) → Fin e × Bool) =>
    Quot fun x y : Fin v ⊕ Fin e × I ⊕ Fin d × I × I =>
      (∃ a t, x = .inr (.inl (a, bif t then 1 else 0)) ∧ y = .inl (s (a, t))) ∨
      ∃ k t u, x = .inr (.inr (k, t, u)) ∧
        ((t = 0 ∨ t = 1 ∨ u = 1) ∧ y = .inr (.inr (k, 0, 0)) ∨
        u = 0 ∧ ∃ (i : Fin (n k)) (r : I), (t * n k : ℝ) = i + r ∧
          y = .inr (.inl ((b k i).1, bif (b k i).2 then r else σ r)))
  let P := fun (B : Prop) (z : ℕ → ℕ × ℕ) => ∃ (v e d l m : ℕ) (s : Fin e × Bool → Fin v)
  (p : Fin e → Fin l) (c : Fin d → Fin m) (n : Fin m → ℕ) (w : ∀ j, Fin (n j) → Fin l × Bool)
  (b : ∀ k, Fin (n (c k)) → Fin e × Bool) (U T : Type) (q : T → FreeGroup (Fin l ⊕ U)),
  let g := Sum.elim (fun j => .map .inl (.mk (.ofFn (w j)))) q
  let X := Q v e d s (n ∘ c) b
  p.Surjective ∧ c.Surjective ∧ (∀ k i, w (c k) i = (p (b k i).1, (b k i).2) ∧
    s (b k i) = s ((b k (finRotate _ i)).1, !(b k (finRotate _ i)).2)) ∧
  Subgroup.normalClosure (Set.range g) = ⊤ ∧
  LinearIndependent ℤ (fun x => Additive.ofMul (Abelianization.of (g x))) ∧
  ConnectedSpace X ∧ (∃ x, ∀ h : FundamentalGroup X x →* Multiplicative ℤ, ¬(⇑h).Surjective) ∧
  (∃ f : C(X, Q 1 l m 0 n w), ¬f.Nullhomotopic ∧
    ∀ x, f (.mk _ x) = .mk _ (x.map 0 (.map (.map p id) (.map c id)))) ∧
  (∀ t, let S := {x : Σ j, Fin (n j) | t ≤ Nat.card {k // c k = x.1}}
    z t = (S.ncard, ((fun x => (w x.1 x.2).1) '' S).ncard)) ∧
  (B → {x | ∃ k i, s (b k i) = x}.ncard + d ≤ {x | ∃ k i, (b k i).1 = x}.ncard ∨
    ∃ (F : Finset (Fin m)) (L : Finset (Fin l)), F.Nonempty ∧ F.card = L.card ∧
    ∀ j ∈ F, ∀ i, (w j i).1 ∈ L)
  ∀ z, P True z → ∃ y t, P False y ∧ (∀ r > t, y r = z r) ∧ (y t).1 < (z t).1

/-- If counterexamples can be made smaller as in the conclusion of `H2` (written out again), then
there is no counterexample at all: `P False z` is false for every `z`. -/
def H3 : Prop := 
  let Q := fun (v e d : ℕ) (s : Fin e × Bool → Fin v) (n : Fin d → ℕ)
      (b : ∀ k, Fin (n k) → Fin e × Bool) =>
    Quot fun x y : Fin v ⊕ Fin e × I ⊕ Fin d × I × I =>
      (∃ a t, x = .inr (.inl (a, bif t then 1 else 0)) ∧ y = .inl (s (a, t))) ∨
      ∃ k t u, x = .inr (.inr (k, t, u)) ∧
        ((t = 0 ∨ t = 1 ∨ u = 1) ∧ y = .inr (.inr (k, 0, 0)) ∨
        u = 0 ∧ ∃ (i : Fin (n k)) (r : I), (t * n k : ℝ) = i + r ∧
          y = .inr (.inl ((b k i).1, bif (b k i).2 then r else σ r)))
  let P := fun (B : Prop) (z : ℕ → ℕ × ℕ) => ∃ (v e d l m : ℕ) (s : Fin e × Bool → Fin v)
  (p : Fin e → Fin l) (c : Fin d → Fin m) (n : Fin m → ℕ) (w : ∀ j, Fin (n j) → Fin l × Bool)
  (b : ∀ k, Fin (n (c k)) → Fin e × Bool) (U T : Type) (q : T → FreeGroup (Fin l ⊕ U)),
  let g := Sum.elim (fun j => .map .inl (.mk (.ofFn (w j)))) q
  let X := Q v e d s (n ∘ c) b
  p.Surjective ∧ c.Surjective ∧ (∀ k i, w (c k) i = (p (b k i).1, (b k i).2) ∧
    s (b k i) = s ((b k (finRotate _ i)).1, !(b k (finRotate _ i)).2)) ∧
  Subgroup.normalClosure (Set.range g) = ⊤ ∧
  LinearIndependent ℤ (fun x => Additive.ofMul (Abelianization.of (g x))) ∧
  ConnectedSpace X ∧ (∃ x, ∀ h : FundamentalGroup X x →* Multiplicative ℤ, ¬(⇑h).Surjective) ∧
  (∃ f : C(X, Q 1 l m 0 n w), ¬f.Nullhomotopic ∧
    ∀ x, f (.mk _ x) = .mk _ (x.map 0 (.map (.map p id) (.map c id)))) ∧
  (∀ t, let S := {x : Σ j, Fin (n j) | t ≤ Nat.card {k // c k = x.1}}
    z t = (S.ncard, ((fun x => (w x.1 x.2).1) '' S).ncard)) ∧
  (B → {x | ∃ k i, s (b k i) = x}.ncard + d ≤ {x | ∃ k i, (b k i).1 = x}.ncard ∨
    ∃ (F : Finset (Fin m)) (L : Finset (Fin l)), F.Nonempty ∧ F.card = L.card ∧
    ∀ j ∈ F, ∀ i, (w j i).1 ∈ L)
  (∀ z, P True z → ∃ y t, P False y ∧ (∀ r > t, y r = z r) ∧ (y t).1 < (z t).1) →
  ∀ z, ¬P False z

/-- If every map as in `P False z` is homotopic to a constant (the conclusion of `H3` with the
counting data left out), then the Whitehead conjecture holds. -/
def H4 : Prop := 
  let Q := fun (v e d : ℕ) (s : Fin e × Bool → Fin v) (n : Fin d → ℕ)
      (b : ∀ k, Fin (n k) → Fin e × Bool) =>
    Quot fun x y : Fin v ⊕ Fin e × I ⊕ Fin d × I × I =>
      (∃ a t, x = .inr (.inl (a, bif t then 1 else 0)) ∧ y = .inl (s (a, t))) ∨
      ∃ k t u, x = .inr (.inr (k, t, u)) ∧
        ((t = 0 ∨ t = 1 ∨ u = 1) ∧ y = .inr (.inr (k, 0, 0)) ∨
        u = 0 ∧ ∃ (i : Fin (n k)) (r : I), (t * n k : ℝ) = i + r ∧
          y = .inr (.inl ((b k i).1, bif (b k i).2 then r else σ r)))
  (∀ (v e d l m : ℕ) (s : Fin e × Bool → Fin v)
    (p : Fin e → Fin l) (c : Fin d → Fin m) (n : Fin m → ℕ) (w : ∀ j, Fin (n j) → Fin l × Bool)
    (b : ∀ k, Fin (n (c k)) → Fin e × Bool) (U T : Type) (q : T → FreeGroup (Fin l ⊕ U)),
    let g := Sum.elim (fun j => .map .inl (.mk (.ofFn (w j)))) q
    let X := Q v e d s (n ∘ c) b
    p.Surjective → c.Surjective → (∀ k i, w (c k) i = (p (b k i).1, (b k i).2) ∧
      s (b k i) = s ((b k (finRotate _ i)).1, !(b k (finRotate _ i)).2)) →
    Subgroup.normalClosure (Set.range g) = ⊤ →
    LinearIndependent ℤ (fun x => Additive.ofMul (Abelianization.of (g x))) →
    ConnectedSpace X → (∃ x, ∀ h : FundamentalGroup X x →* Multiplicative ℤ, ¬(⇑h).Surjective) →
    ∀ f : C(X, Q 1 l m 0 n w),
      (∀ x, f (.mk _ x) = .mk _ (x.map 0 (.map (.map p id) (.map c id)))) → f.Nullhomotopic) →
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C],
  (skeleton C 2 : Set X) = C → (∀ n ≥ 2, ∀ x : C, Subsingleton (π_ n C x)) →
  ∀ E : Subcomplex C, IsConnected (E : Set X) →
  ∀ n ≥ 2, ∀ x : (E : Set X), Subsingleton (π_ n (E : Set X) x)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_wp_whitehead_conjecture.main :=
  fun h1 h2 h3 h4 => h4 fun v e d l m s p c n w b U T q hp hc hw hg hi hX hz f hf =>
    by_contra fun hn => h3 (h2 h1) _ ⟨v, e, d, l, m, s, p, c, n, w, b, U, T, q, hp, hc, hw, hg, hi,
      hX, hz, ⟨f, hn, hf⟩, fun _ => rfl, False.elim⟩

end OMA.R_wp_whitehead_conjecture_R2
