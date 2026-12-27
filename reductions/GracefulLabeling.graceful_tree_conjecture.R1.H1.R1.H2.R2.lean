import OMAReductions.R_GracefulLabeling_graceful_tree_conjecture_R1_H1_R1

-- Reduction GracefulLabeling.graceful_tree_conjecture.R1.H1.R1.H2.R2 of step GracefulLabeling.graceful_tree_conjecture.R1.H1.R1.H2
-- Credit: @LiamQuatrevaux

namespace OMA.R_GracefulLabeling_graceful_tree_conjecture_R1_H1_R1_H2_R2

/-!
# Compression by mirror closure at a pivot

Start from the vertex labelled zero. Follow edges avoiding a pivot p, and also
jump between vertices with labels summing to twice the pivot label. Reflecting
this entire reachable set preserves every edge length and cannot collide with
its complement. If the pivot is below the midpoint, the only obstruction is
reaching a label at least twice its label. Otherwise zero disappears.

Thus it suffices to consider trees where every feasible labelling is blocked
at every low pivot, in both orientations. Separate an attainable extreme leaf
from the case where both extremes are necessarily internal. In the leaf case
we give the explicit obstruction at its parent instead of a reachability test.
-/

open SimpleGraph

variable {V : Type} [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj]

/-- A leaf at zero whose parent is high or has its double occupied. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj] (K : ℕ),
    T.IsTree → 5 ≤ T.edgeFinset.card → (∀ c : V, ∃ v : V, v ≠ c ∧ ¬ T.Adj c v) →
    T.edgeFinset.card + 2 ≤ K → K ≤ T.edgeFinset.card + (T.edgeFinset.card - 1) / 2 →
    ∀ f : V → ℕ, Function.Injective f → (∀ v, f v ≤ K) →
    (∀ d ∈ Finset.Icc 1 T.edgeFinset.card, ∃ a b, T.Adj a b ∧ Nat.dist (f a) (f b) = d) →
    ∀ u v p, f u = 0 → f v = K → T.Adj u p → (∀ y, T.Adj u y → y = p) →
    (K ≤ 2 * f p ∨ ∃ y, f y = 2 * f p) →
    ∃ g : V → ℕ, Function.Injective g ∧ (∀ v, g v ≤ K - 1) ∧
      ∀ d ∈ Finset.Icc 1 T.edgeFinset.card, ∃ a b, T.Adj a b ∧ Nat.dist (g a) (g b) = d

/-- No zero leaf is attainable, and each low pivot has an escape path. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj] (K : ℕ),
    T.IsTree → 5 ≤ T.edgeFinset.card → (∀ c : V, ∃ v : V, v ≠ c ∧ ¬ T.Adj c v) →
    T.edgeFinset.card + 2 ≤ K → K ≤ T.edgeFinset.card + (T.edgeFinset.card - 1) / 2 →
    let valid := fun f : V → ℕ => Function.Injective f ∧ (∀ v, f v ≤ K) ∧
      ∀ d ∈ Finset.Icc 1 T.edgeFinset.card, ∃ a b, T.Adj a b ∧ Nat.dist (f a) (f b) = d
    (∃ f, valid f) →
    (∀ f, valid f → (∃ v, f v = K) ∧ ∃ u, f u = 0 ∧
      (∀ p, T.Adj u p → ∃ y, T.Adj u y ∧ y ≠ p) ∧
      ∀ p, 2 * f p < K → p ≠ u → ∃ z, 2 * f p ≤ f z ∧
        Relation.ReflTransGen (fun x y => (T.Adj x y ∧ x ≠ p ∧ y ≠ p) ∨
          f x + f y = 2 * f p) u z) →
    ∃ g : V → ℕ, Function.Injective g ∧ (∀ v, g v ≤ K - 1) ∧
      ∀ d ∈ Finset.Icc 1 T.edgeFinset.card, ∃ a b, T.Adj a b ∧ Nat.dist (g a) (g b) = d

lemma shift {K : ℕ} (f : V → ℕ) (hi : Function.Injective f) (hb : ∀ v, f v ≤ K)
    (hp : ∀ v, 0 < f v)
    (hc : ∀ d ∈ Finset.Icc 1 T.edgeFinset.card, ∃ a b, T.Adj a b ∧ Nat.dist (f a) (f b) = d) :
    ∃ g : V → ℕ, Function.Injective g ∧ (∀ v, g v ≤ K - 1) ∧
      ∀ d ∈ Finset.Icc 1 T.edgeFinset.card, ∃ a b, T.Adj a b ∧ Nat.dist (g a) (g b) = d := by
  refine ⟨fun x => f x - 1, ?_, fun x => Nat.sub_le_sub_right (hb x) 1, ?_⟩
  · intro x y e
    apply hi
    have := hp x
    have := hp y
    dsimp at e
    omega
  · intro d hd
    obtain ⟨x,y,h,e⟩ := hc d hd
    refine ⟨x,y,h,?_⟩
    have := hp x
    have := hp y
    dsimp only
    unfold Nat.dist at e ⊢
    omega

lemma foldSide {K : ℕ} (f : V → ℕ) (hi : Function.Injective f) (hb : ∀ v, f v ≤ K)
    (hc : ∀ d ∈ Finset.Icc 1 T.edgeFinset.card, ∃ a b, T.Adj a b ∧ Nat.dist (f a) (f b) = d)
    (u p : V) (hu : f u = 0) (S : V → Prop) (start : S u)
    (small : ∀ x, S x → f x < 2 * f p) (low : 2 * f p < K)
    (closed : ∀ x y, S x → f x + f y = 2 * f p → S y)
    (cut : ∀ x y, S x → T.Adj x y → ¬ S y → x = p ∨ y = p) :
    ∃ g : V → ℕ, Function.Injective g ∧ (∀ v, g v ≤ K - 1) ∧
      ∀ d ∈ Finset.Icc 1 T.edgeFinset.card, ∃ a b, T.Adj a b ∧ Nat.dist (g a) (g b) = d := by
  classical
  let g := fun x => if S x then 2 * f p - f x else f x
  apply shift T g
  · intro x y e
    apply hi
    unfold g at e
    split at e <;> split at e
    · rename_i hx hy
      have := small x hx
      have := small y hy
      omega
    · rename_i hx hy
      have := small x hx
      exact False.elim (hy (closed x y hx (by omega)))
    · rename_i hx hy
      have := small y hy
      exact False.elim (hx (closed y x hy (by omega)))
    · exact e
  · intro x
    unfold g
    split <;> have := hb x <;> omega
  · intro x
    unfold g
    split
    · rename_i h
      have := small x h
      omega
    · rename_i h
      exact Nat.pos_of_ne_zero fun e => h ((hi (e.trans hu.symm)).symm ▸ start)
  · intro d hd
    obtain ⟨x,y,h,e⟩ := hc d hd
    refine ⟨x,y,h,?_⟩
    unfold g
    unfold Nat.dist at e ⊢
    split <;> split
    · rename_i hx hy
      have := small x hx
      have := small y hy
      omega
    · rename_i hx hy
      have := small x hx
      rcases cut x y hx h hy with rfl | rfl <;> omega
    · rename_i hx hy
      have := small y hy
      rcases cut y x hy h.symm hx with rfl | rfl <;> omega
    · exact e

theorem main : H1 → H2 → OMA.R_GracefulLabeling_graceful_tree_conjecture_R1_H1_R1.H2 := by
  classical
  intro leaf internal V _ _ G _ K tree size ns lo up f fi fb fc _
  by_contra fail
  apply fail
  refine internal G K tree size ns lo up ⟨f,fi,fb,fc⟩ ?_
  rintro g ⟨gi,gb,gc⟩
  have top : ∃ v, g v = K := by
    by_contra h
    exact fail ⟨g,gi,fun x => by
      have := gb x
      have : g x ≠ K := fun e => h ⟨x,e⟩
      omega, gc⟩
  have bot : ∃ u, g u = 0 := by
    by_contra h
    exact fail (shift G g gi gb (fun x => Nat.pos_of_ne_zero fun e => h ⟨x,e⟩) gc)
  obtain ⟨u,hu⟩ := bot
  refine ⟨top,u,hu,?_,?_⟩
  · intro p hp
    by_contra h
    have only : ∀ y, G.Adj u y → y = p := fun y hy => Classical.byContradiction fun ne => h ⟨y,hy,ne⟩
    obtain ⟨v,hv⟩ := top
    by_cases obs : K ≤ 2 * g p ∨ ∃ y, g y = 2 * g p
    · exact fail (leaf G K tree size ns lo up g gi gb gc u v p hu hv hp only obs)
    push Not at obs
    have pos : 0 < g p := Nat.pos_of_ne_zero fun e => hp.ne (gi (hu.trans e.symm))
    apply fail
    refine foldSide G g gi gb gc u p hu (fun x => x = u) rfl ?_ obs.1 ?_ ?_
    · rintro x rfl
      omega
    · rintro x y rfl he
      exact False.elim (obs.2 y (by omega))
    · rintro x y rfl hxy _
      exact Or.inr (only y hxy)
  · intro p low ne
    let R := fun x y => (G.Adj x y ∧ x ≠ p ∧ y ≠ p) ∨ g x + g y = 2 * g p
    let S := Relation.ReflTransGen R u
    change ∃ z, 2 * g p ≤ g z ∧ S z
    by_contra h
    have strict : ∀ x, S x → g x < 2 * g p := fun x hx =>
      Nat.lt_of_not_ge fun ge => h ⟨x,ge,hx⟩
    apply fail
    refine foldSide G g gi gb gc u p hu S .refl strict low ?_ ?_
    · exact fun x y hx e => hx.tail (.inr e)
    · intro x y hx adj hy
      by_contra! hn
      exact hy (hx.tail (.inl ⟨adj,hn.1,hn.2⟩))

end OMA.R_GracefulLabeling_graceful_tree_conjecture_R1_H1_R1_H2_R2
