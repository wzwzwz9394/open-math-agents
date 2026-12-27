import OMAReductions.R_bipartite_strong_chromatic_index_delta_squared_R1

-- Reduction bipartite-strong-chromatic-index-delta-squared.R1.H2.R1
-- Credit: @qixingyiguan

/-!
Keep conflicts in the ambient graph even when only some edges are coloured.
In a minimal obstruction every one-edge deletion forces all colours around the
deleted edge. Further, no two nonconflicting edges have comparable open
neighbourhoods. The latter gives three distinct vertices outside one neighbourhood,
ruling out all nonclique obstructions of order at most d² + 2.
-/

namespace OMA.R_bipartite_strong_chromatic_index_delta_squared_R1_H2_R1

open SimpleGraph Finset OMA.S_bipartite_strong_chromatic_index_delta_squared

/-- The strong clique problem, involving no colours. -/
def H1 : Prop :=
  ∀ d : ℕ, 4 ≤ d → ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsBipartite → G.IsRegularOfDegree d → ∀ S : Finset G.edgeSet,
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → (strongConflictGraph G).Adj x y) → S.card ≤ d^2

/-- Peel a nonsingleton induced matching from a large, locally dense subset
without dominated vertices. Only the rest must fit in the smaller palette. -/
def H2 : Prop :=
  ∀ d : ℕ, 4 ≤ d → ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsBipartite → G.IsRegularOfDegree d → ∀ S : Finset G.edgeSet,
    let C := strongConflictGraph G
    d^2 + 3 ≤ S.card →
    (∀ x ∈ S, ∃ T ⊆ S, T.card = d^2 ∧ ∀ y ∈ T, C.Adj x y) →
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ C.Adj x y → ∃ z ∈ S, C.Adj x z ∧ ¬ C.Adj y z) →
    (∀ T ⊆ S, (∀ x ∈ T, ∀ y ∈ T, x ≠ y → C.Adj x y) → T.card ≤ d^2) →
    (∀ T ⊂ S, ∃ c : G.edgeSet → Fin (d^2), ∀ x ∈ T, ∀ y ∈ T, C.Adj x y → c x ≠ c y) →
    ∃ I ⊆ S, 2 ≤ I.card ∧ (∀ x ∈ I, ∀ y ∈ I, ¬ C.Adj x y) ∧
      ∃ c : G.edgeSet → Fin (d^2 - 1),
        ∀ x ∈ S, x ∉ I → ∀ y ∈ S, y ∉ I → C.Adj x y → c x ≠ c y

/-- A colour omitted by the neighbourhood can be put back at x. -/
lemma saturation {X : Type} (C : SimpleGraph X) (S : Finset X) (q : ℕ)
    (bad : ¬ ∃ c : X → Fin q, ∀ u ∈ S, ∀ v ∈ S, C.Adj u v → c u ≠ c v)
    (x : X) (c : X → Fin q)
    (hc : ∀ u ∈ S, u ≠ x → ∀ v ∈ S, v ≠ x → C.Adj u v → c u ≠ c v)
    (a : Fin q) : ∃ y ∈ S, C.Adj x y ∧ c y = a := by
  classical
  by_contra! h
  apply bad
  refine ⟨fun u => if u = x then a else c u, ?_⟩
  intro u hu v hv e
  dsimp only
  by_cases ux : u = x
  · subst u
    rw [if_pos rfl, if_neg e.ne']
    exact (h v hv e).symm
  by_cases vx : v = x
  · subst v
    rw [if_neg e.ne, if_pos rfl]
    exact h u hu e.symm
  rw [if_neg ux, if_neg vx]
  exact hc u hu ux v hv vx e

theorem main : H1 → H2 → OMA.R_bipartite_strong_chromatic_index_delta_squared_R1.H2 := by
  classical
  intro clique peel d hd V _ G _ bip reg
  let C := strongConflictGraph G
  let q := d^2
  have hq : 0 < q := pow_pos (by omega : 0 < d) 2
  have paint (S : Finset G.edgeSet) :
      ∃ c : G.edgeSet → Fin q, ∀ x ∈ S, ∀ y ∈ S, C.Adj x y → c x ≠ c y := by
    refine Finset.strongInductionOn S ?_
    intro S ih
    by_contra bad
    have del (x : G.edgeSet) (hx : x ∈ S) :
        ∃ c : G.edgeSet → Fin q,
          ∀ u ∈ S, u ≠ x → ∀ v ∈ S, v ≠ x → C.Adj u v → c u ≠ c v := by
      obtain ⟨c, hc⟩ := ih _ (erase_ssubset hx)
      exact ⟨c, fun u hu ux v hv vx => hc u (mem_erase.mpr ⟨ux, hu⟩)
        v (mem_erase.mpr ⟨vx, hv⟩)⟩
    have dense (x : G.edgeSet) (hx : x ∈ S) :
        ∃ T ⊆ S, T.card = q ∧ ∀ y ∈ T, C.Adj x y := by
      obtain ⟨c, hc⟩ := del x hx
      choose f fs fe fc using saturation C S q bad x c hc
      have inj : Function.Injective f := by
        intro a b eq
        exact (fc a).symm.trans ((congrArg c eq).trans (fc b))
      refine ⟨univ.image f, ?_, by rw [card_image_of_injective _ inj, card_univ, Fintype.card_fin], ?_⟩
      · intro y hy
        obtain ⟨i, _, rfl⟩ := mem_image.mp hy
        exact fs i
      · intro y hy
        obtain ⟨i, _, rfl⟩ := mem_image.mp hy
        exact fe i
    have priv (x : G.edgeSet) (hx : x ∈ S) (y : G.edgeSet) (hy : y ∈ S)
        (ne : x ≠ y) (_ : ¬ C.Adj x y) : ∃ z ∈ S, C.Adj x z ∧ ¬ C.Adj y z := by
      obtain ⟨c, hc⟩ := del x hx
      obtain ⟨z, hz, xz, col⟩ := saturation C S q bad x c hc (c y)
      exact ⟨z, hz, xz, fun yz => hc y hy ne.symm z hz xz.ne' yz col.symm⟩
    have nq : ¬ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → C.Adj x y := by
      intro complete
      have upper : S.card ≤ q := clique d hd V G bip reg S complete
      obtain ⟨x, hx⟩ : S.Nonempty := by
        by_contra hem
        apply bad
        refine ⟨fun _ => ⟨0,hq⟩, ?_⟩
        intro u hu
        exact (hem ⟨u,hu⟩).elim
      obtain ⟨T, sub, size, edges⟩ := dense x hx
      have lt := card_lt_card (show T ⊂ S from ⟨sub, fun back => (edges x (back hx)).ne rfl⟩)
      omega
    push Not at nq
    obtain ⟨x,hx,y,hy,ne,xy⟩ := nq
    obtain ⟨z,hz,xz,yz⟩ := priv x hx y hy ne xy
    obtain ⟨T, sub, size, edges⟩ := dense y hy
    have zy : z ≠ y := fun h => xy (h ▸ xz)
    have big : q + 3 ≤ S.card := by
      have incl : insert x (insert y (insert z T)) ⊆ S :=
        insert_subset hx (insert_subset hy (insert_subset hz sub))
      have outz : z ∉ T := fun h => yz (edges z h)
      have outy : y ∉ insert z T := by
        rw [mem_insert]
        exact fun h => h.elim zy.symm (fun m => (edges y m).ne rfl)
      have outx : x ∉ insert y (insert z T) := by
        rw [mem_insert, mem_insert]
        exact fun h => h.elim ne (fun h' => h'.elim xz.ne (fun m => xy (edges x m).symm))
      have cnt := card_le_card incl
      rw [card_insert_of_notMem outx, card_insert_of_notMem outy,
        card_insert_of_notMem outz, size] at cnt
      exact cnt
    obtain ⟨I, _, _, stable, c, hc⟩ :=
      peel d hd V G bip reg S big dense priv (fun U _ => clique d hd V G bip reg U) ih
    let lift : Fin (q-1) → Fin q := fun i => ⟨i.val+1, by omega⟩
    apply bad
    refine ⟨fun u => if u ∈ I then ⟨0,hq⟩ else lift (c u), ?_⟩
    intro u hu v hv uv
    dsimp only
    by_cases ui : u ∈ I <;> by_cases vi : v ∈ I
    · exact (stable u ui v vi uv).elim
    · rw [if_pos ui, if_neg vi]
      intro eq
      exact (Nat.succ_ne_zero _).symm (congrArg Fin.val eq)
    · rw [if_neg ui, if_pos vi]
      intro eq
      exact (Nat.succ_ne_zero _).symm (congrArg Fin.val eq.symm)
    · rw [if_neg ui, if_neg vi]
      intro eq
      exact hc u hu ui v hv vi uv (Fin.ext (Nat.succ.inj (congrArg Fin.val eq)))
  obtain ⟨c,hc⟩ := paint univ
  have col : C.Colorable q :=
    ⟨SimpleGraph.Coloring.mk c (fun {x y} e => hc x (mem_univ _) y (mem_univ _) e)⟩
  exact col.chromaticNumber_le

end OMA.R_bipartite_strong_chromatic_index_delta_squared_R1_H2_R1
