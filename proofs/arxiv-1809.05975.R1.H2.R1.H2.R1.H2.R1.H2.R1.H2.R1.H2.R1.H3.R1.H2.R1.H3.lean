import OMAReductions.R_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1

-- Credit: @bigdegenenergy

namespace OMA.P_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3

open SimpleGraph
open OMA.R_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1

private abbrev Away {V : Type} (v : V) := {u : V // u ≠ v}

private abbrev Exterior {V : Type} (G : SimpleGraph V) (v : V) :=
  G.induce {u | u ≠ v}

private def Kempe {V : Type} {G : SimpleGraph V} {v : V}
    (c : (Exterior G v).Coloring (Fin 4)) (i j : Fin 4) : SimpleGraph (Away v) where
  Adj a b := (Exterior G v).Adj a b ∧ (c a = i ∨ c a = j) ∧ (c b = i ∨ c b = j)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

private def Boundary {V : Type} {G : SimpleGraph V} {v : V}
    (c : (Exterior G v).Coloring (Fin 4)) : Prop :=
  (∃ i, ∀ u : Away v, G.Adj v u.val → c u ≠ i) ∨
  ∃ a b : Away v,
    G.Adj v a.val ∧ G.Adj v b.val ∧ c a ≠ c b ∧
    (∀ u : Away v, G.Adj v u.val → c u = c a → u = a) ∧
    (∀ u : Away v, G.Adj v u.val → c u = c b → u = b) ∧
    ¬ (Kempe c (c a) (c b)).Reachable a b

private def Freeable {V : Type} {G : SimpleGraph V} {v : V}
    (c : (Exterior G v).Coloring (Fin 4)) (i : Fin 4) : Prop :=
  (∀ u : Away v, G.Adj v u.val → c u ≠ i) ∨
  ∃ (j : Fin 4) (a : Away v), i ≠ j ∧ G.Adj v a.val ∧ c a = i ∧
    ∀ u : Away v, G.Adj v u.val →
      (c u = i → (Kempe c i j).Reachable a u) ∧
      (c u = j → ¬ (Kempe c i j).Reachable a u)

private theorem extendColor {V : Type} {G : SimpleGraph V} {v : V}
    (c : (Exterior G v).Coloring (Fin 4)) (i : Fin 4)
    (free : ∀ u : Away v, G.Adj v u.val → c u ≠ i) :
    G.Colorable 4 := by
  classical
  refine ⟨Coloring.mk (fun u => if h : u ≠ v then c ⟨u, h⟩ else i) ?_⟩
  intro a b e
  by_cases ha : a ≠ v
  · by_cases hb : b ≠ v
    · simpa only [dif_pos ha, dif_pos hb] using
        c.valid (show (Exterior G v).Adj ⟨a, ha⟩ ⟨b, hb⟩ from e)
    · have h : b = v := not_ne_iff.mp hb
      subst b
      simpa only [dif_pos ha, dif_neg (not_ne_iff.mpr rfl)] using free ⟨a, ha⟩ e.symm
  · have h : a = v := not_ne_iff.mp ha
    subst a
    have hb := e.ne.symm
    simpa only [dif_pos hb, dif_neg (not_ne_iff.mpr rfl)] using (free ⟨b, hb⟩ e).symm

private theorem kempeExtend {V : Type} {G : SimpleGraph V} {v : V}
    (c : (Exterior G v).Coloring (Fin 4)) (i : Fin 4) (h : Freeable c i) :
    G.Colorable 4 := by
  classical
  rcases h with free | ⟨j, a, hij, _, _, boundary⟩
  · exact extendColor c i free
  let swap := Equiv.swap i j
  have swap_j : swap j = i := Equiv.swap_apply_right _ _
  have swap_other (k : Fin 4) (hi : k ≠ i) (hj : k ≠ j) : swap k = k :=
    Equiv.swap_apply_of_ne_of_ne hi hj
  let C (u : Away v) := (Kempe c i j).Reachable a u
  let recolor (u : Away v) := if C u then swap (c u) else c u
  have keepsEdge (u w : Away v) (e : (Exterior G v).Adj u w)
      (hu : C u) (hw : ¬ C w) : recolor u ≠ recolor w := by
    simp only [recolor, if_pos hu, if_neg hw]
    by_cases hwu : c w = i ∨ c w = j
    · by_cases huu : c u = i ∨ c u = j
      · have e' : (Kempe c i j).Adj u w := ⟨e, huu, hwu⟩
        exact (hw (hu.trans e'.reachable)).elim
      · push Not at huu
        simpa only [swap_other _ huu.1 huu.2] using c.valid e
    · push Not at hwu
      intro he
      apply c.valid e
      exact swap.injective (he.trans (swap_other _ hwu.1 hwu.2).symm)
  let c' : (Exterior G v).Coloring (Fin 4) := Coloring.mk recolor (by
    intro u w e
    by_cases hu : C u
    · by_cases hw : C w
      · simpa only [recolor, if_pos hu, if_pos hw] using
          (fun h => c.valid e (swap.injective h) : swap (c u) ≠ swap (c w))
      · exact keepsEdge u w e hu hw
    · by_cases hw : C w
      · exact (keepsEdge w u e.symm hw hu).symm
      · simpa only [recolor, if_neg hu, if_neg hw] using c.valid e)
  apply extendColor c' i
  intro u hu
  change recolor u ≠ i
  by_cases hc : C u
  · simp only [recolor, if_pos hc]
    intro he
    have hju := swap.injective (he.trans swap_j.symm)
    exact (boundary u hu).2 hju hc
  · simp only [recolor, if_neg hc]
    exact fun he => hc ((boundary u hu).1 he)

private theorem boundaryExtend {V : Type} {G : SimpleGraph V} {v : V}
    (c : (Exterior G v).Coloring (Fin 4)) (h : Boundary c) : G.Colorable 4 := by
  rcases h with ⟨i, hm⟩ | ⟨a, b, ha, _, hab, hSingleA, hSingleB, hsep⟩
  · exact extendColor c i hm
  apply kempeExtend c (c a)
  refine Or.inr ⟨c b, a, hab, ha, rfl, fun u hu => ⟨?_, ?_⟩⟩
  · intro h
    rw [hSingleA u hu h]
  · intro h
    rwa [hSingleB u hu h]

end OMA.P_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3

theorem OMA.solution : OMA.R_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3 := by
  intro V G v c hc
  exact OMA.P_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3.boundaryExtend c hc
