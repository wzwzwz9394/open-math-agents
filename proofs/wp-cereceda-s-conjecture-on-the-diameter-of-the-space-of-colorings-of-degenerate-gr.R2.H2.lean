-- Credit: @longvvy
import OMAReductions.R_wp_cereceda_s_conjecture_on_the_diameter_of_the_space_of_colorings_of_degenerate_gr_R2

open OMA.S_wp_cereceda_s_conjecture_on_the_diameter_of_the_space_of_colorings_of_degenerate_gr
open SimpleGraph Finset

namespace CerecedaConnectivity

private lemma adj_of_single_change {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (a b : G.Coloring (Fin k)) (v : V) (hdiff : a v ≠ b v) (hsame : ∀ w ≠ v, a w = b w) :
    (recoloringGraph G k).Adj a b := by
  refine ⟨?_, ?_⟩
  · intro hab
    exact hdiff (congrArg (fun c => c v) hab)
  · exact Or.inl ⟨v, hdiff, hsame⟩

private lemma reachable_of_agree_except {V : Type*} [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    (a b : G.Coloring (Fin k)) (v : V) (hsame : ∀ w ≠ v, a w = b w) :
    (recoloringGraph G k).Reachable a b := by
  by_cases h : a v = b v
  · have hab : a = b := DFunLike.ext a b fun x => by
      by_cases hx : x = v
      · subst hx; exact h
      · exact hsame x hx
    subst hab
    exact Reachable.refl _
  · exact (adj_of_single_change a b v h hsame).reachable

private def updateColor {V : Type*} [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    (a : G.Coloring (Fin k)) (v : V) (col : Fin k)
    (hvalid : ∀ u, G.Adj v u → a u ≠ col) : G.Coloring (Fin k) :=
  SimpleGraph.Coloring.mk (Function.update a v col) fun {x y} hxy => by
    by_cases hx : x = v
    · subst hx
      have hy : y ≠ x := hxy.ne.symm
      simp only [Function.update_self, Function.update_of_ne hy]
      exact (hvalid y hxy).symm
    · by_cases hy : y = v
      · subst hy
        simp only [Function.update_self, Function.update_of_ne hx]
        exact hvalid x hxy.symm
      · simp only [Function.update_of_ne hx, Function.update_of_ne hy]
        exact a.valid hxy

private lemma updateColor_apply {V : Type*} [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    (a : G.Coloring (Fin k)) (v : V) (col : Fin k)
    (hvalid : ∀ u, G.Adj v u → a u ≠ col) (x : V) :
    updateColor a v col hvalid x = Function.update a v col x :=
  rfl

private lemma isDegenerate_induce {V : Type*} [DecidableEq V] (G : SimpleGraph V) (d : ℕ)
    (hdeg : IsDegenerate G d) (v : V) :
    IsDegenerate (G.induce {x : V | x ≠ v}) d := by
  classical
  intro S hS
  let f : ({x : V | x ≠ v} : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let S' : Finset V := S.map f
  have hS' : S'.Nonempty := hS.map
  obtain ⟨u, hu, hcard⟩ := hdeg S' hS'
  rw [mem_map] at hu
  obtain ⟨u₀, hu₀, rfl⟩ := hu
  refine ⟨u₀, hu₀, ?_⟩
  have hsub : Subtype.val '' ((S : Set ({x : V | x ≠ v} : Set V)) ∩
        (G.induce {x : V | x ≠ v}).neighborSet u₀) ⊆
      (S' : Set V) ∩ G.neighborSet u₀.val := by
    rintro _ ⟨w, ⟨hwS, hwAdj⟩, rfl⟩
    refine ⟨?_, hwAdj⟩
    simp only [S', mem_coe, mem_map]
    exact ⟨w, hwS, rfl⟩
  have hle : ((S : Set ({x : V | x ≠ v} : Set V)) ∩
        (G.induce {x : V | x ≠ v}).neighborSet u₀).ncard ≤
      ((S' : Set V) ∩ G.neighborSet u₀.val).ncard := by
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
    exact Set.ncard_le_ncard hsub (Set.toFinite _)
  exact hle.trans hcard

private def restrictColoring {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (v : V) (a : G.Coloring (Fin k)) : (G.induce {x : V | x ≠ v}).Coloring (Fin k) :=
  SimpleGraph.Coloring.mk (fun x => a x.val) fun hxy => a.valid hxy

private lemma lift_step {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {d : ℕ} (v : V)
    (hv : (((Finset.univ : Finset V) : Set V) ∩ G.neighborSet v).ncard ≤ d)
    (c₁ : G.Coloring (Fin (d + 2)))
    (c₂' : (G.induce {x : V | x ≠ v}).Coloring (Fin (d + 2)))
    (hadj : (recoloringGraph (G.induce {x : V | x ≠ v}) (d + 2)).Adj
      (restrictColoring v c₁) c₂') :
    ∃ c₂ : G.Coloring (Fin (d + 2)),
      restrictColoring v c₂ = c₂' ∧ (recoloringGraph G (d + 2)).Reachable c₁ c₂ := by
  classical
  have hrel : ∃ w : ({x : V | x ≠ v} : Set V), c₁ w.val ≠ c₂' w ∧ ∀ u ≠ w, c₁ u.val = c₂' u := by
    rcases hadj.2 with h | h
    · exact h
    · obtain ⟨w, hw, hsame⟩ := h
      exact ⟨w, hw.symm, fun u hu => (hsame u hu).symm⟩
  obtain ⟨w, _, hsame⟩ := hrel
  let nbrs : Finset V := Finset.univ.filter (fun u => G.Adj v u)
  have hnbrs_eq : (nbrs : Set V) = ((Finset.univ : Finset V) : Set V) ∩ G.neighborSet v := by
    ext u
    simp [nbrs, SimpleGraph.mem_neighborSet]
  have hnbrs_card : nbrs.card ≤ d := by
    rw [← Set.ncard_coe_finset, hnbrs_eq]
    exact hv
  let forb : Finset (Fin (d + 2)) := insert (c₂' w) (nbrs.image (fun u => c₁ u))
  have hforb_card : forb.card ≤ d + 1 := by
    calc forb.card ≤ (nbrs.image (fun u => c₁ u)).card + 1 := Finset.card_insert_le _ _
      _ ≤ nbrs.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ ≤ d + 1 := Nat.add_le_add_right hnbrs_card 1
  have hlt : forb.card < (Finset.univ : Finset (Fin (d + 2))).card := by
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨col, _, hcol⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hcol_ne_w : col ≠ c₂' w := fun h => hcol (by simp [forb, h])
  have hcol_nbr : ∀ u, G.Adj v u → c₁ u ≠ col := by
    intro u hu heq
    apply hcol
    refine Finset.mem_insert_of_mem ?_
    exact Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, heq⟩
  let c₁_mid : G.Coloring (Fin (d + 2)) := updateColor c₁ v col hcol_nbr
  have hreach1 : (recoloringGraph G (d + 2)).Reachable c₁ c₁_mid := by
    refine reachable_of_agree_except c₁ c₁_mid v fun u hu => ?_
    rw [show c₁_mid u = Function.update c₁ v col u from updateColor_apply c₁ v col hcol_nbr u]
    rw [Function.update_of_ne hu]
  have hmid_val : ∀ u : ({x : V | x ≠ v} : Set V), c₁_mid u.val = c₁ u.val := by
    intro u
    rw [show c₁_mid u.val = Function.update c₁ v col u.val from
      updateColor_apply c₁ v col hcol_nbr u.val]
    exact Function.update_of_ne u.property _ _
  have hmid_v : c₁_mid v = col := by
    rw [show c₁_mid v = Function.update c₁ v col v from updateColor_apply c₁ v col hcol_nbr v]
    exact Function.update_self v col c₁
  have hvalid2 : ∀ u, G.Adj w.val u → c₁_mid u ≠ c₂' w := by
    intro u hu
    by_cases huv : u = v
    · subst huv
      rw [hmid_v]
      exact hcol_ne_w
    · let u' : ({x : V | x ≠ v} : Set V) := ⟨u, huv⟩
      have huw : u' ≠ w := fun h => hu.ne (congrArg Subtype.val h).symm
      rw [show u = u'.val from rfl, hmid_val u', hsame u' huw]
      exact (c₂'.valid (show (G.induce {x : V | x ≠ v}).Adj w u' from hu)).symm
  let c₂ : G.Coloring (Fin (d + 2)) := updateColor c₁_mid w.val (c₂' w) hvalid2
  have hreach2 : (recoloringGraph G (d + 2)).Reachable c₁_mid c₂ := by
    refine reachable_of_agree_except c₁_mid c₂ w.val fun u hu => ?_
    rw [show c₂ u = Function.update c₁_mid w.val (c₂' w) u from
      updateColor_apply c₁_mid w.val (c₂' w) hvalid2 u]
    rw [Function.update_of_ne hu]
  refine ⟨c₂, ?_, hreach1.trans hreach2⟩
  refine DFunLike.ext _ _ fun u => ?_
  show c₂ u.val = c₂' u
  rw [show c₂ u.val = Function.update c₁_mid w.val (c₂' w) u.val from
    updateColor_apply c₁_mid w.val (c₂' w) hvalid2 u.val]
  by_cases huw : u = w
  · subst huw
    exact Function.update_self _ _ _
  · have hval_ne : u.val ≠ w.val := fun h => huw (Subtype.ext h)
    rw [Function.update_of_ne hval_ne, hmid_val u, hsame u huw]

private lemma lift_walk {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {d : ℕ} (v : V)
    (hv : (((Finset.univ : Finset V) : Set V) ∩ G.neighborSet v).ncard ≤ d)
    {a' b' : (G.induce {x : V | x ≠ v}).Coloring (Fin (d + 2))}
    (p : (recoloringGraph (G.induce {x : V | x ≠ v}) (d + 2)).Walk a' b') :
    ∀ a : G.Coloring (Fin (d + 2)), restrictColoring v a = a' →
      ∃ b : G.Coloring (Fin (d + 2)),
        restrictColoring v b = b' ∧ (recoloringGraph G (d + 2)).Reachable a b := by
  induction p with
  | nil =>
    intro a ha
    exact ⟨a, ha, Reachable.refl _⟩
  | @cons x y z hxy rest ih =>
    intro a ha
    subst ha
    obtain ⟨c, hc, hreach1⟩ := lift_step v hv a y hxy
    obtain ⟨b, hb, hreach2⟩ := ih c hc
    exact ⟨b, hb, hreach1.trans hreach2⟩

private lemma connected_aux :
    ∀ (n : ℕ) {V : Type*} [Fintype V] [DecidableEq V],
      Fintype.card V = n →
      ∀ (d : ℕ) (G : SimpleGraph V), IsDegenerate G d →
        ∀ a b : G.Coloring (Fin (d + 2)), (recoloringGraph G (d + 2)).Reachable a b
  | 0, V, _, _, hcard, d, G, _, a, b => by
    have hempty : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard
    have hab : a = b := DFunLike.ext a b fun x => (IsEmpty.false x).elim
    subst hab
    exact Reachable.refl _
  | n + 1, V, _, _, hcard, d, G, hdeg, a, b => by
    have hne : (Finset.univ : Finset V).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h
      have : Fintype.card V = 0 := by
        rw [← Finset.card_univ, h, Finset.card_empty]
      omega
    obtain ⟨v, _, hv⟩ := hdeg Finset.univ hne
    have hcard' : Fintype.card ({x : V | x ≠ v} : Set V) = n := by
      change Fintype.card {x : V // ¬ (x = v)} = n
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard]
      omega
    have hdeg' : IsDegenerate (G.induce {x : V | x ≠ v}) d := isDegenerate_induce G d hdeg v
    have hreach' := connected_aux n hcard' d (G.induce {x : V | x ≠ v}) hdeg'
      (restrictColoring v a) (restrictColoring v b)
    obtain ⟨p⟩ := hreach'
    obtain ⟨b₁, hb₁, hreach1⟩ := lift_walk v hv p a rfl
    have hreach2 : (recoloringGraph G (d + 2)).Reachable b₁ b := by
      refine reachable_of_agree_except b₁ b v fun u hu => ?_
      exact congrArg (fun c => c ⟨u, hu⟩) hb₁
    exact hreach1.trans hreach2

end CerecedaConnectivity

theorem OMA.solution :
    OMA.R_wp_cereceda_s_conjecture_on_the_diameter_of_the_space_of_colorings_of_degenerate_gr_R2.H2 := by
  intro d n G hdeg a b
  have hreach := CerecedaConnectivity.connected_aux n (Fintype.card_fin n) d G hdeg a b
  exact SimpleGraph.edist_ne_top_iff_reachable.mpr hreach
