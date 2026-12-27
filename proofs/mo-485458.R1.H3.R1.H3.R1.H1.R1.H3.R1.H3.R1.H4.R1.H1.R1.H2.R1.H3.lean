import OMAReductions.R_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open scoped BigOperators Classical

namespace OMA.P_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3

private noncomputable def neighborCount {n : ℕ} (G : SimpleGraph (Fin n))
    (B : Finset (Fin n)) (i : Fin n) : ℕ :=
  (B.filter (G.Adj i)).card

private def Goal : Prop :=
  ∀ (n k : ℕ) (G : SimpleGraph (Fin n)) (S : Finset (Fin n)),
    S.Nonempty → (∀ i ∈ S, 2 * k ≤ neighborCount G S i) →
    ∃ e : Fin k ⊕ Fin k ↪ S,
      ∀ j, G.Adj (e (Sum.inl j)).1 (e (Sum.inr j)).1

theorem solveMatching : Goal := by
  classical
  intro n k G
  induction k with
  | zero =>
    intro S _ _
    let e : Fin 0 ⊕ Fin 0 ↪ S := Function.Embedding.ofIsEmpty
    exact ⟨e, fun j => j.elim0⟩
  | succ k ih =>
    intro S hS hDeg
    obtain ⟨u, hu⟩ := hS
    have hpos : 0 < (S.filter (G.Adj u)).card :=
      lt_of_lt_of_le (by omega) (hDeg u hu)
    obtain ⟨v, hv'⟩ := Finset.card_pos.mp hpos
    obtain ⟨hv, huv⟩ := Finset.mem_filter.mp hv'
    let T := (S.erase u).erase v
    have hTS : T ⊆ S := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    have hNon : T.Nonempty := by
      have hc : (S.filter (G.Adj u)).card ≤ (S.erase u).card := by
        apply Finset.card_le_card
        intro w hw
        have ⟨hwS, huw⟩ := Finset.mem_filter.mp hw
        exact Finset.mem_erase.mpr ⟨(G.ne_of_adj huw).symm, hwS⟩
      have he := (Finset.pred_card_le_card_erase (a := v) (s := S.erase u))
      apply Finset.card_pos.mp
      change 0 < ((S.erase u).erase v).card
      have hd := hDeg u hu
      change 2 * (k + 1) ≤ (S.filter (G.Adj u)).card at hd
      omega
    have hDegT (i) (hi : i ∈ T) : 2 * k ≤ neighborCount G T i := by
      have hdeg := hDeg i (hTS hi)
      have he₁ := (Finset.pred_card_le_card_erase (a := u) (s := S.filter (G.Adj i)))
      have he₂ := (Finset.pred_card_le_card_erase (a := v) (s := (S.filter (G.Adj i)).erase u))
      have hfilter : T.filter (G.Adj i) = ((S.filter (G.Adj i)).erase u).erase v := by
        ext w
        simp [T, and_assoc, and_left_comm]
      change 2 * (k + 1) ≤ (S.filter (G.Adj i)).card at hdeg
      change 2 * k ≤ (T.filter (G.Adj i)).card
      rw [hfilter]
      omega
    obtain ⟨e, he⟩ := ih T hNon hDegT
    let lift : T ↪ S := ⟨fun i => ⟨i.1, hTS i.2⟩, fun x y h => by
      apply Subtype.ext
      exact congrArg (fun w : S => w.1) h⟩
    let old := e.trans lift
    have avoidU (i) : (old i).1 ≠ u :=
      (Finset.mem_erase.mp (Finset.mem_erase.mp (e i).2).2).1
    have avoidV (i) : (old i).1 ≠ v := (Finset.mem_erase.mp (e i).2).1
    let f : Fin (k + 1) ⊕ Fin (k + 1) → S :=
      Sum.elim (Fin.cons ⟨u, hu⟩ (fun j => old (Sum.inl j)))
        (Fin.cons ⟨v, hv⟩ (fun j => old (Sum.inr j)))
    have hInjective : Function.Injective f := by
      intro i j
      rcases i with i | i <;> rcases j with j | j
      all_goals
        refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      all_goals
        simp only [f, Sum.elim_inl, Sum.elim_inr, Fin.cons_zero, Fin.cons_succ]
      all_goals
        first
        | intro _; rfl
        | intro _; exact True.intro
        | intro h; exact False.elim (G.ne_of_adj huv (congrArg Subtype.val h))
        | intro h; exact False.elim (G.ne_of_adj huv (congrArg Subtype.val h).symm)
        | intro h; exact False.elim (avoidU _ (congrArg Subtype.val h))
        | intro h; exact False.elim (avoidU _ (congrArg Subtype.val h).symm)
        | intro h; exact False.elim (avoidV _ (congrArg Subtype.val h))
        | intro h; exact False.elim (avoidV _ (congrArg Subtype.val h).symm)
        | intro h; have hh := old.injective h; simp_all
    refine ⟨⟨f, hInjective⟩, ?_⟩
    intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · exact huv
    · exact he j

end OMA.P_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3

theorem OMA.solution : OMA.R_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1.H3 :=
  OMA.P_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3.solveMatching
