import OMAReductions.R_mo_210576_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_210576_R1_H2_R1_H3

open OMA.S_mo_210576
open scoped BigOperators

private def Balanced {V : Type} [Fintype V] (G : SimpleGraph V) (f : V → V → ZMod 3) : Prop :=
  ((∀ u v, f u v ≠ 0 → G.Adj u v) ∧ (∀ u v, f v u = -f u v)) ∧
  ∀ v, ∑ u, f u v = 2

private def incoming {V : Type} [Fintype V] (f : V → V → ZMod 3) (v : V) : Finset V :=
  Finset.univ.filter fun u => f u v = 1

private def outgoing {V : Type} [Fintype V] (f : V → V → ZMod 3) (v : V) : Finset V :=
  Finset.univ.filter fun u => f v u = 1

private def supportSize {V : Type} [Fintype V] (f : V → V → ZMod 3) : ℕ :=
  ∑ v, (outgoing f v).card

private theorem degreeTypes {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (cubic : G.IsRegularOfDegree 3) (f : V → V → ZMod 3) (hf : Balanced G f) (v : V) :
    let i := (incoming f v).card
    let o := (outgoing f v).card
    (i = 2 ∧ o = 0) ∨ (i = 0 ∧ o = 1) ∨ (i = 1 ∧ o = 2) := by
  classical
  dsimp
  have hDisjoint : Disjoint (incoming f v) (outgoing f v) := by
    apply Finset.disjoint_left.mpr
    intro u hu hu'
    have h₁ : f u v = 1 := (Finset.mem_filter.mp hu).2
    have h₂ : f v u = 1 := (Finset.mem_filter.mp hu').2
    rw [hf.1.2, h₁] at h₂
    exact (by decide +kernel : ¬ (-(1 : ZMod 3) = 1)) h₂
  have hSubset : incoming f v ∪ outgoing f v ⊆ G.neighborFinset v := by
    intro u hu
    rw [SimpleGraph.mem_neighborFinset]
    rcases Finset.mem_union.mp hu with hu | hu
    · have h : f u v = 1 := (Finset.mem_filter.mp hu).2
      exact (hf.1.1 u v (h.trans_ne one_ne_zero)).symm
    · have h : f v u = 1 := (Finset.mem_filter.mp hu).2
      exact hf.1.1 v u (h.trans_ne one_ne_zero)
  have hBound : (incoming f v).card + (outgoing f v).card ≤ 3 := by
    simpa only [Finset.card_union_of_disjoint hDisjoint, SimpleGraph.card_neighborFinset_eq_degree,
      cubic v] using Finset.card_le_card hSubset
  have sumOfBoole (p : V → Prop) [DecidablePred p] :
      ((Finset.univ.filter p).card : ZMod 3) = ∑ u, if p u then 1 else 0 :=
    Finset.natCast_card_filter p Finset.univ
  have hMod : ((incoming f v).card : ZMod 3) - ((outgoing f v).card : ZMod 3) = 2 := by
    rw [← hf.2 v]
    unfold incoming outgoing
    rw [sumOfBoole, sumOfBoole, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro u _
    rw [hf.1.2 u v]
    have eval : ∀ z : ZMod 3,
        (if z = 1 then 1 else 0) - (if -z = 1 then 1 else 0) = z := by
      decide +kernel
    exact eval _
  have test : ∀ i o : Fin 4, i.val + o.val ≤ 3 → (i.val : ZMod 3) - (o.val : ZMod 3) = 2 →
      (i.val = 2 ∧ o.val = 0) ∨ (i.val = 0 ∧ o.val = 1) ∨ (i.val = 1 ∧ o.val = 2) := by
    decide +kernel
  have hi : (incoming f v).card < 4 := by omega
  have ho : (outgoing f v).card < 4 := by omega
  exact test ⟨_, hi⟩ ⟨_, ho⟩ hBound hMod

private theorem goodDegrees {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (cubic : G.IsRegularOfDegree 3) (f : V → V → ZMod 3) (hf : Balanced G f)
    (budget : 3 * supportSize f ≤ 2 * Fintype.card V) :
    ∀ v, ((incoming f v).card = 2 ∧ (outgoing f v).card = 0) ∨
      ((incoming f v).card = 0 ∧ (outgoing f v).card = 1) := by
  classical
  have counts : (∑ v, (incoming f v).card) = ∑ v, (outgoing f v).card := by
    calc
      _ = ∑ v, ∑ u, if f u v = 1 then (1 : ℕ) else 0 := by simp [incoming]
      _ = ∑ v, ∑ u, if f v u = 1 then (1 : ℕ) else 0 := Finset.sum_comm
      _ = _ := by simp [outgoing]
  let score (v : V) := (incoming f v).card + 2 * (outgoing f v).card
  have total : (∑ v, score v) = 3 * supportSize f := by
    dsimp only [score, supportSize]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, counts]
    omega
  have each (v : V) : 2 ≤ score v := by
    rcases degreeTypes G cubic f hf v with h | h | h <;> simp [score, h.1, h.2]
  intro v
  rcases degreeTypes G cubic f hf v with h | h | bad
  · exact Or.inl h
  · exact Or.inr h
  have hBad : 2 < score v := by simp [score, bad.1, bad.2]
  have hStrict : (∑ _ : V, 2) < ∑ x, score x :=
    Finset.sum_lt_sum (fun x _ => each x) ⟨v, Finset.mem_univ _, hBad⟩
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, total] at hStrict
  omega

private theorem factorOfBalance {V : Type} [Fintype V] (G : SimpleGraph V) (f : V → V → ZMod 3)
    (hf : Balanced G f)
    (types : ∀ v, ((incoming f v).card = 2 ∧ (outgoing f v).card = 0) ∨
      ((incoming f v).card = 0 ∧ (outgoing f v).card = 1)) : HasP3Factor G := by
  classical
  let C := {b : V // (incoming f b).card = 2}
  have pair (b : C) : ∃ a c, a ≠ c ∧ incoming f b.val = {a, c} :=
    Finset.card_eq_two.mp b.property
  choose left right hPair using pair
  let triple (b : C) : V × V × V := (left b, b.val, right b)
  have covers (b : C) (v : V) :
      (v = (triple b).1 ∨ v = (triple b).2.1 ∨ v = (triple b).2.2) ↔
        v = b.val ∨ f v b.val = 1 := by
    have he : f v b.val = 1 ↔ v = left b ∨ v = right b := by
      have hm : f v b.val = 1 ↔ v ∈ incoming f b.val := by simp [incoming]
      rw [hm]
      simp [(hPair b).2]
    rw [he]
    dsimp [triple]
    tauto
  have noOut {v : V} (h : (outgoing f v).card = 0) (b : V) : f v b ≠ 1 := by
    intro h₁
    have hmem : b ∈ outgoing f v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₁⟩
    simp [Finset.card_eq_zero.mp h] at hmem
  have owner (v : V) : ∃! b : C, v = b.val ∨ f v b.val = 1 := by
    rcases types v with center | endpoint
    · refine ⟨⟨v, center.1⟩, Or.inl rfl, ?_⟩
      intro b hb
      apply Subtype.ext
      exact (hb.resolve_right (noOut center.2 b.val)).symm
    · obtain ⟨b, hb, unique⟩ := Finset.card_eq_one_iff_existsUnique.mp endpoint.2
      have hb₁ : f v b = 1 := (Finset.mem_filter.mp hb).2
      have hb₂ : (incoming f b).card = 2 := by
        rcases types b with center | leaf
        · exact center.1
        have hmem : v ∈ incoming f b := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb₁⟩
        simp [Finset.card_eq_zero.mp leaf.1] at hmem
      refine ⟨⟨b, hb₂⟩, Or.inr hb₁, ?_⟩
      intro c hc
      apply Subtype.ext
      apply unique
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc.resolve_left ?_⟩
      intro he
      have h := c.property
      rw [← he, endpoint.1] at h
      omega
  refine ⟨Set.range triple, ?_, ?_⟩
  · rintro _ ⟨b, rfl⟩
    have ha : left b ∈ incoming f b.val := by simp [(hPair b).2]
    have hc : right b ∈ incoming f b.val := by simp [(hPair b).2]
    refine ⟨hf.1.1 _ _ ?_, (hf.1.1 _ _ ?_).symm, (hPair b).1⟩
    · exact ((Finset.mem_filter.mp ha).2).trans_ne one_ne_zero
    · exact ((Finset.mem_filter.mp hc).2).trans_ne one_ne_zero
  · intro v
    obtain ⟨b, hb, unique⟩ := owner v
    refine ⟨triple b, ⟨⟨b, rfl⟩, (covers b v).mpr hb⟩, ?_⟩
    rintro _ ⟨⟨c, rfl⟩, hc⟩
    exact congrArg triple (unique c ((covers c v).mp hc))

end OMA.P_mo_210576_R1_H2_R1_H3

theorem OMA.solution : OMA.R_mo_210576_R1_H2_R1.H3 := by
  intro V _ G _ cubic f hf hBudget
  exact OMA.P_mo_210576_R1_H2_R1_H3.factorOfBalance G f hf
    (OMA.P_mo_210576_R1_H2_R1_H3.goodDegrees G cubic f hf hBudget)
