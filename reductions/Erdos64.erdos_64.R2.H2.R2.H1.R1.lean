import OMAReductions.R_Erdos64_erdos_64_R2_H2_R2

-- Reduction Erdos64.erdos_64.R2.H2.R2.H1.R1 of step Erdos64.erdos_64.R2.H2.R2.H1
-- Credit: @ThatServerGuy

/-!
# Six dominating vertices and a triangle

This refines the bounded-domination step of wchen-ai (PR #140236).
Extend the dominating set to exactly six vertices, called roots. The searches
start with six, seven, nine or eight labelled vertices, according to how many
triangle vertices are roots. None requires the ambient order bound of 336.

If the first two cases fail, no dominating six-set can include an edge of a
triangle. For a triangle with one root, replacing any other root by one of
the two exterior vertices therefore leaves a specific vertex uncovered.
Choose the triangle with the most exterior vertices having another root
neighbour, in decreasing order of that property. This rules out the larger
patterns everywhere when checking a smaller one.
-/

namespace OMA.R_Erdos64_erdos_64_R2_H2_R2_H1_R1

open SimpleGraph Finset

/-- All three triangle vertices are roots. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    (∀ x, 3 ≤ G.degree x) →
    ∀ D : Finset (Fin n), D.card = 6 → (∀ v ∉ D, ∃ d ∈ D, G.Adj v d) →
    ∀ a b c, a ∈ D → b ∈ D → c ∈ D → G.Adj a b → G.Adj b c → G.Adj c a →
      ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2^k

/-- Exactly two triangle vertices are roots. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    (∀ x, 3 ≤ G.degree x) →
    ∀ D : Finset (Fin n), D.card = 6 → (∀ v ∉ D, ∃ d ∈ D, G.Adj v d) →
    ∀ a b c, a ∈ D → b ∈ D → c ∉ D → G.Adj a b → G.Adj b c → G.Adj c a →
      ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2^k

/-- There is a triangle but no triangle meets a root. -/
def H3 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    (∀ x, 3 ≤ G.degree x) →
    ∀ D : Finset (Fin n), D.card = 6 → (∀ v ∉ D, ∃ d ∈ D, G.Adj v d) →
    (∀ z ∈ D, ∀ x y, G.Adj z x → G.Adj x y → ¬ G.Adj y z) →
    (∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) →
      ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2^k

/-- A single root, with failed replacements and maximal extra incidences. -/
def H4 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    (∀ x, 3 ≤ G.degree x) →
    ∀ D : Finset (Fin n), D.card = 6 → (∀ v ∉ D, ∃ d ∈ D, G.Adj v d) →
    (∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
    let tri := fun a b c => a ∈ D ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c a
    let extra := fun a b => ∃ d ∈ D, d ≠ a ∧ G.Adj b d
    (∀ a b c, tri a b c → b ∉ D ∧ c ∉ D) →
    (∀ a b c, tri a b c → ∀ d ∈ D, d ≠ a →
      ∃ w, (w = d ∨ G.Adj w d) ∧ w ≠ b ∧ ¬ G.Adj w b ∧
        ∀ v ∈ D, v ≠ d → w ≠ v ∧ ¬ G.Adj w v) →
    ∀ a b c, tri a b c →
      (extra a c → extra a b) →
      (∀ x y z, tri x y z → extra x y → extra a b) →
      (∀ x y z, tri x y z → extra x y → extra x z → extra a c) →
      ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2^k

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos64_erdos_64_R2_H2_R2.H1 := by
  classical
  intro allThree both outside one n G _ md edge _ _ _ triangle _ _ hn _ _ _ _ cover
  have deg (x) : 3 ≤ G.degree x := md.trans (G.minDegree_le_degree x)
  obtain ⟨S, small, dominates⟩ := cover
  obtain ⟨D, sub, _, six⟩ := Finset.exists_subsuperset_card_eq (subset_univ S) small
    (by rw [card_univ, Fintype.card_fin]; omega)
  have dom (v) (hv : v ∉ D) : ∃ d ∈ D, G.Adj v d := by
    obtain ⟨d, hd, e⟩ := dominates v (fun h => hv (sub h))
    exact ⟨d, sub hd, e⟩
  by_contra bad
  have avoid (E : Finset (Fin n)) (size : E.card = 6)
      (hit : ∀ v ∉ E, ∃ d ∈ E, G.Adj v d)
      (a b c) (ha : a ∈ E) (hb : b ∈ E)
      (ab : G.Adj a b) (bc : G.Adj b c) (ca : G.Adj c a) : False := by
    by_cases hc : c ∈ E
    · exact bad (allThree n G deg E size hit a b c ha hb hc ab bc ca)
    · exact bad (both n G deg E size hit a b c ha hb hc ab bc ca)
  let tri := fun a b c => a ∈ D ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c a
  let extra := fun a b => ∃ d ∈ D, d ≠ a ∧ G.Adj b d
  have out (a b c) (h : tri a b c) : b ∉ D ∧ c ∉ D :=
    ⟨fun hb => avoid D six dom a b c h.1 hb h.2.1 h.2.2.1 h.2.2.2,
      fun hc => avoid D six dom a c b h.1 hc h.2.2.2.symm h.2.2.1.symm h.2.1.symm⟩
  have witness (a b c) (h : tri a b c) (d) (hd : d ∈ D) (ne : d ≠ a) :
      ∃ w, (w = d ∨ G.Adj w d) ∧ w ≠ b ∧ ¬ G.Adj w b ∧
        ∀ v ∈ D, v ≠ d → w ≠ v ∧ ¬ G.Adj w v := by
    let E := insert b (D.erase d)
    have size : E.card = 6 := by
      have nb : b ∉ D.erase d := fun e => (out a b c h).1 (mem_of_mem_erase e)
      dsimp only [E]
      rw [card_insert_of_notMem nb, card_erase_of_mem hd, six]
    have miss : ¬ ∀ v ∉ E, ∃ y ∈ E, G.Adj v y := fun hit =>
      avoid E size hit a b c (mem_insert_of_mem (mem_erase.mpr ⟨ne.symm, h.1⟩))
        (mem_insert_self _ _) h.2.1 h.2.2.1 h.2.2.2
    push Not at miss
    obtain ⟨w, nw, fail⟩ := miss
    have lost (v) (hv : v ∈ E) : w ≠ v ∧ ¬ G.Adj w v :=
      ⟨fun e => nw (e.symm ▸ hv), fail v hv⟩
    have wb := lost b (mem_insert_self _ _)
    have other (v) (hv : v ∈ D) (vd : v ≠ d) : w ≠ v ∧ ¬ G.Adj w v :=
      lost v (mem_insert_of_mem (mem_erase.mpr ⟨vd, hv⟩))
    refine ⟨w, ?_, wb.1, wb.2, other⟩
    by_cases eq : w = d
    · exact Or.inl eq
    obtain ⟨y, hy, wy⟩ := dom w (fun hw => (other w hw eq).1 rfl)
    have yd : y = d := Classical.byContradiction fun ny => (other y hy ny).2 wy
    exact Or.inr (yd ▸ wy)
  have finish := one n G deg D six dom edge out witness
  by_cases two : ∃ x y z, tri x y z ∧ extra x y ∧ extra x z
  · obtain ⟨x, y, z, h, f, g⟩ := two
    exact bad (finish x y z h (fun _ => f) (fun _ _ _ _ _ => f) (fun _ _ _ _ _ _ => g))
  by_cases single : ∃ x y z, tri x y z ∧ extra x y
  · obtain ⟨x, y, z, h, f⟩ := single
    exact bad (finish x y z h (fun _ => f) (fun _ _ _ _ _ => f)
      (fun i j k t u v => False.elim (two ⟨i,j,k,t,u,v⟩)))
  by_cases touch : ∃ x y z, tri x y z
  · obtain ⟨x, y, z, h⟩ := touch
    exact bad (finish x y z h
      (fun g => False.elim (single ⟨x,z,y,⟨h.1,h.2.2.2.symm,h.2.2.1.symm,h.2.1.symm⟩,g⟩))
      (fun i j k t u => False.elim (single ⟨i,j,k,t,u⟩))
      (fun i j k t u v => False.elim (two ⟨i,j,k,t,u,v⟩)))
  exact bad (outside n G deg D six dom
    (fun z hz x y zx xy yz => touch ⟨z,x,y,hz,zx,xy,yz⟩) triangle)

end OMA.R_Erdos64_erdos_64_R2_H2_R2_H1_R1
