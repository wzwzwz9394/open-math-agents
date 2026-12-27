import OMAReductions.R_arxiv_2504_12095_R1_H2_R2_H2_R1

-- Credit: @ArneDeutsch
/-!
# Girth ten through a cut with two substantial shores

Starting with the given shortest cycle, separate two tasks. First
extract a cut of size at most twelve with at least fifteen vertices
on each side. Then use just this cut, the lower bound on cuts and
the absence of short cycles to find a region with no cycle shorter
than sixteen. Without a decagon we can locate a larger such region.

For context see Conjecture 1.1 in https://arxiv.org/abs/2504.12095.
The degree identity comes from @bigdegenenergy's reduction.
-/
namespace OMA.R_arxiv_2504_12095_R1_H2_R2_H2_R1_H3_R1
open SimpleGraph Classical

def H1 : Prop :=
  ∀ (n : ℕ) [NeZero n] (G : SimpleGraph (Fin n)), G.Coloring (Fin 2) →
    (∀ x, (G.neighborSet x).ncard = 3) →
    (∀ T : Finset (Fin n), ∀ m ≤ 2*5, ¬ (3 ≤ m ∧ ∃ f : Fin m ↪ Fin n, (∀ i, f i ∈ T) ∧ ∀ i j,
    (i.val + 1 = j.val ∨ i.val + 1 = m ∧ j.val = 0) → G.Adj (f i) (f j))) →
    (¬ ∃ F : SimpleGraph (Fin n), F ≤ G ∧ (∀ x, (F.neighborSet x).ncard = 2) ∧ ¬ F.Connected) →
    ∃ W : Finset (Fin n), 420 ≤ W.card ∧
      (∑ x ∈ W, ((Finset.univ.filter (G.Adj x)) \ W).card) ≤ 36 ∧
      ∀ m ≤ 14, ¬ (3 ≤ m ∧ ∃ f : Fin m ↪ Fin n, (∀ i, f i ∈ W) ∧ ∀ i j,
    (i.val + 1 = j.val ∨ i.val + 1 = m ∧ j.val = 0) → G.Adj (f i) (f j))

def H2 : Prop :=
  ∀ (n : ℕ) [NeZero n] (G : SimpleGraph (Fin n)), G.Coloring (Fin 2) →
    (∀ x, (G.neighborSet x).ncard = 3) →
    (∀ T : Finset (Fin n), ∀ m ≤ 2*4, ¬ (3 ≤ m ∧ ∃ f : Fin m ↪ Fin n, (∀ i, f i ∈ T) ∧ ∀ i j,
    (i.val + 1 = j.val ∨ i.val + 1 = m ∧ j.val = 0) → G.Adj (f i) (f j))) →
    (¬ ∃ F : SimpleGraph (Fin n), F ≤ G ∧ (∀ x, (F.neighborSet x).ncard = 2) ∧ ¬ F.Connected) →
    (∃ f : Fin 10 ↪ Fin n, ∀ i, G.Adj (f i) (f (i+1))) →
    ∃ T : Finset (Fin n), 15 ≤ T.card ∧ 15 ≤ Tᶜ.card ∧
      (∑ x ∈ T, ((Finset.univ.filter (G.Adj x)) \ T).card) ≤ 12

def H3 : Prop :=
  ∀ (n : ℕ) [NeZero n] (G : SimpleGraph (Fin n)), G.Coloring (Fin 2) →
    (∀ x, (G.neighborSet x).ncard = 3) →
    (∀ T : Finset (Fin n), ∀ m ≤ 2*4, ¬ (3 ≤ m ∧ ∃ f : Fin m ↪ Fin n, (∀ i, f i ∈ T) ∧ ∀ i j,
    (i.val + 1 = j.val ∨ i.val + 1 = m ∧ j.val = 0) → G.Adj (f i) (f j))) →
    (¬ ∃ F : SimpleGraph (Fin n), F ≤ G ∧ (∀ x, (F.neighborSet x).ncard = 2) ∧ ¬ F.Connected) →
    (∀ S : Finset (Fin n), 4 ≤ S.card → S.card + 4 ≤ n →
      6 ≤ ∑ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard) →
    ∀ T : Finset (Fin n), 15 ≤ T.card → 15 ≤ Tᶜ.card →
      (∑ x ∈ T, ((Finset.univ.filter (G.Adj x)) \ T).card) ≤ 12 →
    ∃ W : Finset (Fin n), 165 ≤ W.card ∧
      (∑ x ∈ W, ((Finset.univ.filter (G.Adj x)) \ W).card) ≤ 42 ∧
      ∀ m ≤ 14, ¬ (3 ≤ m ∧ ∃ f : Fin m ↪ Fin n, (∀ i, f i ∈ W) ∧ ∀ i j,
    (i.val + 1 = j.val ∨ i.val + 1 = m ∧ j.val = 0) → G.Adj (f i) (f j))

variable {n m : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}

lemma evenRing (col : G.Coloring (Fin 2)) (r : 3 ≤ m ∧ ∃ f : Fin m ↪ Fin n, (∀ i, f i ∈ S) ∧ ∀ i j,
    (i.val + 1 = j.val ∨ i.val + 1 = m ∧ j.val = 0) → G.Adj (f i) (f j)) : Even m := by
  obtain ⟨lo,f,_,e⟩ := r
  let a := (col (f ⟨0,by omega⟩)).val
  have step (i : ℕ) (hi : i < m) :
      ((col (f ⟨i,hi⟩)).val = a ↔ i%2 = 0) := by
    induction i with
    | zero => simp [a]
    | succ i ih =>
      have p := ih (by omega)
      have ne := col.valid (e ⟨i,by omega⟩ ⟨i+1,hi⟩ (.inl rfl))
      have l : a < 2 := (col _).isLt
      omega
  have p := step (m-1) (by omega)
  have ne := col.valid (e ⟨m-1,by omega⟩ ⟨0,by omega⟩ (.inr ⟨by simp;omega,rfl⟩))
  unfold a at p
  exact ⟨m/2,by omega⟩

lemma one_val [NeZero m] (lo : 3 ≤ m) : (1 : Fin m).val = 1 := by
  change 1 % m = 1
  exact Nat.mod_eq_of_lt (by omega)

lemma next [NeZero m] (lo : 3 ≤ m) (i : Fin m) :
    i.val + 1 = (i+1).val ∨ i.val + 1 = m ∧ (i+1).val = 0 := by
  rw [Fin.val_add,one_val lo]
  by_cases h : i.val + 1 < m
  · simp [Nat.mod_eq_of_lt h]
  · have eq : i.val + 1 = m := by omega
    simp [eq]


theorem main : H1 → H2 → H3 → OMA.R_arxiv_2504_12095_R1_H2_R2_H2_R1.H3 := by
  intro longCase extract close n G size _ bip reg tf sq _ cut noSix noEight
  have : NeZero n := ⟨by omega⟩
  obtain ⟨col⟩ := bip
  have bad : ¬ ∃ F : SimpleGraph (Fin n), F ≤ G ∧ (∀ x, (F.neighborSet x).ncard = 2) ∧ ¬ F.Connected := by
    rintro ⟨F,sub,d,disc⟩
    apply disc
    apply tf.2 F sub
    intro x
    rw [← OMA.R_arxiv_2504_12095_R1.ncard_neighborSet_eq_degree]
    exact d x
  have long : ∀ T : Finset (Fin n), ∀ m ≤ 2*4, ¬ (3 ≤ m ∧ ∃ f : Fin m ↪ Fin n, (∀ i, f i ∈ T) ∧ ∀ i j,
    (i.val + 1 = j.val ∨ i.val + 1 = m ∧ j.val = 0) → G.Adj (f i) (f j)) := by
    intro T m hi ring
    obtain ⟨k,eq⟩ := evenRing (S := T) col ring
    obtain ⟨lo,f,_,e⟩ := ring
    have choices : m = 4 ∨ m = 6 ∨ m = 8 := by omega
    rcases choices with rfl | rfl | rfl
    · have a := (Set.ncard_le_one (Set.toFinite _)).mp
        (sq (f 0) (f 2) (f.injective.ne (by decide)))
        (f 1) ⟨e 0 1 (by decide),(e 1 2 (by decide)).symm⟩
        (f 3) ⟨(e 3 0 (by decide)).symm,e 2 3 (by decide)⟩
      exact (by decide : (1 : Fin 4) ≠ 3) (f.injective a)
    · exact noSix ⟨f,fun i => e i (i+1) (next lo i)⟩
    · exact noEight ⟨f,fun i => e i (i+1) (next lo i)⟩
  by_cases ten : ∃ f : Fin 10 ↪ Fin n, ∀ i, G.Adj (f i) (f (i+1))
  · obtain ⟨T,left,right,cost⟩ := extract n G col reg long bad ten
    exact close n G col reg long bad cut T left right cost
  have longer : ∀ T : Finset (Fin n), ∀ m ≤ 2*5, ¬ (3 ≤ m ∧ ∃ f : Fin m ↪ Fin n, (∀ i, f i ∈ T) ∧ ∀ i j,
    (i.val + 1 = j.val ∨ i.val + 1 = m ∧ j.val = 0) → G.Adj (f i) (f j)) := by
    intro T m hi ring
    obtain ⟨k,eq⟩ := evenRing (S := T) col ring
    have low : 8 < m := lt_of_not_ge (fun h => long T m h ring)
    have em : m = 10 := by omega
    rw [em] at ring
    obtain ⟨lo,f,_,e⟩ := ring
    exact ten ⟨f,fun i => e i (i+1) (next lo i)⟩
  obtain ⟨W,start,cost,free⟩ := longCase n G col reg longer bad
  exact ⟨W,by omega,by omega,free⟩

end OMA.R_arxiv_2504_12095_R1_H2_R2_H2_R1_H3_R1
