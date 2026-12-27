import OMAReductions.R_arxiv_2504_12095_R1_H2_R2_H2_R1_H4_R1

-- Credit: @ArneDeutsch
/-!
# Four ranges for the minimum cycle rank

The least rank across the eligible minimum-size seeds determines the
local expansion argument. Ranks nine, ten and eleven need additional
counting. The two ranges up to eight and from twelve to eighteen use
the small-shore estimates. Larger ranks require a growth argument.

Part of our proof of the cubic case of Conjecture 1.1 in
https://arxiv.org/abs/2504.12095. The local matching arguments use
adaptations of @bigdegenenergy's regular bipartite matching lemmas.
-/

namespace OMA.R_arxiv_2504_12095_R1_H2_R2_H2_R1_H4_R1_H1_R1

open SimpleGraph Classical Finset

/-- Among the smallest eligible vertex sets there is one of least rank. -/
lemma leastRank {V : Type} (P : V → Prop) (s r : V → ℕ) :
    ∃ k, (∃ U, P U) → (∃ U, P U ∧ (∀ V, s V < s U → ¬ P V) ∧ r U = k) ∧
      ∀ V, P V → (∀ W, s W < s V → ¬ P W) → k ≤ r V := by
  by_cases h : ∃ U, P U
  · have a : ∃ n, ∃ U, P U ∧ s U = n := by
      obtain ⟨U,u⟩ := h
      exact ⟨_,U,u,rfl⟩
    obtain ⟨U,u,eq⟩ := Nat.find_spec a
    have b : ∃ n, ∃ V, P V ∧ s V = Nat.find a ∧ r V = n := ⟨_,U,u,eq,rfl⟩
    obtain ⟨V,v,e,t⟩ := Nat.find_spec b
    refine ⟨Nat.find b,fun _ => ⟨⟨V,v,?_,t⟩,?_⟩⟩
    · exact fun W lt w => (lt.trans_eq e).not_ge (Nat.find_min' a ⟨W,w,rfl⟩)
    intro W w small
    have sw : s W = Nat.find a := by
      exact le_antisymm (le_of_not_gt fun gt => small U (eq.trans_lt gt) u)
        (Nat.find_min' a ⟨W,w,rfl⟩)
    exact Nat.find_min' b ⟨W,w,sw,rfl⟩
  exact ⟨0,fun e => (h e).elim⟩

/- The selected rank is the least half-length of an admissible cycle
in the saturation of a smallest eligible set, minimized over ties.
A region is eligible when it has at least 165 vertices and its edge
boundary satisfies the indicated budget. -/
set_option maxHeartbeats 2400000 in
lemma coreRank {n : ℕ} {G : SimpleGraph (Fin n)} (col : G.Coloring (Fin 2))
    (dep : Finset (Fin n) → ℕ → Finset (Fin n)) :
    let nbr := fun (D : Finset (Fin n)) x => D.filter (G.Adj x)
    let cut {V : Type} [Fintype V] (K : SimpleGraph V) (A : Finset V) :=
      ∑ x ∈ A, ((univ.filter (K.Adj x)) \ A).card
    let inner := fun D : Finset (Fin n) => D.filter fun x => (nbr D x).card = 3
    let roots := fun (i : Fin 2) (S : Finset (Fin n)) =>
      Sᶜ.filter fun v => col v = i ∧ ¬∀ w, G.Adj v w → w ∈ Sᶜ
    let closed := fun D : Finset (Fin n) => ∀ x, 2 ≤ (nbr D x).card → x ∈ D
    let saturate := fun (good : Finset (Fin n) → Prop) (A : Finset (Fin n)) =>
      univ.filter (fun x => ∀ D, A ⊆ D → good D → x ∈ D)
    let sat := saturate closed
    let level := fun k : ℕ =>
      if k < 100 then ([0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 3, 3, 4, 4, 5, 5, 6, 7, 8, 9, 9, 10, 11, 11, 12, 13, 14, 15, 16, 16, 17, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22, 22, 24, 24, 24, 24, 24, 24, 24, 26, 26, 35, 36, 37, 37, 37, 38, 38, 39, 39, 40, 40, 40, 41, 41, 41, 42, 42, 42, 43, 43, 43, 44, 44, 46, 49, 49, 50, 51, 51, 51, 51, 51, 51, 52, 52, 52, 54, 54, 54, 55, 55, 55, 55, 55, 57, 57, 57, 57, 57] : List ℕ)[k]?.getD 0 else 4*k/5-5
    let band := fun (k j : ℕ) (extra : Bool) =>
      if k = 8 then min j 2 else if k = 9 then min j 3 else
      if k ≤ 11 then (if extra then (if j = 0 then 2 else min j 9) else min (j+1) 5)
      else if k ≤ 13 then min (j+3) 8 else min (j+4) 9
    let plain := fun (D S : Finset (Fin n)) (k : ℕ) =>
      S ⊆ dep D (level k) ∨
      (k ≤ 9 ∧ S ⊆ dep D 1 ∧ ∀ c, (S.filter fun v => col v ≠ c ∧ v ∉ dep D 2).card ≤ 2) ∨
      (10 ≤ k ∧ k ≤ 11 ∧ S ⊆ dep D 2 ∧ (S \ dep D 3).card ≤ 2 ∧
        ((∀ c (f : Fin 5 ↪ Fin n), f 0 ∈ roots c S → f 4 ∈ roots c S →
          (∀ i, f i ∉ S) → (∀ i j, i.val+1=j.val → G.Adj (f i) (f j)) → False) ∨
        (k = 10 ∧ ∀ x ∈ S, ∀ y, G.Adj x y → 2 ≤ (nbr (inner D) y).card)))
    let candidate : Finset (Fin n) → ℕ → Prop := fun (D : Finset (Fin n)) (k : ℕ) =>
      8 ≤ k ∧ ∃ f : Fin (2*k) ↪ Fin n,
        (∀ i j, (i.val+1=j.val ∨ i.val+1=2*k ∧ j.val=0) → G.Adj (f i) (f j)) ∧
        (plain D (univ.image f) k ∨
          (k ≤ 15 ∧ ∃ (a : Fin (2*k)) (b : Bool), ∀ i : Fin (2*k),
            let j := (i.val-a.val)+(a.val-i.val)
            f i ∈ dep D (band k (min j (2*k-j)) b)))
    let rank := fun D : Finset (Fin n) => @Nat.find (fun k : ℕ => candidate D k ∨ k = n+19) (fun k => @instDecidableOr (candidate D k) (k = n+19) (Classical.propDecidable _) (instDecidableEqNat k (n+19))) ⟨_,.inr rfl⟩
    let credit := fun R A : Finset (Fin n) => ∑ x ∈ A,
      if x ∈ R then
        if x ∈ dep R 1 then
          if x ∈ dep R 2 then 0 else 1
        else 2
      else 0
    let ok := fun D : Finset (Fin n) =>
      closed D ∧ (∀ x ∈ D, 2 ≤ (nbr D x).card) ∧ 12 ≤ rank D
    let q := fun (good : Finset (Fin n) → Prop) (V : Finset (Fin n)) =>
      let offers := insert (2*V.card) ((univ.filter fun R => sat V ⊆ R ∧ good R).image fun R => credit R V)
      offers.min' ⟨_,mem_insert_self _ _⟩
    let fee := fun k m b : ℕ =>
      let price := max 72 (max (Nat.log 2 (m^12)-69)
        (max (Nat.log 2 (m^16)-126) (Nat.log 2 (m^28)-340)))
      let base := max 59 (min (Nat.log 2 (m^28)-258) price)
      if k ≤ 8 then 42 else
      if k = 9 ∨ m < 760 then (if m < 660 then 45 else if m < 731 then 46 else 47) else
      if k = 10 then 53 else
      if k = 11 ∨ m < 1707 then 59 else
      if k ≤ 18 ∨ m < 7600 then max 59 (106-b) else max 106 base
    let P := fun U : Finset (Fin n) =>
      165 ≤ U.card ∧ cut G U ≤ fee (rank (sat U)) U.card (q ok U / 5)
    ∃ k, (∃ U, P U) → (∃ U, P U ∧ (∀ V : Finset (Fin n), V.card < U.card → ¬ P V) ∧ rank (sat U) = k) ∧
      ∀ V, P V → (∀ W : Finset (Fin n), W.card < V.card → ¬ P W) → k ≤ rank (sat V) := by
  intro nbr cut inner roots closed saturate sat level band plain candidate rank credit ok q fee P
  exact leastRank P Finset.card (fun U => rank (sat U))

def H1 : Prop :=
  ∀ (t : ℕ) [NeZero t] (J : SimpleGraph (Fin t)) (c : J.Coloring (Fin 2)),
    (∀ x, (J.neighborSet x).ncard = 3) → (∀ T : Finset (Fin t), ∀ m ≤ 14, ¬ (3 ≤ m ∧ ∃ f : Fin m ↪ Fin t, (∀ i, f i ∈ T) ∧ ∀ i j,
      (i.val+1 = j.val ∨ i.val+1 = m ∧ j.val = 0) → J.Adj (f i) (f j))) →
    let dense := fun A : Finset (Fin t) =>
      ∀ x ∈ A, ∃ y ∈ A, ∃ z ∈ A, J.Adj x y ∧ J.Adj x z ∧ y ≠ z
    ∀ B : Finset (Fin t), (∀ A : Finset (Fin t), A.card ≤ 2*B.card → dense A → A ⊆ B) →
    165 ≤ B.card → (∑ x ∈ B, ((univ.filter (J.Adj x)) \ B).card) ≤ 42 →
    (let k := Classical.choose (coreRank c (fun D j => (fun S : Finset (Fin t) => S.filter fun x => (S.filter (J.Adj x)).card = 3)^[j] D)); (k ≤ 8 ∨ 12 ≤ k ∧ k ≤ 18)) →
    ∃ S ⊆ B, S.Nonempty ∧ dense S ∧ ∃ m : Fin t → Fin t,
      (∀ x, J.Adj x (m x)) ∧ (∀ x, m (m x) = x) ∧ ∀ x ∈ S, m x ∉ S

def H2 : Prop :=
  ∀ (t : ℕ) [NeZero t] (J : SimpleGraph (Fin t)) (c : J.Coloring (Fin 2)),
    (∀ x, (J.neighborSet x).ncard = 3) → (∀ T : Finset (Fin t), ∀ m ≤ 14, ¬ (3 ≤ m ∧ ∃ f : Fin m ↪ Fin t, (∀ i, f i ∈ T) ∧ ∀ i j,
      (i.val+1 = j.val ∨ i.val+1 = m ∧ j.val = 0) → J.Adj (f i) (f j))) →
    let dense := fun A : Finset (Fin t) =>
      ∀ x ∈ A, ∃ y ∈ A, ∃ z ∈ A, J.Adj x y ∧ J.Adj x z ∧ y ≠ z
    ∀ B : Finset (Fin t), (∀ A : Finset (Fin t), A.card ≤ 2*B.card → dense A → A ⊆ B) →
    165 ≤ B.card → (∑ x ∈ B, ((univ.filter (J.Adj x)) \ B).card) ≤ 42 →
    (let k := Classical.choose (coreRank c (fun D j => (fun S : Finset (Fin t) => S.filter fun x => (S.filter (J.Adj x)).card = 3)^[j] D)); k = 9) →
    ∃ S ⊆ B, S.Nonempty ∧ dense S ∧ ∃ m : Fin t → Fin t,
      (∀ x, J.Adj x (m x)) ∧ (∀ x, m (m x) = x) ∧ ∀ x ∈ S, m x ∉ S

def H3 : Prop :=
  ∀ (t : ℕ) [NeZero t] (J : SimpleGraph (Fin t)) (c : J.Coloring (Fin 2)),
    (∀ x, (J.neighborSet x).ncard = 3) → (∀ T : Finset (Fin t), ∀ m ≤ 14, ¬ (3 ≤ m ∧ ∃ f : Fin m ↪ Fin t, (∀ i, f i ∈ T) ∧ ∀ i j,
      (i.val+1 = j.val ∨ i.val+1 = m ∧ j.val = 0) → J.Adj (f i) (f j))) →
    let dense := fun A : Finset (Fin t) =>
      ∀ x ∈ A, ∃ y ∈ A, ∃ z ∈ A, J.Adj x y ∧ J.Adj x z ∧ y ≠ z
    ∀ B : Finset (Fin t), (∀ A : Finset (Fin t), A.card ≤ 2*B.card → dense A → A ⊆ B) →
    165 ≤ B.card → (∑ x ∈ B, ((univ.filter (J.Adj x)) \ B).card) ≤ 42 →
    (let k := Classical.choose (coreRank c (fun D j => (fun S : Finset (Fin t) => S.filter fun x => (S.filter (J.Adj x)).card = 3)^[j] D)); 10 ≤ k ∧ k ≤ 11) →
    ∃ S ⊆ B, S.Nonempty ∧ dense S ∧ ∃ m : Fin t → Fin t,
      (∀ x, J.Adj x (m x)) ∧ (∀ x, m (m x) = x) ∧ ∀ x ∈ S, m x ∉ S

def H4 : Prop :=
  ∀ (t : ℕ) [NeZero t] (J : SimpleGraph (Fin t)) (c : J.Coloring (Fin 2)),
    (∀ x, (J.neighborSet x).ncard = 3) → (∀ T : Finset (Fin t), ∀ m ≤ 14, ¬ (3 ≤ m ∧ ∃ f : Fin m ↪ Fin t, (∀ i, f i ∈ T) ∧ ∀ i j,
      (i.val+1 = j.val ∨ i.val+1 = m ∧ j.val = 0) → J.Adj (f i) (f j))) →
    let dense := fun A : Finset (Fin t) =>
      ∀ x ∈ A, ∃ y ∈ A, ∃ z ∈ A, J.Adj x y ∧ J.Adj x z ∧ y ≠ z
    ∀ B : Finset (Fin t), (∀ A : Finset (Fin t), A.card ≤ 2*B.card → dense A → A ⊆ B) →
    165 ≤ B.card → (∑ x ∈ B, ((univ.filter (J.Adj x)) \ B).card) ≤ 42 →
    (let k := Classical.choose (coreRank c (fun D j => (fun S : Finset (Fin t) => S.filter fun x => (S.filter (J.Adj x)).card = 3)^[j] D)); 19 ≤ k) →
    ∃ S ⊆ B, S.Nonempty ∧ dense S ∧ ∃ m : Fin t → Fin t,
      (∀ x, J.Adj x (m x)) ∧ (∀ x, m (m x) = x) ∧ ∀ x ∈ S, m x ∉ S

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2504_12095_R1_H2_R2_H2_R1_H4_R1.H1 := by
  intro small nine ten high t nz J c reg girth dense B locked sz cut
  let k := Classical.choose (coreRank c (fun D j => (fun S : Finset (Fin t) => S.filter fun x => (S.filter (J.Adj x)).card = 3)^[j] D))
  by_cases a : k ≤ 8 ∨ 12 ≤ k ∧ k ≤ 18
  · exact small t J c reg girth B locked sz cut a
  by_cases b : k = 9
  · exact nine t J c reg girth B locked sz cut b
  by_cases d : 10 ≤ k ∧ k ≤ 11
  · exact ten t J c reg girth B locked sz cut d
  exact high t J c reg girth B locked sz cut (show 19 ≤ k by omega)

end OMA.R_arxiv_2504_12095_R1_H2_R2_H2_R1_H4_R1_H1_R1
