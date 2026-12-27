import OMAReductions.R_arxiv_2610_17884_R1
import Mathlib

-- Credit: @bigdegenenergy

open SimpleGraph Finset
open scoped Classical
noncomputable section

namespace OMA.R_arxiv_2610_17884_R1_H2_R1

open OMA.S_arxiv_2610_17884

private theorem degree_le_of_embedding {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : V ↪ W)
    (hf : ∀ a b, G.Adj a b → H.Adj (f a) (f b)) (x : V) :
    G.degree x ≤ H.degree (f x) := by
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
  let map : G.neighborSet x → H.neighborSet (f x) := fun y => ⟨f y, hf _ _ y.2⟩
  exact Fintype.card_le_of_injective map (fun a b h => Subtype.ext (f.injective (congrArg Subtype.val h)))

private theorem cycle_degree_le (n : ℕ) (x : Fin n) :
    (cycleGraph n).degree x ≤ 2 := by
  cases n with
  | zero => exact x.elim0
  | succ n =>
    cases n with
    | zero => simpa using (cycleGraph 1).degree_lt_card_verts x
    | succ n =>
      rw [cycleGraph_degree_two_le]
      exact (Finset.card_insert_le _ _).trans (by simp)

private theorem components_degree_le {n k : ℕ} {G : SimpleGraph (Fin n)}
    (h : ∀ C : G.ConnectedComponent,
      (∃ l : ℕ, 0 < l ∧ Nonempty (C.toSimpleGraph ≃g pathGraph l)) ∨
      (∃ l : ℕ, 4*k-3 ≤ l ∧ Nonempty (C.toSimpleGraph ≃g cycleGraph l))) (x : Fin n) : G.degree x ≤ 2 := by
  let C := G.connectedComponentMk x
  let xC : C := ⟨x, rfl⟩
  let f : G.neighborSet x → C.toSimpleGraph.neighborSet xC := fun y =>
    ⟨⟨y, C.mem_supp_of_adj_mem_supp xC.2 y.2⟩, y.2⟩
  have hf : Function.Injective f := fun a b he => Subtype.ext (congrArg (fun y => y.val.val) he)
  have hle : G.degree x ≤ C.toSimpleGraph.degree xC := by
    rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
    exact Fintype.card_le_of_injective f hf
  apply hle.trans
  rcases h C with ⟨l, _, ⟨iso⟩⟩ | ⟨l, _, ⟨iso⟩⟩
  · rw [← iso.degree_eq]
    exact ((pathGraph l).degree_le_of_le pathGraph_le_cycleGraph).trans (cycle_degree_le _ _)
  · rw [← iso.degree_eq]
    exact cycle_degree_le _ _

private theorem induced_card_edges {n k m : ℕ} {G : SimpleGraph (Fin n)}
    (h : ∀ C : G.ConnectedComponent,
      (∃ l : ℕ, 0 < l ∧ Nonempty (C.toSimpleGraph ≃g pathGraph l)) ∨
      (∃ l : ℕ, 4*k-3 ≤ l ∧ Nonempty (C.toSimpleGraph ≃g cycleGraph l))) (e : Fin m ↪ Fin n) :
    (G.comap e).edgeFinset.card ≤ m := by
  have hdeg (v : Fin m) : (G.comap e).degree v ≤ 2 :=
    (degree_le_of_embedding e (fun _ _ h => h) v).trans (components_degree_le h (e v))
  have hsum : ∑ v : Fin m, (G.comap e).degree v ≤ ∑ _v : Fin m, 2 :=
    Finset.sum_le_sum fun v _ => hdeg v
  rw [sum_degrees_eq_twice_card_edges] at hsum
  have hc : (∑ _v : Fin m, (2 : ℕ)) = 2*m := by simp [Nat.mul_comm]
  rw [hc] at hsum
  omega

private theorem cover_of_coloring {n k c : ℕ} {G : SimpleGraph (Fin n)} {hk : 0 < k}
    (φ : (stableKneser G k hk).Coloring (Fin c)) :
    ∃ F : Fin c → Finset (Finset (Fin n)),
      (∀ i A, A ∈ F i → A.card = k) ∧
      (∀ i A B, A ∈ F i → B ∈ F i → ¬ Disjoint A B) ∧
      (∀ A : Finset (Fin n), A.card = k → G.IsIndepSet (A : Set (Fin n)) → ∃ i, A ∈ F i) ∧
      (∀ i A, A ∈ F i ↔ ∃ S : StableSets G k, S.val = A ∧ φ S = i) := by
  let F (i : Fin c) := Finset.univ.filter
    (fun A => ∃ S : StableSets G k, S.val = A ∧ φ S = i)
  have hm (i : Fin c) (A : Finset (Fin n)) :
      A ∈ F i ↔ ∃ S : StableSets G k, S.val = A ∧ φ S = i := by
    simp [F]
  refine ⟨F, ?_, ?_, ?_, hm⟩
  · intro i A hA
    obtain ⟨S, rfl, _⟩ := (hm i A).mp hA
    exact S.2.1
  · intro i A B hA hB hab
    obtain ⟨S, rfl, hS⟩ := (hm i A).mp hA
    obtain ⟨T, rfl, hT⟩ := (hm i B).mp hB
    exact φ.valid hab (hS.trans hT.symm)
  · intro A hc hi
    let S : StableSets G k := ⟨A, hc, hi⟩
    exact ⟨φ S, (hm _ _).mpr ⟨S, rfl, rfl⟩⟩

private theorem delete_center {m k q : ℕ} {G : SimpleGraph (Fin (m+1))} (hk : 0 < k)
    (x : Fin (m+1)) (i : Fin (q+1))
    (φ : (stableKneser G k hk).Coloring (Fin (q+1)))
    (h : ∀ S : StableSets G k, φ S = i → x ∈ S.val) :
    let d : Fin m ↪ Fin (m+1) := ⟨x.succAbove, x.succAbove_right_injective⟩
    (stableKneser (G.comap d) k hk).Colorable q := by
  intro d
  let push (S : StableSets (G.comap d) k) : StableSets G k := ⟨S.val.map d, by
    refine ⟨by simp [S.2.1], ?_⟩
    intro u hu v hv hne hvu
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hv
    exact S.2.2 ha hb (fun he => hne (congrArg d he)) hvu⟩
  have hp (S : StableSets (G.comap d) k) : φ (push S) ≠ i := by
    intro he
    obtain ⟨v, _, hv⟩ := Finset.mem_map.mp (h _ he)
    exact x.succAbove_ne v hv
  choose col hcol using fun S => Fin.exists_succAbove_eq (hp S)
  refine ⟨Coloring.mk col ?_⟩
  intro S T hST he
  have hab : (stableKneser G k hk).Adj (push S) (push T) :=
    (Finset.disjoint_map d).mpr hST
  apply φ.valid hab
  rw [← hcol S, ← hcol T, he]

def H1 : Prop :=
  ∀ (n k c : ℕ) (G : SimpleGraph (Fin n)) (F : Fin c → Finset (Finset (Fin n))),
    0 < n → 2 ≤ k → c ≤ n → G.edgeFinset.card ≤ n →
    (∀ i A, A ∈ F i → A.card = k) →
    (∀ i A B, A ∈ F i → B ∈ F i → ¬ Disjoint A B) →
    (∀ i x, ∃ A ∈ F i, x ∉ A) →
    (∀ A : Finset (Fin n), A.card = k → G.IsIndepSet (A : Set (Fin n)) → ∃ i, A ∈ F i) →
    n ≤ (k-1)*(2*k*k+3)

-- The induced graph has bounded order for each k. Above order 2*k the
-- search only needs covers in which every class has empty intersection.
def H2 : Prop :=
  ∀ (k n m : ℕ) (G : SimpleGraph (Fin n)) (e : Fin m ↪ Fin n),
    2 ≤ k →
    (∀ C : G.ConnectedComponent,
      (∃ l : ℕ, 0 < l ∧ Nonempty (C.toSimpleGraph ≃g pathGraph l)) ∨
      (∃ l : ℕ, 4*k-3 ≤ l ∧ Nonempty (C.toSimpleGraph ≃g cycleGraph l))) →
    2*k ≤ m → m ≤ (k-1)*(2*k*k+3) →
    ∀ F : Fin (m-2*k+1) → Finset (Finset (Fin m)),
      (∀ i A, A ∈ F i → A.card = k) →
      (∀ i A B, A ∈ F i → B ∈ F i → ¬ Disjoint A B) →
      (∀ A : Finset (Fin m), A.card = k → (G.comap e).IsIndepSet (A : Set (Fin m)) →
        ∃ i, A ∈ F i) →
      (m = 2*k ∨ ∀ i x, ∃ A ∈ F i, x ∉ A) → False

theorem main : H1 → H2 → OMA.R_arxiv_2610_17884_R1.H2 := by
  intro bound finite k n hk hn G _ _ hG
  have descent : ∀ m : ℕ, 2*k ≤ m → ∀ e : Fin m ↪ Fin n,
      ¬ (stableKneser (G.comap e) k (by omega : 0 < k)).Colorable (m-2*k+1) := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm e ⟨φ⟩
      obtain ⟨F, hsize, hinter, hcover, hf⟩ := cover_of_coloring φ
      by_cases hb : m = 2*k
      · have hbudget : m ≤ (k-1)*(2*k*k+3) := by
          rw [hb]
          calc
            2*k ≤ 2*k*k+3 := by
              have hmul := Nat.mul_le_mul_left (2*k) (show 1 ≤ k by omega)
              omega
            _ ≤ (k-1)*(2*k*k+3) := by
              exact Nat.le_mul_of_pos_left _ (by omega)
        exact finite k n m G e hk hG hm hbudget F hsize hinter hcover (.inl hb)
      by_cases hs : ∀ i (x : Fin m), ∃ A ∈ F i, x ∉ A
      · exact finite k n m G e hk hG hm
          (bound m k _ (G.comap e) F (by omega) hk (by omega) (induced_card_edges hG e) hsize hinter hs hcover)
          F hsize hinter hcover (.inr hs)
      · push Not at hs
        obtain ⟨i, x, hx⟩ := hs
        cases m with
        | zero => omega
        | succ m =>
          have eq : m + 1 - 2*k + 1 = (m-2*k+1)+1 := by omega
          let φ' : (stableKneser (G.comap e) k (by omega : 0 < k)).Coloring
              (Fin ((m-2*k+1)+1)) := Coloring.mk (fun S => Fin.cast eq (φ S))
            (fun h he => φ.valid h ((Fin.cast_injective eq) he))
          have hh (S : StableSets (G.comap e) k) : φ' S = Fin.cast eq i → x ∈ S.val := by
            intro he
            exact hx _ ((hf i _).mpr ⟨S, rfl, (Fin.cast_injective eq) he⟩)
          let d : Fin m ↪ Fin (m+1) := ⟨x.succAbove, x.succAbove_right_injective⟩
          exact ih m (by omega) (by omega) (d.trans e) (delete_center (by omega) x (Fin.cast eq i) φ' hh)
  exact descent n (by omega) (Function.Embedding.refl _)

end OMA.R_arxiv_2610_17884_R1_H2_R1
