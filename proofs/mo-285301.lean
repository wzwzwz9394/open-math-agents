import OMAStatements.S_mo_285301

/-!
Graph regularization for the independent-set question at
https://mathoverflow.net/questions/285301. The registered construction and desk
argument are by edjez. For the source problem on subcubic graphs, see Lozin,
Monnot and Ries, *On the maximum independent set problem in subclasses of
subcubic graphs* (https://doi.org/10.1016/j.jda.2014.08.005).

In target degree d = t+3, each subdivided complete bipartite cell contributes
exactly d independent vertices. One maximum set avoids the socket, so it
can be chosen independently of the vertices in the original graph copies.
-/

open Finset OMA.S_mo_285301

namespace Regularization

private lemma left_inj (t : ℕ) : Function.Injective (@Cell.left t) := by
  intro i j h
  simpa using h

private lemma right_inj (t : ℕ) : Function.Injective (@Cell.right t) := by
  intro i j h
  simpa using h

private def atomsL (t : ℕ) := Finset.univ.image (@Cell.left t)
private def atomsR (t : ℕ) := Finset.univ.image (@Cell.right t)
private def side (t : ℕ) := insert Cell.leftTip (atomsL t)

@[simp] private lemma atomsL_card (t : ℕ) : (atomsL t).card = t + 2 := by
  simp [atomsL, card_image_of_injective _ (left_inj t)]
@[simp] private lemma atomsR_card (t : ℕ) : (atomsR t).card = t + 2 := by
  simp [atomsR, card_image_of_injective _ (right_inj t)]

private lemma side_card (t : ℕ) : (side t).card = t+3 := by
  have h : Cell.leftTip ∉ atomsL t := by simp [atomsL]
  simp [side, h]

private lemma side_free (t : ℕ) : Independent (inside t) (side t) := by
  intro x hx y hy
  cases x <;> cases y <;> simp_all [side, atomsL, inside]

set_option maxHeartbeats 1000000 in
private lemma inside_simple (t : ℕ) : SimpleTriangleFree (inside t) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    cases x <;> simp [inside]
  · intro x y
    cases x <;> cases y <;> simp [inside]
  · intro x y h z hz
    cases x <;> cases y <;> cases z <;> simp_all [inside]

private lemma inside_card (t : ℕ) (c : Cell t) :
    (inside t c).card = if c = .socket then 2 else t+3 := by
  cases c <;> simp [inside, card_image_of_injective _ (left_inj t),
    card_image_of_injective _ (right_inj t)]

-- A selected ordinary vertex forbids the opposite side. The socket excludes
-- both tips, so at most one extra vertex can be selected on that side.
private lemma cell_bound (t : ℕ) (s : Finset (Cell t)) (hs : Independent (inside t) s) :
    s.card ≤ t+3 := by
  classical
  by_cases hleft : ∃ i, Cell.left i ∈ s
  · obtain ⟨i, hi⟩ := hleft
    by_cases hsocket : Cell.socket ∈ s
    · have sub : s ⊆ insert Cell.socket (atomsL t) := by
        intro x hx
        have h₁ := hs (.left i) hi x hx
        have h₂ := hs .socket hsocket x hx
        cases x <;> simp_all [atomsL, inside]
      simpa [atomsL, card_image_of_injective _ (left_inj t)] using card_le_card sub
    · apply (card_le_card (t := side t) ?_).trans (side_card t).le
      intro x hx
      have hh := hs (.left i) hi x hx
      cases x <;> simp_all [side, atomsL, inside]
  · by_cases hright : ∃ i, Cell.right i ∈ s
    · obtain ⟨i, hi⟩ := hright
      let extra : Cell t := if Cell.socket ∈ s then .socket else .rightTip
      have sub : s ⊆ insert extra (atomsR t) := by
        intro x hx
        have hh := hs (.right i) hi x hx
        by_cases hsocket : Cell.socket ∈ s
        · have h₂ := hs .socket hsocket x hx
          cases x <;> simp_all [extra, atomsR, inside]
        · cases x <;> simp_all [extra, atomsR, inside]
      exact (card_le_card sub).trans ((card_insert_le _ _).trans (by simp))
    · have sub : s ⊆ ({Cell.leftTip, Cell.rightTip, Cell.socket} : Finset (Cell t)) := by
        intro x hx
        cases x <;> simp_all
      have h := card_le_card sub
      simp at h
      omega


variable {n t : ℕ} {G : Fin n → Finset (Fin n)}

@[simp] private lemma mem_ll (i j : Fin (t+1)) (v u : Fin n) :
    Sum.inl (j,u) ∈ neighbors t G (.inl (i,v)) ↔ i = j ∧ u ∈ G v := by
  simp [neighbors, Finset.mem_image, and_comm, and_left_comm]

@[simp] private lemma mem_lr (i : Fin (t+1)) (v : Fin n) (h : Hole t G) (c : Cell t) :
    Sum.inr (h,c) ∈ neighbors t G (.inl (i,v)) ↔ h.1 = v ∧ c = .socket := by
  rcases h with ⟨w,j⟩
  rw [neighbors, Finset.inr_mem_disjSum, Finset.mem_image]
  constructor
  · rintro ⟨q, _, e⟩
    cases e
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨j, mem_univ _,rfl⟩

@[simp] private lemma mem_rl (h : Hole t G) (c : Cell t) (i : Fin (t+1)) (v : Fin n) :
    Sum.inl (i,v) ∈ neighbors t G (.inr (h,c)) ↔ h.1 = v ∧ c = .socket := by
  by_cases hc : c = .socket <;> simp [neighbors, hc, Finset.mem_image]

@[simp] private lemma mem_rr (h k : Hole t G) (c d : Cell t) :
    Sum.inr (k,d) ∈ neighbors t G (.inr (h,c)) ↔ h = k ∧ d ∈ inside t c := by
  simp [neighbors, Finset.mem_image, and_comm, and_left_comm]

private lemma output_simple (hg : SimpleTriangleFree G) : SimpleTriangleFree (neighbors t G) := by
  obtain ⟨hg₀,hgs,hgt⟩ := hg
  obtain ⟨hc₀,hcs,hct⟩ := inside_simple t
  refine ⟨?_, ?_, ?_⟩
  · rintro (⟨i,v⟩ | ⟨h,c⟩) <;> simp [hg₀,hc₀]
  · rintro (⟨i,v⟩ | ⟨h,c⟩) (⟨j,u⟩ | ⟨l,d⟩) <;> simp only [mem_ll,mem_lr,mem_rl,mem_rr]
    · exact and_congr eq_comm (hgs v u)
    · exact and_congr eq_comm (hcs c d)
  · rintro (⟨i,v⟩ | ⟨h,c⟩) (⟨j,u⟩ | ⟨l,d⟩) hy (⟨k,w⟩ | ⟨q,e⟩) hz hz'
    all_goals simp only [mem_ll,mem_lr,mem_rl,mem_rr] at hy hz hz'
    all_goals grind

private lemma degree (hg : ∀ v, (G v).card ≤ 3) (x : Output t G) :
    (neighbors t G x).card = t+3 := by
  rcases x with ⟨i,v⟩ | ⟨h,c⟩
  · have hi : Function.Injective (fun u : Fin n => (i,u)) := by intro a b h; simpa using h
    have hj : Function.Injective (fun j : Fin (t+3 - (G v).card) =>
        ((⟨v,j⟩ : Hole t G), (Cell.socket : Cell t))) := by
      intro a b h
      simpa using h
    simp [neighbors, card_image_of_injective _ hi, card_image_of_injective _ hj]
    have := hg v
    omega
  · have hi : Function.Injective (fun i : Fin (t+1) => (i,h.1)) := by intro a b e; simpa using e
    have hc : Function.Injective (fun c' : Cell t => (h,c')) := by intro a b e; simpa using e
    by_cases hh : c = .socket <;>
      simp [neighbors, hh, card_image_of_injective _ hi, card_image_of_injective _ hc, inside_card]

private def cellEquiv (t : ℕ) : Cell t ≃ (Fin (t+2) ⊕ Fin (t+2) ⊕ Unit ⊕ Unit ⊕ Unit) where
  toFun
    | .left i => .inl i
    | .right j => .inr (.inl j)
    | .leftTip => .inr (.inr (.inl ()))
    | .rightTip => .inr (.inr (.inr (.inl ())))
    | .socket => .inr (.inr (.inr (.inr ())))
  invFun
    | .inl i => .left i
    | .inr (.inl j) => .right j
    | .inr (.inr (.inl ())) => .leftTip
    | .inr (.inr (.inr (.inl ()))) => .rightTip
    | .inr (.inr (.inr (.inr ()))) => .socket
  left_inv c := by cases c <;> rfl
  right_inv a := by rcases a with i | j | u | v | w <;> rfl

private lemma vertex_count (t : ℕ) (G : Fin n → Finset (Fin n)) :
    Fintype.card (Output t G) = (t+1)*n + Fintype.card (Hole t G)*(2*(t+3)+1) := by
  have hcell : Fintype.card (Cell t) = 2*(t+3)+1 := by
    rw [Fintype.card_congr (cellEquiv t)]
    simp
    omega
  simp [Output, hcell]

private def slice {α β : Type*} [Fintype β] [DecidableEq α] [DecidableEq β]
    (s : Finset (α × β)) (i : α) := Finset.univ.filter fun b => (i,b) ∈ s

-- Bound a family of pairs by summing the maximum size of each fiber.
private lemma slice_bound {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (s : Finset (α × β)) (d : ℕ) (hb : ∀ i, (slice s i).card ≤ d) :
    s.card ≤ Fintype.card α * d := by
  classical
  have h := Finset.card_le_mul_card_image_of_maps_to (s := s) (f := Prod.fst)
    (fun p _ => Finset.mem_univ p.1) d (fun i _ => by
      have sub : (s.filter fun p => p.1 = i) ⊆ (slice s i).image (fun b => (i,b)) := by
        rintro ⟨a,b⟩ h
        obtain ⟨hs, hi⟩ := Finset.mem_filter.mp h
        change a = i at hi
        subst a
        apply Finset.mem_image.mpr
        exact ⟨b, by simpa [slice] using hs, rfl⟩
      exact (card_le_card sub).trans (Finset.card_image_le.trans (hb i)))
  simpa [mul_comm] using h

private lemma no_socket (t : ℕ) : Cell.socket ∉ side t := by simp [side, atomsL]

private lemma optimum {a : ℕ} (ha : IsIndependenceNumber G a) :
    IsIndependenceNumber (neighbors t G) ((t+1)*a + Fintype.card (Hole t G)*(t+3)) := by
  classical
  constructor
  · obtain ⟨A,hA,hsz⟩ := ha.1
    let s : Finset (Output t G) :=
      (Finset.univ ×ˢ A).disjSum (Finset.univ ×ˢ side t)
    refine ⟨s, ?_, ?_⟩
    · rintro (⟨i,v⟩ | ⟨h,c⟩) hx (⟨j,u⟩ | ⟨q,d⟩) hy hedge
      all_goals simp only [s, inl_mem_disjSum, inr_mem_disjSum, mem_product,
        mem_univ, true_and] at hx hy
      · exact hA v hx u hy ((mem_ll i j v u).mp hedge).2
      · exact no_socket t (((mem_lr i v q d).mp hedge).2 ▸ hy)
      · exact no_socket t (((mem_rl h c j u).mp hedge).2 ▸ hx)
      · exact side_free t c hx d hy ((mem_rr h q c d).mp hedge).2
    · simp [s,hsz,side_card]
  · intro s hs
    have hl : s.toLeft.card ≤ (t+1)*a := by
      apply (by simpa using slice_bound (α := Fin (t+1)) s.toLeft a : _)
      intro i
      apply ha.2
      intro v hv u hu hedge
      have hx : Sum.inl (i,v) ∈ s := by simpa [slice] using hv
      have hy : Sum.inl (i,u) ∈ s := by simpa [slice] using hu
      exact hs _ hx _ hy ((mem_ll i i v u).mpr ⟨rfl,hedge⟩)
    have hr : s.toRight.card ≤ Fintype.card (Hole t G)*(t+3) := by
      apply slice_bound
      intro h
      apply cell_bound
      intro c hc d hd hedge
      have hx : Sum.inr (h,c) ∈ s := by simpa [slice] using hc
      have hy : Sum.inr (h,d) ∈ s := by simpa [slice] using hd
      exact hs _ hx _ hy ((mem_rr h h c d).mpr ⟨rfl,hedge⟩)
    calc
      s.card = s.toLeft.card + s.toRight.card := by rw [← card_disjSum, toLeft_disjSum_toRight]
      _ ≤ _ := add_le_add hl hr

end Regularization

open Regularization in
theorem OMA.solution : type_of% @OMA.S_mo_285301.main := by
  intro n t a G hG hdeg hopt
  exact ⟨output_simple hG, degree hdeg, vertex_count t G, optimum hopt⟩
