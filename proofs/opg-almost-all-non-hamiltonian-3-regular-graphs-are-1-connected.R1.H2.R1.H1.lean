import OMAReductions.R_opg_almost_all_non_hamiltonian_3_regular_graphs_are_1_connected_R1_H2_R1

-- Step opg-almost-all-non-hamiltonian-3-regular-graphs-are-1-connected.R1.H2.R1.H1:
-- hypothesis H1 of reduction opg-almost-all-non-hamiltonian-3-regular-graphs-are-1-connected.R1.H2.R1
-- Problem source: Filar, Haythorpe, Nguyen ("A conjecture on the prevalence of cubic bridge graphs")
-- Statement credit: @Dugongue
-- Reduction credit: @zxcipo753 (PR #288422)
-- Credit: @bdolan02

open OMA.S_opg_almost_all_non_hamiltonian_3_regular_graphs_are_1_connected SimpleGraph

section

/-- Adjacency on `Fin (2 * k + 1)` forming a `(2k+1)`-cycle plus chords `i — (i + k)` for `1 ≤ i ≤ k`.
Vertex `0` has degree `2` and every other vertex has degree `3` when `k ≥ 2`. -/
private def adjH (k : ℕ) (x y : Fin (2 * k + 1)) : Prop :=
  (x.val + 1 = y.val) ∨ (y.val + 1 = x.val) ∨
  (x.val = 0 ∧ y.val = 2 * k) ∨ (y.val = 0 ∧ x.val = 2 * k) ∨
  (1 ≤ x.val ∧ x.val ≤ k ∧ y.val = x.val + k) ∨
  (1 ≤ y.val ∧ y.val ≤ k ∧ x.val = y.val + k)

private lemma adjH_symm {k : ℕ} {x y : Fin (2 * k + 1)} (h : adjH k x y) : adjH k y x := by
  unfold adjH at h ⊢
  tauto

private lemma adjH_irrefl {k : ℕ} (hk : 1 ≤ k) (x : Fin (2 * k + 1)) : ¬ adjH k x x := by
  unfold adjH
  omega

/-- Two chorded odd cycles of sizes `2a + 1` and `2b + 1` joined by a single bridge between their
degree-2 vertices `Sum.inl 0` and `Sum.inr 0`. -/
private def Gsum (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    SimpleGraph (Fin (2 * a + 1) ⊕ Fin (2 * b + 1)) where
  Adj u v := match u, v with
    | Sum.inl x, Sum.inl y => adjH a x y
    | Sum.inr x, Sum.inr y => adjH b x y
    | Sum.inl x, Sum.inr y => x.val = 0 ∧ y.val = 0
    | Sum.inr y, Sum.inl x => x.val = 0 ∧ y.val = 0
  symm := ⟨fun u v h => by
    cases u <;> cases v
    · exact adjH_symm h
    · exact h
    · exact h
    · exact adjH_symm h⟩
  loopless := ⟨fun u h => by
    cases u with
    | inl x => exact adjH_irrefl ha x h
    | inr y => exact adjH_irrefl hb y h⟩

private lemma ncard_triple {α : Type*} {x y z : α} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ({x, y, z} : Set α).ncard = 3 := by
  rw [Set.ncard_insert_of_notMem (by simp [hxy, hxz])]
  rw [Set.ncard_insert_of_notMem (by simp [hyz])]
  rw [Set.ncard_singleton z]

private lemma Gsum_reg (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (v : Fin (2 * a + 1) ⊕ Fin (2 * b + 1)) :
    ((Gsum a b (by omega) (by omega)).neighborSet v).ncard = 3 := by
  cases v with
  | inl x =>
    by_cases hx0 : x.val = 0
    · have hset : (Gsum a b (by omega) (by omega)).neighborSet (Sum.inl x) =
          {Sum.inl ⟨1, by omega⟩, Sum.inl ⟨2 * a, by omega⟩, Sum.inr ⟨0, by omega⟩} := by
        ext w
        cases w with
        | inl y =>
          simp only [SimpleGraph.mem_neighborSet, Gsum, adjH, Set.mem_insert_iff,
            Set.mem_singleton_iff, Sum.inl.injEq, reduceCtorEq, or_false, Fin.ext_iff]
          omega
        | inr y =>
          simp only [SimpleGraph.mem_neighborSet, Gsum, Set.mem_insert_iff,
            Set.mem_singleton_iff, Sum.inr.injEq, reduceCtorEq, false_or, Fin.ext_iff]
          omega
      rw [hset]
      exact ncard_triple
        (by intro h; simp only [Sum.inl.injEq, Fin.ext_iff] at h; omega)
        (by simp) (by simp)
    · by_cases hxa : x.val ≤ a
      · have hset : (Gsum a b (by omega) (by omega)).neighborSet (Sum.inl x) =
            {Sum.inl ⟨x.val - 1, by omega⟩, Sum.inl ⟨x.val + 1, by omega⟩,
              Sum.inl ⟨x.val + a, by omega⟩} := by
          ext w
          cases w with
          | inl y =>
            simp only [SimpleGraph.mem_neighborSet, Gsum, adjH, Set.mem_insert_iff,
              Set.mem_singleton_iff, Sum.inl.injEq, Fin.ext_iff]
            omega
          | inr y =>
            simp only [SimpleGraph.mem_neighborSet, Gsum, Set.mem_insert_iff,
              Set.mem_singleton_iff, reduceCtorEq, or_self, hx0, false_and]
        rw [hset]
        exact ncard_triple
          (by intro h; simp only [Sum.inl.injEq, Fin.ext_iff] at h; omega)
          (by intro h; simp only [Sum.inl.injEq, Fin.ext_iff] at h; omega)
          (by intro h; simp only [Sum.inl.injEq, Fin.ext_iff] at h; omega)
      · by_cases hxtop : x.val < 2 * a
        · have hset : (Gsum a b (by omega) (by omega)).neighborSet (Sum.inl x) =
              {Sum.inl ⟨x.val - 1, by omega⟩, Sum.inl ⟨x.val + 1, by omega⟩,
                Sum.inl ⟨x.val - a, by omega⟩} := by
            ext w
            cases w with
            | inl y =>
              simp only [SimpleGraph.mem_neighborSet, Gsum, adjH, Set.mem_insert_iff,
                Set.mem_singleton_iff, Sum.inl.injEq, Fin.ext_iff]
              omega
            | inr y =>
              simp only [SimpleGraph.mem_neighborSet, Gsum, Set.mem_insert_iff,
                Set.mem_singleton_iff, reduceCtorEq, or_self, hx0, false_and]
          rw [hset]
          exact ncard_triple
            (by intro h; simp only [Sum.inl.injEq, Fin.ext_iff] at h; omega)
            (by intro h; simp only [Sum.inl.injEq, Fin.ext_iff] at h; omega)
            (by intro h; simp only [Sum.inl.injEq, Fin.ext_iff] at h; omega)
        · have hset : (Gsum a b (by omega) (by omega)).neighborSet (Sum.inl x) =
              {Sum.inl ⟨0, by omega⟩, Sum.inl ⟨a, by omega⟩,
                Sum.inl ⟨2 * a - 1, by omega⟩} := by
            ext w
            cases w with
            | inl y =>
              simp only [SimpleGraph.mem_neighborSet, Gsum, adjH, Set.mem_insert_iff,
                Set.mem_singleton_iff, Sum.inl.injEq, Fin.ext_iff]
              omega
            | inr y =>
              simp only [SimpleGraph.mem_neighborSet, Gsum, Set.mem_insert_iff,
                Set.mem_singleton_iff, reduceCtorEq, or_self, hx0, false_and]
          rw [hset]
          exact ncard_triple
            (by intro h; simp only [Sum.inl.injEq, Fin.ext_iff] at h; omega)
            (by intro h; simp only [Sum.inl.injEq, Fin.ext_iff] at h; omega)
            (by intro h; simp only [Sum.inl.injEq, Fin.ext_iff] at h; omega)
  | inr x =>
    by_cases hx0 : x.val = 0
    · have hset : (Gsum a b (by omega) (by omega)).neighborSet (Sum.inr x) =
          {Sum.inr ⟨1, by omega⟩, Sum.inr ⟨2 * b, by omega⟩, Sum.inl ⟨0, by omega⟩} := by
        ext w
        cases w with
        | inl y =>
          simp only [SimpleGraph.mem_neighborSet, Gsum, Set.mem_insert_iff,
            Set.mem_singleton_iff, Sum.inl.injEq, reduceCtorEq, false_or, Fin.ext_iff]
          omega
        | inr y =>
          simp only [SimpleGraph.mem_neighborSet, Gsum, adjH, Set.mem_insert_iff,
            Set.mem_singleton_iff, Sum.inr.injEq, reduceCtorEq, or_false, Fin.ext_iff]
          omega
      rw [hset]
      exact ncard_triple
        (by intro h; simp only [Sum.inr.injEq, Fin.ext_iff] at h; omega)
        (by simp) (by simp)
    · by_cases hxb : x.val ≤ b
      · have hset : (Gsum a b (by omega) (by omega)).neighborSet (Sum.inr x) =
            {Sum.inr ⟨x.val - 1, by omega⟩, Sum.inr ⟨x.val + 1, by omega⟩,
              Sum.inr ⟨x.val + b, by omega⟩} := by
          ext w
          cases w with
          | inl y =>
            simp only [SimpleGraph.mem_neighborSet, Gsum, Set.mem_insert_iff,
              Set.mem_singleton_iff, reduceCtorEq, or_self, hx0, and_false]
          | inr y =>
            simp only [SimpleGraph.mem_neighborSet, Gsum, adjH, Set.mem_insert_iff,
              Set.mem_singleton_iff, Sum.inr.injEq, Fin.ext_iff]
            omega
        rw [hset]
        exact ncard_triple
          (by intro h; simp only [Sum.inr.injEq, Fin.ext_iff] at h; omega)
          (by intro h; simp only [Sum.inr.injEq, Fin.ext_iff] at h; omega)
          (by intro h; simp only [Sum.inr.injEq, Fin.ext_iff] at h; omega)
      · by_cases hxtop : x.val < 2 * b
        · have hset : (Gsum a b (by omega) (by omega)).neighborSet (Sum.inr x) =
              {Sum.inr ⟨x.val - 1, by omega⟩, Sum.inr ⟨x.val + 1, by omega⟩,
                Sum.inr ⟨x.val - b, by omega⟩} := by
            ext w
            cases w with
            | inl y =>
              simp only [SimpleGraph.mem_neighborSet, Gsum, Set.mem_insert_iff,
                Set.mem_singleton_iff, reduceCtorEq, or_self, hx0, and_false]
            | inr y =>
              simp only [SimpleGraph.mem_neighborSet, Gsum, adjH, Set.mem_insert_iff,
                Set.mem_singleton_iff, Sum.inr.injEq, Fin.ext_iff]
              omega
          rw [hset]
          exact ncard_triple
            (by intro h; simp only [Sum.inr.injEq, Fin.ext_iff] at h; omega)
            (by intro h; simp only [Sum.inr.injEq, Fin.ext_iff] at h; omega)
            (by intro h; simp only [Sum.inr.injEq, Fin.ext_iff] at h; omega)
        · have hset : (Gsum a b (by omega) (by omega)).neighborSet (Sum.inr x) =
              {Sum.inr ⟨0, by omega⟩, Sum.inr ⟨b, by omega⟩,
                Sum.inr ⟨2 * b - 1, by omega⟩} := by
            ext w
            cases w with
            | inl y =>
              simp only [SimpleGraph.mem_neighborSet, Gsum, Set.mem_insert_iff,
                Set.mem_singleton_iff, reduceCtorEq, or_self, hx0, and_false]
            | inr y =>
              simp only [SimpleGraph.mem_neighborSet, Gsum, adjH, Set.mem_insert_iff,
                Set.mem_singleton_iff, Sum.inr.injEq, Fin.ext_iff]
              omega
          rw [hset]
          exact ncard_triple
            (by intro h; simp only [Sum.inr.injEq, Fin.ext_iff] at h; omega)
            (by intro h; simp only [Sum.inr.injEq, Fin.ext_iff] at h; omega)
            (by intro h; simp only [Sum.inr.injEq, Fin.ext_iff] at h; omega)

private lemma Gsum_connected (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (Gsum a b ha hb).Connected := by
  let G := Gsum a b ha hb
  have hleft : ∀ m : ℕ, (hm : m < 2 * a + 1) →
      G.Reachable (Sum.inl ⟨0, by omega⟩) (Sum.inl ⟨m, hm⟩) := by
    intro m
    induction m with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      intro hk
      refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
      simp [G, Gsum, adjH]
  have hright : ∀ m : ℕ, (hm : m < 2 * b + 1) →
      G.Reachable (Sum.inr ⟨0, by omega⟩) (Sum.inr ⟨m, hm⟩) := by
    intro m
    induction m with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      intro hk
      refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
      simp [G, Gsum, adjH]
  have hbridge : G.Reachable (Sum.inl ⟨0, by omega⟩) (Sum.inr ⟨0, by omega⟩) :=
    SimpleGraph.Adj.reachable ⟨rfl, rfl⟩
  have hall : ∀ v : Fin (2 * a + 1) ⊕ Fin (2 * b + 1), G.Reachable (Sum.inl ⟨0, by omega⟩) v := by
    intro v
    cases v with
    | inl x => exact hleft x.val x.isLt
    | inr y => exact hbridge.trans (hright y.val y.isLt)
  have : Nonempty (Fin (2 * a + 1) ⊕ Fin (2 * b + 1)) := ⟨Sum.inl ⟨0, by omega⟩⟩
  exact ⟨fun u v => (hall u).symm.trans (hall v)⟩

private lemma Gsum_isBridge (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (Gsum a b ha hb).IsBridge s(Sum.inl ⟨0, by omega⟩, Sum.inr ⟨0, by omega⟩) := by
  rw [SimpleGraph.isBridge_iff]
  rintro ⟨p⟩
  have hstay : ∀ {u v : Fin (2 * a + 1) ⊕ Fin (2 * b + 1)},
      ((Gsum a b ha hb).deleteEdges
        {s(Sum.inl ⟨0, by omega⟩, Sum.inr ⟨0, by omega⟩)}).Walk u v →
      u.isLeft = true → v.isLeft = true := by
    intro u v q
    induction q with
    | nil => exact id
    | @cons u w v hadj _ ih =>
      intro hu
      apply ih
      cases u with
      | inr _ => simp at hu
      | inl x =>
        cases w with
        | inl _ => rfl
        | inr y =>
          simp only [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hadj
          rcases hadj with ⟨hG, hne⟩
          simp only [Gsum] at hG
          have hx : x = ⟨0, by omega⟩ := Fin.ext hG.1
          have hy : y = ⟨0, by omega⟩ := Fin.ext hG.2
          rw [hx, hy] at hne
          exact absurd rfl hne
  have hbad := hstay p rfl
  simp at hbad

private lemma Gsum_cut_vertex (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ¬ ((Gsum a b ha hb).induce ({Sum.inl ⟨0, by omega⟩}ᶜ : Set _)).Connected := by
  intro hconn
  let v₀ : Fin (2 * a + 1) ⊕ Fin (2 * b + 1) := Sum.inl ⟨0, by omega⟩
  let u₁ : ({v₀}ᶜ : Set _) := ⟨Sum.inl ⟨1, by omega⟩, by simp [v₀, Fin.ext_iff]⟩
  let u₂ : ({v₀}ᶜ : Set _) := ⟨Sum.inr ⟨0, by omega⟩, by simp [v₀]⟩
  obtain ⟨p⟩ := hconn u₁ u₂
  have hstay : ∀ {u v : ({v₀}ᶜ : Set _)},
      ((Gsum a b ha hb).induce ({v₀}ᶜ : Set _)).Walk u v →
      u.1.isLeft = true → v.1.isLeft = true := by
    intro u v q
    induction q with
    | nil => exact id
    | @cons u w v hadj _ ih =>
      intro hu
      apply ih
      rcases u with ⟨uval, hu_mem⟩
      rcases w with ⟨wval, _⟩
      cases uval with
      | inr _ => simp at hu
      | inl x =>
        cases wval with
        | inl _ => rfl
        | inr y =>
          simp only [SimpleGraph.induce_adj, Gsum] at hadj
          have hx : x = ⟨0, by omega⟩ := Fin.ext hadj.1
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff, v₀] at hu_mem
          rw [hx] at hu_mem
          exact absurd rfl hu_mem
  have hbad := hstay p rfl
  simp [u₂] at hbad

private lemma Gsum_isNHB (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    IsNHB (Gsum a b (by omega) (by omega)) := by
  refine ⟨⟨Gsum_connected a b (by omega) (by omega),
    Gsum_reg a b ha hb,
    (Gsum_isBridge a b (by omega) (by omega)).not_isHamiltonian⟩,
    Sum.inl ⟨0, by omega⟩, Gsum_cut_vertex a b (by omega) (by omega)⟩

private lemma isNHB_comap_equiv {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) (e : V ≃ W) (hG : IsNHB G) :
    IsNHB (G.comap e.symm) := by
  let H : SimpleGraph W := G.comap e.symm
  let iso : G ≃g H :=
    { toEquiv := e
      map_rel_iff' := by intro x y; simp [H] }
  rcases hG with ⟨⟨hconn, hreg, hnham⟩, v, hcut⟩
  refine ⟨⟨?_, ?_, ?_⟩, e v, ?_⟩
  · rcases hconn.nonempty with ⟨v₀⟩
    have : Nonempty W := ⟨e v₀⟩
    refine ⟨fun x y => ?_⟩
    obtain ⟨p⟩ := hconn (e.symm x) (e.symm y)
    have hp : H.Reachable (iso (e.symm x)) (iso (e.symm y)) := ⟨p.map iso.toHom⟩
    simpa [iso] using hp
  · intro w
    have himg : H.neighborSet w = e '' G.neighborSet (e.symm w) := by
      ext y
      constructor
      · intro hy
        refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
        simpa [H, SimpleGraph.mem_neighborSet] using hy
      · rintro ⟨x, hx, rfl⟩
        simpa [H, SimpleGraph.mem_neighborSet] using hx
    rw [himg, Set.ncard_image_of_injective _ e.injective]
    exact hreg (e.symm w)
  · intro hH
    apply hnham
    intro hcardV
    have hcardW : Fintype.card W ≠ 1 := by
      rwa [← Fintype.card_congr e]
    obtain ⟨w, p, hp⟩ := hH hcardW
    exact ⟨e.symm w, p.map iso.symm.toHom, hp.map iso.symm.bijective⟩
  · intro hHconn
    apply hcut
    let f : H.induce ({e v}ᶜ : Set W) →g G.induce ({v}ᶜ : Set V) :=
      { toFun := fun z => ⟨e.symm z.1, by
          intro hz
          apply z.2
          simp only [Set.mem_singleton_iff] at hz ⊢
          exact (e.symm_apply_eq).mp hz⟩
        map_rel' := by
          intro x y hxy
          simpa [H] using hxy }
    have : Nonempty ({v}ᶜ : Set V) := by
      rcases hHconn.nonempty with ⟨z⟩
      exact ⟨f z⟩
    refine ⟨fun x y => ?_⟩
    let x' : ({e v}ᶜ : Set W) := ⟨e x.1, by
      intro hx
      apply x.2
      simp only [Set.mem_singleton_iff] at hx ⊢
      exact e.injective hx⟩
    let y' : ({e v}ᶜ : Set W) := ⟨e y.1, by
      intro hy
      apply y.2
      simp only [Set.mem_singleton_iff] at hy ⊢
      exact e.injective hy⟩
    obtain ⟨p⟩ := hHconn x' y'
    have hp : (G.induce ({v}ᶜ : Set V)).Reachable (f x') (f y') := ⟨p.map f⟩
    have hfx : f x' = x := Subtype.ext (e.symm_apply_apply x.1)
    have hfy : f y' = y := Subtype.ext (e.symm_apply_apply y.1)
    rwa [hfx, hfy] at hp

end

theorem OMA.solution :
    OMA.R_opg_almost_all_non_hamiltonian_3_regular_graphs_are_1_connected_R1_H2_R1.H1 := by
  refine ⟨5, fun n hn => ?_⟩
  have hsum : (2 * 2 + 1) + (2 * (n - 3) + 1) = 2 * n := by omega
  let e : (Fin (2 * 2 + 1) ⊕ Fin (2 * (n - 3) + 1)) ≃ Fin (2 * n) :=
    finSumFinEquiv.trans (finCongr hsum)
  let G : SimpleGraph (Fin (2 * n)) :=
    (Gsum 2 (n - 3) (by omega) (by omega)).comap e.symm
  have hG : IsNHB G :=
    isNHB_comap_equiv (Gsum 2 (n - 3) (by omega) (by omega)) e
      (Gsum_isNHB 2 (n - 3) (by omega) (by omega))
  unfold NHB countIso
  have : Nonempty (Quotient (isoSetoid (2 * n) IsNHB)) :=
    ⟨Quotient.mk (isoSetoid (2 * n) IsNHB) ⟨G, hG⟩⟩
  exact Nat.card_pos
