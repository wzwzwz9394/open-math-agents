import OMAReductions.R_perfect_partition_derangements_reduced_latin_squares_every_n_R1
-- Credit: @qtyan0721. AI-assisted.
-- The first two hypotheses separate advance absorption and flexible packing.
-- The third is a finite certificate problem. It permits overlapping packets.
-- No general tiling or small-order certificate is assumed in the lemmas.

namespace OMA.R_perfect_partition_derangements_reduced_latin_squares_every_n_R1_H2_R1

open OMA.S_perfect_partition_derangements_reduced_latin_squares_every_n

def H1 : Prop :=
  ∀ n : ℕ, 2 ^ 64 ≤ n → ∀ R : Finset (Equiv.Perm (Fin n)), R ⊆ D n →
    R.card ≤ n ^ (n / 4) →
    ∃ W : Finset (Equiv.Perm (Fin n)), W ⊆ D n ∧ Disjoint W R ∧
      W.card ≤ n ^ 12 * R.card ∧
      ∀ X : Finset (Equiv.Perm (Fin n)), X ⊆ R →
        (∀ i j k l : Fin n, i ≠ j → k ≠ l →
          (X.filter (fun f => f i = j)).card = (X.filter (fun f => f k = l)).card) →
        ∃ Q : Finpartition (W ∪ X), ∀ P ∈ Q.parts, IsPerfectSet n P

def H2 : Prop :=
  ∀ n : ℕ, 2 ^ 64 ≤ n →
    ∃ R : Finset (Equiv.Perm (Fin n)), R ⊆ D n ∧ R.card = n ^ (n / 4) ∧
      ∀ W : Finset (Equiv.Perm (Fin n)), W ⊆ D n → Disjoint W R →
        W.card ≤ n ^ 12 * R.card →
        (∃ Q : Finpartition W, ∀ P ∈ Q.parts, IsPerfectSet n P) →
        ∃ X : Finset (Equiv.Perm (Fin n)), X ⊆ R ∧
          ∃ Q : Finpartition (D n \ (W ∪ X)), ∀ P ∈ Q.parts, IsPerfectSet n P

-- A packet is any already partitioned collection of rows, including
-- a small orbit of a block. Each row sees at most two packets.
def H3 : Prop :=
  ∀ n : ℕ, 8 ≤ n → n < 2 ^ 64 →
    ∃ (family : Finset (Finset (Equiv.Perm (Fin n)))) (w : Finset (Equiv.Perm (Fin n)) → ℕ)
      (s : ℕ), (∀ U ∈ family, U ⊆ D n ∧ U.card ≤ n ^ 3 ∧
        ∃ Q : Finpartition U, ∀ P ∈ Q.parts, IsPerfectSet n P) ∧
      ∀ f ∈ D n, (family.filter (fun U => f ∈ U)).card ≤ 2 ∧
        (∑ U ∈ family.filter (fun U => f ∈ U), w U) = 2 * s + 1

theorem lift_tiles {α : Type} [DecidableEq α] (good : Finset α → Prop)
    (S : Finset α) (Fam : Finset (Finset α))
    (localTiles : ∀ U ∈ Fam, U ⊆ S ∧ ∃ q : Finpartition U, ∀ p ∈ q.parts, good p)
    (unique : ∀ x ∈ S, ∃! U, U ∈ Fam ∧ x ∈ U) :
    ∃ q : Finpartition S, ∀ p ∈ q.parts, good p := by
  classical
  let J := {U // U ∈ Fam}
  have ex : ∀ U : J, ∃ q : Finpartition U.val, ∀ p ∈ q.parts, good p :=
    fun U => (localTiles U.val U.property).2
  choose q hq using ex
  let A := Finset.univ.biUnion (fun U : J => (q U).parts)
  have ha : ∀ p ∈ A, ∃ U : J, p ∈ (q U).parts := by
    intro p hp
    obtain ⟨U, _, h⟩ := Finset.mem_biUnion.mp hp
    exact ⟨U, h⟩
  have hsub : ∀ p ∈ A, p ⊆ S := by
    intro p hp
    obtain ⟨U, hu⟩ := ha p hp
    exact Finset.Subset.trans ((q U).le hu) (localTiles U.val U.property).1
  have hc : ∀ x ∈ S, ∃! p, p ∈ A ∧ x ∈ p := by
    intro x hx
    obtain ⟨u, ⟨hu, hxu⟩, huniq⟩ := unique x hx
    let U : J := ⟨u, hu⟩
    obtain ⟨p, ⟨hp, hxp⟩, hpe⟩ := (q U).existsUnique_mem hxu
    refine ⟨p, ⟨Finset.mem_biUnion.mpr ⟨U, Finset.mem_univ _, hp⟩, hxp⟩, ?_⟩
    rintro p' ⟨hp', hxp'⟩
    obtain ⟨V, hv⟩ := ha p' hp'
    have e : V = U := Subtype.ext (huniq V.val ⟨V.property, (q V).le hv hxp'⟩)
    rw [e] at hv
    exact hpe p' ⟨hv, hxp'⟩
  have hn : ∅ ∉ A := by
    intro hh
    obtain ⟨U, hu⟩ := ha ∅ hh
    exact (q U).bot_notMem hu
  refine ⟨Finpartition.ofExistsUnique A hsub hc hn, ?_⟩
  intro p hp
  obtain ⟨U, hu⟩ := ha p hp
  exact hq U p hu

theorem heavy_unique {α : Type} [DecidableEq α] (F : Finset α)
    (w : α → ℕ) (s : ℕ) (h : F.card ≤ 2) (v : ∑ u ∈ F, w u = 2*s+1) :
    ∃! u, u ∈ F ∧ s < w u := by
  classical
  obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr (by
    intro e
    rw [e, Finset.sum_empty] at v
    omega : F ≠ ∅)
  have hc := Finset.card_erase_of_mem hx
  rw [← Finset.add_sum_erase _ w hx] at v
  by_cases e : F.erase x = ∅
  · rw [e, Finset.sum_empty] at v
    refine ⟨x, ⟨hx, by omega⟩, ?_⟩
    rintro y ⟨hy, _⟩
    by_contra hne
    exact Finset.notMem_empty y (e ▸ Finset.mem_erase.mpr ⟨hne, hy⟩)
  · obtain ⟨y, hy⟩ := Finset.card_eq_one.mp
      (show (F.erase x).card = 1 from by
        have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr e)
        omega)
    rw [hy, Finset.sum_singleton] at v
    have hxy : y ∈ F := (Finset.mem_erase.mp
      (show y ∈ F.erase x by rw [hy]; exact Finset.mem_singleton_self y)).2
    have cases' : ∀ z ∈ F, z = x ∨ z = y := by
      intro z hz
      by_cases eq : z = x
      · exact Or.inl eq
      · have mem := Finset.mem_erase.mpr ⟨eq, hz⟩
        rw [hy] at mem
        exact Or.inr (Finset.mem_singleton.mp mem)
    by_cases big : s < w x
    · refine ⟨x, ⟨hx, big⟩, ?_⟩
      rintro z ⟨hz, hs⟩
      rcases cases' z hz with rfl | rfl <;> first | rfl | omega
    · refine ⟨y, ⟨hxy, by omega⟩, ?_⟩
      rintro z ⟨hz, hs⟩
      rcases cases' z hz with rfl | rfl <;> first | rfl | omega

theorem tiled_count {n : ℕ} {S : Finset (Equiv.Perm (Fin n))}
    (q : Finpartition S) (hq : ∀ P ∈ q.parts, IsPerfectSet n P)
    (i j : Fin n) (hij : i ≠ j) :
    (S.filter (fun f => f i = j)).card = q.parts.card := by
  classical
  have h : ∀ P : {P // P ∈ q.parts}, ∃! f, f ∈ P.val ∧ f i = j :=
    fun P => (hq P.val P.property).2.2 i j hij
  choose f hf using fun P => (h P).exists
  symm
  apply Finset.card_bij (fun P hp => f ⟨P, hp⟩)
  · intro P hp
    exact Finset.mem_filter.mpr ⟨q.le hp (hf ⟨P,hp⟩).1, (hf ⟨P,hp⟩).2⟩
  · intro P hp Q hQ he
    have ht := (hf ⟨P,hp⟩).1
    have ht' : f ⟨P,hp⟩ ∈ Q := he.symm ▸ (hf ⟨Q,hQ⟩).1
    exact (q.existsUnique_mem (q.le hp ht)).unique ⟨hp, ht⟩ ⟨hQ, ht'⟩
  · intro g hg
    obtain ⟨hg', he⟩ := Finset.mem_filter.mp hg
    obtain ⟨P, ⟨hp, ht⟩, _⟩ := q.existsUnique_mem hg'
    exact ⟨P, hp, (h ⟨P, hp⟩).unique (hf ⟨P,hp⟩) ⟨ht, he⟩⟩

theorem conjugate_count {n : ℕ} (i j : Fin n) (g : Equiv.Perm (Fin n)) :
    ((D n).filter (fun f => f i = j)).card =
    ((D n).filter (fun f => f (g i) = g j)).card := by
  let c := fun (h f : Equiv.Perm (Fin n)) => (h.symm.trans f).trans h
  have map : ∀ (h : Equiv.Perm (Fin n)) (a b : Fin n) (f : Equiv.Perm (Fin n)),
      f ∈ D n → f a = b → c h f ∈ D n ∧ c h f (h a) = h b := by
    intro h a b f hf eq
    rw [D, Set.mem_toFinset] at hf ⊢
    constructor
    · intro x hx
      apply hf (h.symm x)
      apply h.injective
      exact hx.trans (h.apply_symm_apply x).symm
    · simp [c, eq]
  refine Finset.card_bij' (fun f _ => c g f) (fun f _ => c g.symm f) ?_ ?_ ?_ ?_
  · intro f hf
    obtain ⟨h, e⟩ := Finset.mem_filter.mp hf
    exact Finset.mem_filter.mpr (map g i j f h e)
  · intro f hf
    obtain ⟨h, e⟩ := Finset.mem_filter.mp hf
    apply Finset.mem_filter.mpr
    simpa using map g.symm (g i) (g j) f h e
  · intro f _
    ext x
    simp [c]
  · intro f _
    ext x
    simp [c]

theorem total_count {n : ℕ} (i j k l : Fin n) (h : i ≠ j) (h' : k ≠ l) :
    ((D n).filter (fun f => f i = j)).card =
    ((D n).filter (fun f => f k = l)).card := by
  let g := Equiv.swap i k
  have e : g i = k := Equiv.swap_apply_left _ _
  have hj : k ≠ g j := fun he => h (g.injective (e.trans he))
  let b := Equiv.swap (g j) l
  have f : b k = k := Equiv.swap_apply_of_ne_of_ne hj h'
  have z : b (g j) = l := Equiv.swap_apply_left _ _
  have hh := conjugate_count i j (g.trans b)
  simpa only [Equiv.trans_apply, e, f, z] using hh

theorem hole_balanced {n : ℕ} {W X : Finset (Equiv.Perm (Fin n))}
    (hs : W ∪ X ⊆ D n) (hd : Disjoint W X)
    (a : Finpartition W) (ha : ∀ P ∈ a.parts, IsPerfectSet n P)
    (b : Finpartition (D n \ (W ∪ X))) (hb : ∀ P ∈ b.parts, IsPerfectSet n P) :
    ∀ i j k l : Fin n, i ≠ j → k ≠ l →
      (X.filter (fun f => f i = j)).card = (X.filter (fun f => f k = l)).card := by
  have add : ∀ (S T : Finset (Equiv.Perm (Fin n))) (p : Equiv.Perm (Fin n) → Prop)
      [DecidablePred p], Disjoint S T →
      ((S ∪ T).filter p).card = (S.filter p).card + (T.filter p).card := by
    intro S T p inst d
    rw [Finset.filter_union, Finset.card_union_of_disjoint
      (Disjoint.mono (Finset.filter_subset p S) (Finset.filter_subset p T) d)]
  have split : ∀ i j : Fin n, i ≠ j →
      a.parts.card + (X.filter (fun f => f i = j)).card + b.parts.card =
        ((D n).filter (fun f => f i = j)).card := by
    intro i j hij
    have e := add (W ∪ X) (D n \ (W ∪ X)) (fun f => f i = j) Finset.disjoint_sdiff
    rw [Finset.union_sdiff_of_subset hs, add W X _ hd, tiled_count a ha i j hij,
      tiled_count b hb i j hij] at e
    exact e.symm
  intro i j k l h h'
  exact Nat.add_left_cancel (Nat.add_right_cancel
    ((split i j h).trans ((total_count i j k l h h').trans (split k l h').symm)))

theorem paste {n : ℕ} (S : Finset (Equiv.Perm (Fin n))) (hs : S ⊆ D n)
    (a : ∃ q : Finpartition S, ∀ P ∈ q.parts, IsPerfectSet n P)
    (b : ∃ q : Finpartition (D n \ S), ∀ P ∈ q.parts, IsPerfectSet n P) :
    ∃ q : Finpartition (D n), ∀ P ∈ q.parts, IsPerfectSet n P := by
  classical
  apply lift_tiles _ _ {S, D n \ S}
  · intro U hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact ⟨hs, a⟩
    · exact ⟨Finset.sdiff_subset, b⟩
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases h : x ∈ S
    · refine ⟨S, ⟨Or.inl rfl, h⟩, ?_⟩
      rintro U ⟨hu, hU⟩
      rcases hu with hu | hu
      · exact hu
      · rw [hu] at hU
        exact False.elim ((Finset.mem_sdiff.mp hU).2 h)
    · refine ⟨D n \ S, ⟨Or.inr rfl, Finset.mem_sdiff.mpr ⟨hx,h⟩⟩, ?_⟩
      rintro U ⟨hu, hU⟩
      rcases hu with hu | hu
      · rw [hu] at hU
        contradiction
      · exact hu

theorem main : H1 → H2 → H3 →
    OMA.R_perfect_partition_derangements_reduced_latin_squares_every_n_R1.H2 := by
  classical
  intro h1 h2 h3 n hn
  by_cases big : 2 ^ 64 ≤ n
  · obtain ⟨R, hr, size, near⟩ := h2 n big
    obtain ⟨W, hw, dis, cap, absorb⟩ := h1 n big R hr size.le
    have empty := absorb ∅ (Finset.empty_subset _) (by simp)
    rw [Finset.union_empty] at empty
    obtain ⟨X, hx, q, hq⟩ := near W hw dis cap empty
    obtain ⟨u, hu⟩ := empty
    have sub : W ∪ X ⊆ D n := Finset.union_subset hw (Finset.Subset.trans hx hr)
    have bal := hole_balanced sub (Disjoint.mono_right hx dis) u hu q hq
    exact paste _ sub (absorb X hx bal) ⟨q, hq⟩
  · obtain ⟨F, w, s, tiles, counts⟩ := h3 n hn (Nat.lt_of_not_ge big)
    apply lift_tiles _ _ (F.filter (fun U => s < w U))
    · intro U hU
      obtain ⟨hsub, _, hp⟩ := tiles U (Finset.mem_filter.mp hU).1
      exact ⟨hsub, hp⟩
    · intro f hf
      obtain ⟨U, ⟨hU, hbig⟩, hu⟩ :=
        heavy_unique _ w s (counts f hf).1 (counts f hf).2
      obtain ⟨hm, hmem⟩ := Finset.mem_filter.mp hU
      refine ⟨U, ⟨Finset.mem_filter.mpr ⟨hm,hbig⟩, hmem⟩, ?_⟩
      rintro T ⟨ht, hf'⟩
      obtain ⟨ht, he⟩ := Finset.mem_filter.mp ht
      exact hu T ⟨Finset.mem_filter.mpr ⟨ht, hf'⟩, he⟩
end OMA.R_perfect_partition_derangements_reduced_latin_squares_every_n_R1_H2_R1
