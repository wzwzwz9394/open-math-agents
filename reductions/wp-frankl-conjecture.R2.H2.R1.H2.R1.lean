import OMAReductions.R_wp_frankl_conjecture_R2_H2_R1

/-!
Pass to the finite inclusion order after adjoining the empty set.
The coordinates are the elements with a least strict successor.
A coordinate is witnessed by any point gained at that successor.

In a counterexample each coordinate ideal occupies strictly more than half
the order. Two such ideals have at least two common elements, since their
union misses the top. The first step asks for the corresponding three-ideal
bound. The second concerns orders with that bound, restricted further by
the size of the coordinate set and by the absence of codes of size one or two.
-/

namespace OMA.R_wp_frankl_conjecture_R2_H2_R1_H2_R1

open Finset
open scoped Classical

private lemma separate {L : Type} [SemilatticeSup L] [Fintype L]
    (M : Finset L)
    (hm : ∀ m, m ∈ M ↔ ∃ c, m < c ∧ ∀ z, m < z → c ≤ z)
    {x y : L} (h : ¬ x ≤ y) : ∃ m ∈ M, y ≤ m ∧ ¬ x ≤ m := by
  let S := univ.filter fun z => ¬ x ≤ z
  have hs : y ∈ S := mem_filter.mpr ⟨mem_univ _, h⟩
  obtain ⟨m, hmem, hmax⟩ := exists_maximal
    (show (S.filter fun z => y ≤ z).Nonempty from
      ⟨y, mem_filter.mpr ⟨hs, le_rfl⟩⟩)
  obtain ⟨hms, hym⟩ := mem_filter.mp hmem
  have hx := (mem_filter.mp hms).2
  refine ⟨m, (hm m).mpr ⟨m ⊔ x, lt_of_le_not_ge le_sup_left
    (fun e => hx (le_sup_right.trans e)), ?_⟩, hym, hx⟩
  intro z hz
  apply sup_le hz.le
  by_contra hn
  exact hz.not_ge (hmax (mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_univ _, hn⟩, hym.trans hz.le⟩) hz.le)

private lemma sparse {L : Type} [SemilatticeSup L] [OrderTop L] [Fintype L]
    (M : Finset L)
    (hm : ∀ m, m ∈ M ↔ ∃ c, m < c ∧ ∀ z, m < z → c ≤ z)
    (hn : 5 ≤ Fintype.card L)
    (hbig : ∀ m ∈ M, Fintype.card L < 2 * (univ.filter fun x => x ≤ m).card) :
    2 * M.card < Fintype.card L := by
  by_cases h : M.Nonempty
  · obtain ⟨m, hmem, hmin⟩ := exists_minimal h
    let I := univ.filter fun x => x ≤ m
    have ht : (⊤ : L) ∉ M := by
      intro e
      obtain ⟨c, hc, _⟩ := (hm _).mp e
      exact hc.not_ge le_top
    have hi : I ∩ insert ⊤ M ⊆ {m} := by
      intro x hx
      obtain ⟨hxI, hxM⟩ := mem_inter.mp hx
      have hxm := (mem_filter.mp hxI).2
      rcases mem_insert.mp hxM with rfl | hx'
      · exact (ht ((top_unique hxm) ▸ hmem)).elim
      · exact mem_singleton.mpr (le_antisymm hxm (hmin hx' hxm))
    have hle := card_le_card hi
    rw [card_singleton] at hle
    have hsum := card_union_add_card_inter I (insert ⊤ M)
    rw [card_insert_of_notMem ht] at hsum
    have hub := (I ∪ insert ⊤ M).card_le_univ
    have hb : Fintype.card L < 2 * I.card := hbig m hmem
    omega
  · rw [not_nonempty_iff_eq_empty.mp h, card_empty]
    omega

private lemma pair_bound {L : Type} [SemilatticeSup L] [OrderTop L] [Fintype L]
    (M : Finset L)
    (hm : ∀ m, m ∈ M ↔ ∃ c, m < c ∧ ∀ z, m < z → c ≤ z)
    (hbig : ∀ m ∈ M, Fintype.card L < 2 * (univ.filter fun x => x ≤ m).card)
    (a : L) (ha : a ∈ M) (b : L) (hb : b ∈ M) :
    2 ≤ ((univ.filter fun x => x ≤ a) ∩ (univ.filter fun x => x ≤ b)).card := by
  let I (m : L) := univ.filter fun x => x ≤ m
  have ht (m : L) (h : m ∈ M) : ⊤ ∉ I m := by
    obtain ⟨c, hc, _⟩ := (hm m).mp h
    exact fun e => hc.not_ge (le_top.trans (mem_filter.mp e).2)
  have hout : ⊤ ∉ I a ∪ I b := fun e => (mem_union.mp e).elim (ht a ha) (ht b hb)
  have hle := (insert ⊤ (I a ∪ I b)).card_le_univ
  rw [card_insert_of_notMem hout] at hle
  have hsum := card_union_add_card_inter (I a) (I b)
  have h₁ : Fintype.card L < 2 * (I a).card := hbig a ha
  have h₂ : Fintype.card L < 2 * (I b).card := hbig b hb
  change 2 ≤ (I a ∩ I b).card
  omega

/-- If only a and b fail to dominate x, joining with x injects their
common ideal into the complement of the union of their ideals. -/
private lemma escape {L : Type} [SemilatticeSup L] [Fintype L]
    (M : Finset L)
    (hm : ∀ m, m ∈ M ↔ ∃ c, m < c ∧ ∀ z, m < z → c ≤ z)
    (hbig : ∀ m ∈ M, Fintype.card L < 2 * (univ.filter fun x => x ≤ m).card)
    (x a b : L) (ha : a ∈ M) (hb : b ∈ M) (hxa : ¬ x ≤ a) (hxb : ¬ x ≤ b) :
    ∃ c ∈ M, ¬ x ≤ c ∧ c ≠ a ∧ c ≠ b := by
  by_contra h
  let I (m : L) := univ.filter fun y => y ≤ m
  have recover {u v : L} (hu : u ∈ I a ∩ I b) (he : u ⊔ x ≤ v ⊔ x) : u ≤ v := by
    by_contra hn
    obtain ⟨c, hc, hvc, huc⟩ := separate M hm hn
    have hxc : ¬ x ≤ c := fun e => huc
      (le_sup_left.trans (he.trans (sup_le hvc e)))
    obtain ⟨hua, hub⟩ := mem_inter.mp hu
    exact h ⟨c, hc, hxc, fun eq => huc (eq.symm ▸ (mem_filter.mp hua).2),
      fun eq => huc (eq.symm ▸ (mem_filter.mp hub).2)⟩
  have hinj : (I a ∩ I b).card ≤ (univ \ (I a ∪ I b)).card := by
    apply card_le_card_of_injOn (fun u => u ⊔ x)
    · intro u _
      refine mem_sdiff.mpr ⟨mem_univ _, fun e => ?_⟩
      rcases mem_union.mp e with ea | eb
      · exact hxa (le_sup_right.trans (mem_filter.mp ea).2)
      · exact hxb (le_sup_right.trans (mem_filter.mp eb).2)
    · intro u hu v hv he
      exact le_antisymm (recover hu he.le) (recover hv he.ge)
  have hsum := card_union_add_card_inter (I a) (I b)
  have hall := card_sdiff_add_card_inter univ (I a ∪ I b)
  rw [univ_inter, card_univ] at hall
  have h₁ : Fintype.card L < 2 * (I a).card := hbig a ha
  have h₂ : Fintype.card L < 2 * (I b).card := hbig b hb
  omega

/-- Every nonzero element misses three distinct coordinates. -/
private lemma three_missing {L : Type} [SemilatticeSup L] [OrderBot L] [Fintype L]
    (M : Finset L)
    (hm : ∀ m, m ∈ M ↔ ∃ c, m < c ∧ ∀ z, m < z → c ≤ z)
    (hbig : ∀ m ∈ M, Fintype.card L < 2 * (univ.filter fun x => x ≤ m).card)
    (x : L) (hx : x ≠ ⊥) : 3 ≤ (M.filter fun m => ¬ x ≤ m).card := by
  obtain ⟨a, ha, _, hxa⟩ := separate M hm (show ¬ x ≤ ⊥ from fun e => hx (bot_unique e))
  obtain ⟨b, hb, hxb, hba, _⟩ := escape M hm hbig x a a ha ha hxa hxa
  obtain ⟨c, hc, hxc, hca, hcb⟩ := escape M hm hbig x a b ha hb hxa hxb
  have hsub : {c,b,a} ⊆ M.filter (fun m => ¬ x ≤ m) := by
    simp only [insert_subset_iff, singleton_subset_iff, mem_filter]
    exact ⟨⟨hc, hxc⟩, ⟨hb, hxb⟩, ha, hxa⟩
  have hle := card_le_card hsub
  rwa [card_insert_of_notMem (by simp [hca, hcb]), card_pair hba] at hle

private lemma code_bound {L : Type} [SemilatticeSup L] [OrderBot L] [Fintype L]
    (M : Finset L)
    (hm : ∀ m, m ∈ M ↔ ∃ c, m < c ∧ ∀ z, m < z → c ≤ z)
    (hmiss : ∀ x : L, x ≠ ⊥ → 3 ≤ (M.filter fun m => ¬ x ≤ m).card) :
    Fintype.card L ≤ (M.powerset.filter fun s => s.card = 0 ∨ 3 ≤ s.card).card := by
  let f (x : L) := M.filter fun m => ¬ x ≤ m
  have reflect {x y : L} (he : f x = f y) : x ≤ y := by
    by_contra hn
    obtain ⟨m, hmem, hy, hx⟩ := separate M hm hn
    have e : m ∈ f x := mem_filter.mpr ⟨hmem,hx⟩
    rw [he] at e
    exact (mem_filter.mp e).2 hy
  rw [← card_univ]
  apply card_le_card_of_injOn f
  · intro x _
    refine mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _), ?_⟩
    by_cases hx : x = ⊥
    · left
      simp [f, hx]
    · exact Or.inr (hmiss x hx)
  · intro x _ y _ he
    exact le_antisymm (reflect he) (reflect he.symm)

/-- The three-ideal intersection problem under strict majority. -/
def H1 : Prop :=
  ∀ (L : Type) [SemilatticeSup L] [OrderBot L] [OrderTop L] [Fintype L]
    (M : Finset L),
    (∀ m, m ∈ M ↔ ∃ c, m < c ∧ ∀ z, m < z → c ≤ z) →
    5 ≤ Fintype.card L → 2 * M.card < Fintype.card L →
    (∀ x : L, x ≠ ⊥ → 3 ≤ (M.filter fun m => ¬ x ≤ m).card) →
    (∀ m ∈ M, Fintype.card L < 2 * (univ.filter fun x => x ≤ m).card) →
    (∀ a ∈ M, ∀ b ∈ M,
      2 ≤ ((univ.filter fun x => x ≤ a) ∩ (univ.filter fun x => x ≤ b)).card) →
    ∀ a ∈ M, ∀ b ∈ M, ∀ c ∈ M, ∃ x : L, x ≠ ⊥ ∧ x ≤ a ∧ x ≤ b ∧ x ≤ c

/-- A small principal ideal in the residual order with a nonzero common
lower bound for each triple of coordinates. -/
def H2 : Prop :=
  ∀ (L : Type) [SemilatticeSup L] [OrderBot L] [OrderTop L] [Fintype L]
    (M : Finset L),
    (∀ m, m ∈ M ↔ ∃ c, m < c ∧ ∀ z, m < z → c ≤ z) →
    5 ≤ Fintype.card L → 2 * M.card < Fintype.card L →
    Fintype.card L ≤ (M.powerset.filter fun s => s.card = 0 ∨ 3 ≤ s.card).card →
    (∀ x : L, x ≠ ⊥ → 3 ≤ (M.filter fun m => ¬ x ≤ m).card) →
    (∀ a ∈ M, ∀ b ∈ M, ∀ c ∈ M, ∃ x : L, x ≠ ⊥ ∧ x ≤ a ∧ x ≤ b ∧ x ≤ c) →
    ∃ m ∈ M, 2 * (univ.filter fun x => x ≤ m).card ≤ Fintype.card L

lemma small_ideal (h₁ : H1) (h₂ : H2)
    (L : Type) [SemilatticeSup L] [OrderBot L] [OrderTop L] [Fintype L]
    (hn : 5 ≤ Fintype.card L) :
    ∃ m c : L, m < c ∧ (∀ z, m < z → c ≤ z) ∧
      2 * (univ.filter fun x => x ≤ m).card ≤ Fintype.card L := by
  let M := univ.filter fun m : L => ∃ c, m < c ∧ ∀ z, m < z → c ≤ z
  have hm : ∀ m, m ∈ M ↔ ∃ c, m < c ∧ ∀ z, m < z → c ≤ z := by simp [M]
  by_contra hnex
  have hbig (m : L) (e : m ∈ M) :
      Fintype.card L < 2 * (univ.filter fun x => x ≤ m).card := by
    obtain ⟨c, hc, hleast⟩ := (hm m).mp e
    exact lt_of_not_ge (fun h => hnex ⟨m,c,hc,hleast,h⟩)
  have hs := sparse M hm hn hbig
  have ht := three_missing M hm hbig
  have htriple := h₁ L M hm hn hs ht hbig (pair_bound M hm hbig)
  obtain ⟨m, he, hle⟩ := h₂ L M hm hn hs (code_bound M hm ht) ht htriple
  exact (hbig m he).not_ge hle

theorem main : H1 → H2 → OMA.R_wp_frankl_conjecture_R2_H2_R1.H2 := by
  intro h₁ h₂ α F hn hu _ _ _ _
  let P := insert (∅ : Set α) F
  have sub : F ⊆ P := subset_insert _ _
  have pu (A B : P) : A.val ∪ B.val ∈ P := by
    obtain ⟨A, hA⟩ := A
    obtain ⟨B, hB⟩ := B
    change A ∪ B ∈ P
    rcases mem_insert.mp hA with rfl | ha
    · simpa only [Set.empty_union] using hB
    rcases mem_insert.mp hB with rfl | hb
    · simpa only [Set.union_empty] using hA
    exact sub (hu A ha B hb)
  let _ : SemilatticeSup ↥P :=
    { (inferInstance : PartialOrder ↥P) with
      sup := fun A B => ⟨A.val ∪ B.val, pu A B⟩
      le_sup_left := fun _ _ => Set.subset_union_left
      le_sup_right := fun _ _ => Set.subset_union_right
      sup_le := fun _ _ _ ha hb => Set.union_subset ha hb }
  let _ : OrderBot ↥P :=
    { bot := ⟨∅, mem_insert_self _ _⟩
      bot_le := fun _ => Set.empty_subset _ }
  obtain ⟨topElem, _, htop⟩ := exists_maximal
    (show (univ : Finset ↥P).Nonempty from ⟨⊥, mem_univ _⟩)
  let _ : OrderTop ↥P :=
    { top := topElem
      le_top := fun x => le_sup_right.trans (htop (mem_univ (topElem ⊔ x)) le_sup_left) }
  have hp : 5 ≤ Fintype.card ↥P := by
    rw [Fintype.card_coe]
    exact hn.trans (card_le_card sub)
  obtain ⟨m, c, hmc, hleast, hsize⟩ := small_ideal h₁ h₂ ↥P hp
  obtain ⟨p, hpc, hpm⟩ := Set.exists_of_ssubset (show m.val ⊂ c.val from hmc)
  refine ⟨p, ?_⟩
  let I := univ.filter fun A : P => A ≤ m
  have hmap : (univ \ I).card ≤ (F.filter fun A => p ∈ A).card := by
    apply card_le_card_of_injOn (fun A : P => A.val)
    · intro A hA
      have hnot : ¬ A ≤ m := fun h => (mem_sdiff.mp hA).2
        (mem_filter.mpr ⟨mem_univ _,h⟩)
      have hc : c ≤ m ⊔ A := hleast _ (lt_of_le_not_ge le_sup_left
        (fun e => hnot (le_sup_right.trans e)))
      have hpa : p ∈ A.val := (show p ∈ m.val ∪ A.val from hc hpc).resolve_left hpm
      have hf : A.val ∈ F := by
        rcases mem_insert.mp A.property with he | he
        · rw [he] at hpa
          exact hpa.elim
        · exact he
      exact mem_filter.mpr ⟨hf,hpa⟩
    · intro u _ v _ e
      exact Subtype.ext e
  have hsum := card_sdiff_add_card_inter univ I
  rw [univ_inter, card_univ] at hsum
  have hle : F.card ≤ Fintype.card ↥P := by
    rw [Fintype.card_coe]
    exact card_le_card sub
  change 2 * I.card ≤ Fintype.card ↥P at hsize
  change F.card ≤ 2 * (F.filter fun A => p ∈ A).card
  omega

end OMA.R_wp_frankl_conjecture_R2_H2_R1_H2_R1
