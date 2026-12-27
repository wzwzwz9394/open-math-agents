import OMAReductions.R_oeis_a351413_R1
import Mathlib

/-
OEIS A351413, reduction R1, hypothesis H2.
The stable_chain argument is adapted from the merged reduction
oeis-a351413.R1.H2.R2. Credit goes to @alchemist2014 for the research
direction and OpenAI Codex for its Lean proof. The interval counting
argument builds on the h4 review by the Open Math Agents sprint team.

For each rank j the men who give their partners a rank greater than j form
a cut. Consecutive ranks send this cut to the same set of women. The
seven cuts decrease, with a single interval of nonempty proper sets.

The eight chains with no proper cuts contribute 8. Each of the seven
transitions contributes at most 14 one-cut chains. Each of six adjacent
pairs contributes at most 18 two-cut chains. Windows of lengths three
through five contribute at most 54 plus a correction. A transition
admitting a three-element cut saves eight in the one-cut count. These
savings cover all corrections, giving 8 + 98 + 108 + 54 = 268.
-/

namespace LatinEight

open OMA.S_oeis_a351413

private theorem stable_chain {I : Instance 8} (hl : IsLatin I)
    {μ : Equiv.Perm (Fin 8)} (hs : IsStable I μ) :
    let v := fun x => I.1 x (μ x)
    ∀ i j : Fin 8, i.val + 1 = j.val →
      (Finset.univ.filter (fun x => j ≤ v x)).image (fun x => (I.1 x).symm i) =
      (Finset.univ.filter (fun x => j ≤ v x)).image (fun x => (I.1 x).symm j) := by
  let factor (I : Instance 8) (r x : (Fin 8)) : (Fin 8) := (I.1 x).symm r
  let rankOf (I : Instance 8) (μ : Equiv.Perm (Fin 8)) (x : (Fin 8)) := I.1 x (μ x)
  let waiting (v : (Fin 8) → (Fin 8)) (k : (Fin 8)) : Finset (Fin 8) :=
    Finset.univ.filter (fun x => k ≤ v x)
  have factor_inj {I : Instance 8} (hl : IsLatin I) (i : (Fin 8)) :
      Function.Injective (factor I i) := by
    intro x y h
    let w := factor I i x
    have hx : I.1 x w = i := (I.1 x).apply_symm_apply i
    have hy : I.1 y w = i := by
      change I.1 y (factor I i x) = i
      rw [h]
      exact (I.1 y).apply_symm_apply i
    apply (I.2 w).injective
    apply Fin.ext
    have h1 := hl x w
    have h2 := hl y w
    rw [hx] at h1
    rw [hy] at h2
    omega

  have cut_image {I : Instance 8} (hl : IsLatin I)
      {μ : Equiv.Perm (Fin 8)} (hs : IsStable I μ) (i k : (Fin 8))
      (hik : i.val ≤ k.val) (hki : k.val ≤ i.val + 1) :
      (waiting (rankOf I μ) k).image (factor I i) =
        (waiting (rankOf I μ) k).image μ := by
    let S := waiting (rankOf I μ) k
    change S.image (factor I i) = S.image μ
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
      let w := factor I i x
      let b := μ.symm w
      have hb : μ b = w := μ.apply_symm_apply w
      have hxk : k ≤ rankOf I μ x := (Finset.mem_filter.mp hx).2
      have hxi : I.1 x w = i := (I.1 x).apply_symm_apply i
      have hbi : I.1 b w = rankOf I μ b := by simp only [rankOf, hb]
      refine Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hb⟩
      by_contra bad
      have hbad : (rankOf I μ b).val < k.val := lt_of_not_ge bad
      have hgood : k.val ≤ (rankOf I μ x).val := hxk
      have hne : x ≠ b := by
        intro h
        rw [h] at hgood
        exact (Nat.not_lt_of_ge hgood) hbad
      have hxr : rankOf I μ x ≠ i := by
        intro he
        have hm : μ x = w := (I.1 x).injective (he.trans hxi.symm)
        exact hne (μ.injective (hm.trans hb.symm))
      have hbr : rankOf I μ b ≠ i := by
        intro he
        have hbw : factor I i b = w := by
          change (I.1 b).symm i = w
          rw [← hbi.trans he, Equiv.symm_apply_apply]
        exact hne (factor_inj hl i hbw).symm
      have hxm : (rankOf I μ x).val ≠ i.val := fun h => hxr (Fin.ext h)
      have hbm : (rankOf I μ b).val ≠ i.val := fun h => hbr (Fin.ext h)
      have below : (rankOf I μ b).val < i.val := by omega
      have above : i.val < (rankOf I μ x).val := by omega
      have hm : I.1 x w < I.1 x (μ x) := by
        rw [hxi]
        exact above
      have hw' : I.2 w x < I.2 w (μ.symm w) := by
        change I.2 w x < I.2 w b
        have h1 := hl x w
        have h2 := hl b w
        rw [hxi] at h1
        rw [hbi] at h2
        omega
      exact hs x w ⟨hm, hw'⟩
    · rw [Finset.card_image_of_injective _ μ.injective,
          Finset.card_image_of_injective _ (factor_inj hl i)]

  intro v i j hij
  exact (cut_image hl hs i j (by omega) (by omega)).trans
    (cut_image hl hs j j (by omega) (by omega)).symm

open Finset

abbrev X := Fin 8
abbrev B := Finset X
abbrev Fam := Finset B

lemma eight : #(univ : B) = 8 := by simp
lemma compSize (s : B) : #sᶜ = 8 - #s := by rw [card_compl]; simp
lemma maxSize (s : B) : #s ≤ 8 := (card_le_univ s).trans_eq (by simp)

-- A transition preserves a Boolean algebra of row sets with no singletons.
structure Family where
  v : Fam
  nil : ∅ ∈ v
  top : univ ∈ v
  cap : ∀ {s t}, s ∈ v → t ∈ v → s ∩ t ∈ v
  diff : ∀ {s t}, s ∈ v → t ∈ v → s \ t ∈ v
  wide : ∀ {s}, s ∈ v → s ≠ ∅ → 2 ≤ #s

namespace Family
variable {F G : Family} {s t u : B}

def proper (F : Family) := F.v.filter (fun s => s ≠ ∅ ∧ s ≠ univ)
def part (F : Family) (t : B) := F.v.filter (· ⊆ t)
def down (F : Family) (t : B) := F.proper.filter (· ⊆ t)
def up (F : Family) (t : B) := F.proper.filter (t ⊆ ·)
def level (F : Family) (k : ℕ) := F.proper.filter (fun s => #s = k)
def odd (F : Family) := #(F.level 3)

lemma mp : s ∈ F.proper ↔ s ∈ F.v ∧ s ≠ ∅ ∧ s ≠ univ := mem_filter
lemma md : s ∈ F.down t ↔ s ∈ F.proper ∧ s ⊆ t := mem_filter
lemma mu : s ∈ F.up t ↔ s ∈ F.proper ∧ t ⊆ s := mem_filter
lemma ml {k : ℕ} : s ∈ F.level k ↔ s ∈ F.proper ∧ #s = k := mem_filter
lemma mt : s ∈ F.part t ↔ s ∈ F.v ∧ s ⊆ t := mem_filter

lemma compl (hs : s ∈ F.v) : sᶜ ∈ F.v := F.diff F.top hs
lemma cup (hs : s ∈ F.v) (ht : t ∈ F.v) : s ∪ t ∈ F.v := by
  simpa using compl (F.cap (compl hs) (compl ht))
lemma pc (hs : s ∈ F.proper) : sᶜ ∈ F.proper := by
  obtain ⟨h, h₁, h₂⟩ := mp.mp hs
  exact mp.mpr ⟨compl h, by simpa, by simpa⟩
lemma widths (hs : s ∈ F.proper) : 2 ≤ #s ∧ #s ≤ 6 := by
  have h := mp.mp hs
  have h' := mp.mp (pc hs)
  have := F.wide h'.1 h'.2.1
  rw [compSize] at this
  exact ⟨F.wide h.1 h.2.1, by omega⟩

lemma product (F : Family) (t : B) (hs : s ∈ F.v) :
    #(F.part t) ≤ #(F.part (t ∩ s)) * #(F.part (t \ s)) := by
  rw [← card_product]
  apply card_le_card_of_injOn (fun a : B => (a ∩ s, a \ s))
  · intro a ha
    obtain ⟨h, h'⟩ := mt.mp ha
    exact mem_product.mpr ⟨mt.mpr ⟨F.cap h hs, by grind⟩, mt.mpr ⟨F.diff h hs, by grind⟩⟩
  · intro a _ b _ he
    simp only [Prod.mk.injEq] at he
    ext x
    have h1 := Finset.ext_iff.mp he.1 x
    have h2 := Finset.ext_iff.mp he.2 x
    grind

-- Split at a proper invariant subset and count the two projections.
lemma small (F : Family) (t : B) : #(F.part t) ≤ 2 ^ (#t / 2) := by
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    by_cases h : ∃ s ∈ F.v, s ⊆ t ∧ s ≠ ∅ ∧ s ≠ t
    · obtain ⟨s, hs, sub, hn, ne⟩ := h
      have lt := card_lt_card (show s ⊂ t from Finset.ssubset_iff_subset_ne.mpr ⟨sub, ne⟩)
      have pos := F.wide hs hn
      have lt' := card_sdiff_of_subset sub
      have h1 := F.product t hs
      rw [inter_eq_right.mpr sub] at h1
      have h2 := ih s (Finset.ssubset_iff_subset_ne.mpr ⟨sub, ne⟩)
      have h3 := ih (t \ s) (Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset, fun e => by
        have := congrArg Finset.card e
        omega⟩)
      apply h1.trans
      apply (Nat.mul_le_mul h2 h3).trans
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    · by_cases le : #t < 2
      · have ho : #(F.part t) ≤ 1 := by
          apply card_le_one.mpr
          intro a ha b hb
          have az : ∀ x ∈ F.part t, x = ∅ := by
            intro x hx
            obtain ⟨hv, sub⟩ := mt.mp hx
            by_contra ne
            have := F.wide hv ne
            have := card_le_card sub
            omega
          exact (az a ha).trans (az b hb).symm
        exact ho.trans (Nat.one_le_pow _ _ (by decide))
      · have ss : F.part t ⊆ {∅, t} := by
          intro a ha
          obtain ⟨hv, sub⟩ := mt.mp ha
          simp only [mem_insert, mem_singleton]
          by_contra! he
          exact h ⟨a, hv, sub, he.1.ne_empty, he.2⟩
        apply ((card_le_card ss).trans card_le_two).trans
        exact (show (2 : ℕ) ^ 1 ≤ 2 ^ (#t / 2) from Nat.pow_le_pow_right (by decide) (by omega))

lemma allPart (F : Family) : F.part univ = F.v := by ext; simp [part]
lemma isolate (F : Family) : F.v = insert ∅ (insert univ F.proper) := by
  ext s
  simp only [mem_insert, mp]
  by_cases h : s = ∅
  · simp [h, F.nil]
  by_cases h' : s = univ
  · simp [h', F.top]
  simp [h, h']

lemma properCard (F : Family) : #F.v = #F.proper + 2 := by
  rw [F.isolate, card_insert_of_notMem, card_insert_of_notMem]
  · simp [mp]
  · simp [mp]; exact (show (∅ : B) ≠ univ by intro e; have := congrArg Finset.card e; simp at this)

lemma allBound (F : Family) : #F.proper ≤ 14 := by
  have h := F.small univ
  rw [allPart, properCard, eight] at h
  omega

lemma oddBound (h : 0 < F.odd) : #F.proper ≤ 6 := by
  obtain ⟨s, hs⟩ := card_pos.mp h
  obtain ⟨hs, sz⟩ := ml.mp hs
  have hh := F.product univ (mp.mp hs).1
  rw [allPart, properCard, univ_inter, ← compl_eq_univ_sdiff] at hh
  have ss := (Nat.mul_le_mul (F.small s) (F.small sᶜ))
  rw [compSize, sz] at ss
  omega

lemma up_eq (F : Family) (s : B) : #(F.up s) = #(F.down sᶜ) := by
  apply card_bij (fun a _ => aᶜ)
  · intro a ha
    obtain ⟨ha, sub⟩ := mu.mp ha
    exact md.mpr ⟨pc ha, compl_le_compl sub⟩
  · intro a _ b _ h
    exact compl_injective h
  · intro a ha
    obtain ⟨ha, sub⟩ := md.mp ha
    exact ⟨aᶜ, mu.mpr ⟨pc ha, by simpa using compl_le_compl sub⟩, compl_compl _⟩

lemma level_eq (F : Family) (k : ℕ) (hk : k ≤ 8) : #(F.level k) = #(F.level (8-k)) := by
  apply card_bij (fun a _ => aᶜ)
  · intro a ha
    obtain ⟨ha, sz⟩ := ml.mp ha
    exact ml.mpr ⟨pc ha, by rw [compSize, sz]⟩
  · intro a _ b _ h
    exact compl_injective h
  · intro a ha
    obtain ⟨ha, sz⟩ := ml.mp ha
    exact ⟨aᶜ, ml.mpr ⟨pc ha, by rw [compSize, sz]; omega⟩, compl_compl _⟩

lemma down_le (F : Family) (s : B) : #(F.down s) + 1 ≤ 2 ^ (#s / 2) := by
  have sub : insert ∅ (F.down s) ⊆ F.part s := by
    intro a ha
    rcases mem_insert.mp ha with rfl | ha
    · exact mt.mpr ⟨F.nil, empty_subset _⟩
    · exact mt.mpr ⟨(mp.mp (md.mp ha).1).1, (md.mp ha).2⟩
  have hv := (card_le_card sub).trans (F.small s)
  rw [card_insert_of_notMem (by simp [md, mp])] at hv
  exact hv

lemma short (F : Family) (h : #s ≤ 3) : #(F.down s) ≤ 1 := by
  have h1 := (F.down_le s).trans
    (Nat.pow_le_pow_right (by decide) (show #s / 2 ≤ 1 by omega))
  omega

lemma restrict_down (F : Family) (hn : s ∉ F.v) :
    ∃ t : B, #t < #s ∧ F.down s ⊆ F.down t := by
  obtain ⟨t, ht, htmax⟩ := exists_max_image (F.part s) Finset.card
    ⟨∅, mt.mpr ⟨F.nil, empty_subset _⟩⟩
  obtain ⟨htv, sub⟩ := mt.mp ht
  refine ⟨t, card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub, fun e => hn (e ▸ htv)⟩), ?_⟩
  intro a ha
  obtain ⟨ha, suba⟩ := md.mp ha
  have hu := htmax (a ∪ t) (mt.mpr ⟨cup (mp.mp ha).1 htv, union_subset suba sub⟩)
  have he := eq_of_subset_of_card_le (subset_union_right (s₁ := a) (s₂ := t)) hu
  exact md.mpr ⟨ha, he.symm ▸ subset_union_left⟩

lemma nonfull (hs : s ∉ F.v) (h : #s ≤ 4) : #(F.down s) ≤ 1 := by
  obtain ⟨t, lt, sub⟩ := F.restrict_down hs
  exact (card_le_card sub).trans (F.short (by omega))

lemma atMostThree (F : Family) (h : #s ≤ 5) : #(F.down s) ≤ 3 := by
  have h1 := (F.down_le s).trans
    (Nat.pow_le_pow_right (by decide) (show #s / 2 ≤ 2 by omega))
  omega

lemma levelSum (F : Family) (f : B → ℕ) :
    F.proper.sum f = (F.level 2).sum f + (F.level 3).sum f +
      (F.level 4).sum f + (F.level 5).sum f + (F.level 6).sum f := by
  have h := sum_fiberwise_of_maps_to (s := F.proper) (t := {2,3,4,5,6})
    (g := Finset.card) (by
      intro s hs
      obtain ⟨_, _⟩ := widths hs
      simp only [mem_insert, mem_singleton]
      omega) f
  simpa [level, add_assoc] using h.symm

lemma atom (hs : s ∈ F.v) (ht : t ∈ F.v) (h : #s ≤ 3) :
    s ⊆ t ∨ s ⊆ tᶜ := by
  by_cases h1 : s \ t = ∅
  · left; intro x hx; have := Finset.ext_iff.mp h1 x; grind
  by_cases h2 : s ∩ t = ∅
  · right; intro x hx; have := Finset.ext_iff.mp h2 x; grind [Finset.mem_compl]
  have := F.wide (F.cap hs ht) h2
  have := F.wide (F.diff hs ht) h1
  have := card_sdiff_add_card_inter s t
  omega

lemma atoms (F : Family) (k : ℕ) (h : k ≤ 3) : #(F.level k) * k ≤ 8 := by
  have hd : (↑(F.level k) : Set B).PairwiseDisjoint (fun a => a) := by
    apply pairwiseDisjoint_iff.mpr
    intro a ha b hb hab
    obtain ⟨ha, ea⟩ := ml.mp ha
    obtain ⟨hb, eb⟩ := ml.mp hb
    rcases atom (mp.mp ha).1 (mp.mp hb).1 (by omega) with sub | sub
    · exact eq_of_subset_of_card_le sub (by omega)
    · obtain ⟨x,hx⟩ := hab
      have h1 := sub (mem_inter.mp hx).1
      exact False.elim (mem_compl.mp h1 (mem_inter.mp hx).2)
  have hc := maxSize ((F.level k).biUnion (fun a => a))
  rw [card_biUnion hd, sum_congr rfl (g := fun _ => k) (fun a ha => (ml.mp ha).2),
    sum_const, smul_eq_mul] at hc
  exact hc

lemma pairs (F : Family) : #(F.level 2) ≤ 4 := by
  have := F.atoms 2 (by decide)
  omega
lemma triples (F : Family) : #(F.level 3) ≤ 2 := by
  have := F.atoms 3 (by decide)
  omega

lemma noFour (h : 0 < F.odd) (hs : s ∈ F.v) (e : #s = 4) : False := by
  obtain ⟨t, ht⟩ := card_pos.mp h
  obtain ⟨ht, et⟩ := ml.mp ht
  have bad : ∀ u ∈ F.v, #u = 4 → t ⊆ u → False := by
    intro u hu eu sub
    have he := card_sdiff_of_subset sub
    have ne : u \ t ≠ ∅ := by intro hh; rw [hh, card_empty] at he; omega
    have := F.wide (F.diff hu (mp.mp ht).1) ne
    omega
  rcases atom (mp.mp ht).1 hs (by omega) with sub | sub
  · exact bad s hs e sub
  · exact bad sᶜ (compl hs) (by rw [compSize, e]) sub

lemma eraseHalf (hs : s ∈ F.proper) (e : #s = 4) :
    #((F.down s).erase s) ≤ 2 := by
  rw [card_erase_of_mem (md.mpr ⟨hs, Subset.rfl⟩)]
  have := F.atMostThree (s := s) (by omega)
  omega

lemma fours (F : Family) : #(F.level 4) ≤ 6 := by
  by_cases e : F.level 4 = ∅
  · simp [e]
  obtain ⟨s, hs⟩ := nonempty_iff_ne_empty.mpr e
  obtain ⟨hp, es⟩ := ml.mp hs
  have sc : #sᶜ = 4 := by rw [compSize, es]
  let m := (F.level 4 \ {s, sᶜ})
  have inj : #m ≤ #((F.down s).erase s) * #((F.down sᶜ).erase sᶜ) := by
    rw [← card_product]
    apply card_le_card_of_injOn (fun a : B => (a ∩ s, a ∩ sᶜ))
    · intro a ha
      obtain ⟨ha, ne⟩ := mem_sdiff.mp ha
      obtain ⟨ha, ea⟩ := ml.mp ha
      simp only [mem_insert, mem_singleton, not_or] at ne
      have aux : ∀ b ∈ F.proper, #b = 4 → a ≠ b → a ≠ bᶜ →
          a ∩ b ∈ (F.down b).erase b := by
        intro b hb eb ne₁ ne₂
        have hbc : #bᶜ = 4 := by rw [compSize, eb]
        apply mem_erase.mpr
        refine ⟨fun he => ne₁ (eq_of_subset_of_card_le (show b ⊆ a by grind)
          (by omega)).symm, md.mpr ⟨mp.mpr ⟨F.cap (mp.mp ha).1 (mp.mp hb).1,
            fun he => ne₂ (eq_of_subset_of_card_le (show a ⊆ bᶜ by intro x hx; have := Finset.ext_iff.mp he x; grind [Finset.mem_compl]) (by omega)),
            ?_⟩, inter_subset_right⟩⟩
        intro he
        have h := card_le_card (show (univ : B) ⊆ b by grind)
        rw [eight] at h
        omega
      exact mem_product.mpr ⟨aux s hp es ne.1 ne.2, aux sᶜ (pc hp) sc ne.2 (by simpa using ne.1)⟩
    · intro a _ b _ he
      simp only [Prod.mk.injEq] at he
      ext x
      have := Finset.ext_iff.mp he.1 x
      have := Finset.ext_iff.mp he.2 x
      grind [Finset.mem_compl]
  have hh := inj.trans (Nat.mul_le_mul (eraseHalf hp es) (eraseHalf (pc hp) sc))
  have sub : F.level 4 ⊆ m ∪ {s, sᶜ} := by unfold m; grind
  have h := (card_le_card sub).trans (card_union_le _ _)
  have := card_le_two (a := s) (b := sᶜ)
  omega

def Link (F G : Family) := ∀ ⦃s⦄, s ∈ F.v → s ∈ G.v → #s ≠ 2

lemma Link.symm (h : Link F G) : Link G F := fun _ hs ht => h ht hs

lemma Link.low (h : Link F G) (hs : s ∈ F.proper) (ht : t ∈ G.proper) (st : t ⊆ s) :
    3 ≤ #s := by
  have e := card_le_card st
  have := widths ht
  by_contra! bad
  have ee := eq_of_subset_of_card_le st (by omega)
  subst t
  exact h (mp.mp hs).1 (mp.mp ht).1 (by omega)

lemma Link.high (h : Link F G) (hs : s ∈ F.proper) (ht : t ∈ G.proper) (st : t ⊆ s) :
    #t ≤ 5 := by
  have hl := h.symm.low (pc ht) (pc hs) (compl_le_compl st)
  rw [compSize] at hl
  omega

lemma Link.down_zero (h : Link F G) (hs : s ∈ F.proper) (e : #s = 2) :
    #(G.down s) = 0 := by
  by_contra ne
  obtain ⟨t,ht⟩ := card_pos.mp (Nat.pos_of_ne_zero ne)
  have := h.low hs (md.mp ht).1 (md.mp ht).2
  omega

lemma Link.up_zero (h : Link F G) (hs : s ∈ G.proper) (e : #s = 6) :
    #(F.up s) = 0 := by
  rw [up_eq]
  exact h.symm.down_zero (pc hs) (by rw [compSize, e])

lemma Link.down_bound (h : Link F G) (hs : s ∈ F.proper) : #(G.down s) ≤ 3 := by
  by_cases h₀ : #s ≤ 5
  · exact G.atMostThree h₀
  have hw := widths hs
  have ne : s ∉ G.v := by
    intro hg
    exact h (compl (mp.mp hs).1) (compl hg) (by rw [compSize]; omega)
  obtain ⟨t, lt, sub⟩ := G.restrict_down ne
  exact (card_le_card sub).trans (G.atMostThree (by omega))

lemma Link.up_bound (h : Link F G) (hs : s ∈ G.proper) : #(F.up s) ≤ 3 := by
  rw [up_eq]
  exact h.symm.down_bound (pc hs)

-- A row in a nested pair pins its entire four-element half in the first set.
lemma Link.pin (h : Link F G) (us : u ∈ F.v) (ut : u ∈ G.v) (eu : #u = 4)
    (hs : s ∈ F.proper) (ht : t ∈ G.proper) (st : t ⊆ s)
    {x : X} (hx : x ∈ t) (hxu : x ∈ u) : u ⊆ s := by
  by_contra hn
  have hn' : u \ s ≠ ∅ := by
    intro e
    apply hn
    intro y hy
    have := Finset.ext_iff.mp e y
    grind
  have hd := F.wide (F.diff us (mp.mp hs).1) hn'
  have hc := card_sdiff_add_card_inter u s
  have hi := G.cap ut (mp.mp ht).1
  have hh := G.wide hi (show u ∩ t ≠ ∅ from
    (show (u ∩ t).Nonempty from ⟨x, mem_inter.mpr ⟨hxu,hx⟩⟩).ne_empty)
  have sub : u ∩ t ⊆ u ∩ s := by grind
  have le := card_le_card sub
  have eq := eq_of_subset_of_card_le sub (by omega)
  exact h (F.cap us (mp.mp hs).1) (eq ▸ hi) (by omega)

lemma Link.lock (h : Link F G) (us : u ∈ F.v) (ut : u ∈ G.v) (eu : #u = 4)
    (hs : s ∈ F.proper) (ht : t ∈ G.proper) (st : t ⊆ s) :
    (u ⊆ s ∧ t ⊆ u) ∨ (uᶜ ⊆ s ∧ t ⊆ uᶜ) := by
  have p := fun x => h.pin (x := x) us ut eu hs ht st
  have q := fun x => h.pin (x := x) (compl us) (compl ut) (by rw [compSize, eu]) hs ht st
  obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr (mp.mp ht).2.1
  have ne := (mp.mp hs).2.2
  have bad : u ⊆ s → uᶜ ⊆ s → False := by
    intro h₁ h₂; apply ne; ext y; grind [Finset.mem_compl]
  by_cases xu : x ∈ u
  · have sub := p x hx xu
    left
    refine ⟨sub, ?_⟩
    intro y hy
    by_contra hn
    exact bad sub (q y hy (mem_compl.mpr hn))
  · have sub := q x hx (mem_compl.mpr xu)
    right
    refine ⟨sub, ?_⟩
    intro y hy
    exact mem_compl.mpr fun hu => bad (p y hy hu) sub

lemma Link.down_lock (h : Link F G) (us : u ∈ F.v) (ut : u ∈ G.v) (eu : #u = 4)
    (hs : s ∈ F.level 4) (hd : #(G.down s) ≠ 0) : s ∈ ({u, uᶜ} : Fam) := by
  obtain ⟨t,ht⟩ := card_pos.mp (Nat.pos_of_ne_zero hd)
  obtain ⟨hs, e⟩ := ml.mp hs
  obtain ⟨ht, st⟩ := md.mp ht
  simp only [mem_insert, mem_singleton]
  rcases h.lock us ut eu hs ht st with ⟨sub,_⟩ | ⟨sub,_⟩
  · exact Or.inl (eq_of_subset_of_card_le sub (by omega)).symm
  · exact Or.inr (eq_of_subset_of_card_le sub (by rw [compSize]; omega)).symm

lemma Link.up_lock (h : Link F G) (us : u ∈ F.v) (ut : u ∈ G.v) (eu : #u = 4)
    (hs : s ∈ G.level 4) (hd : #(F.up s) ≠ 0) : s ∈ ({u, uᶜ} : Fam) := by
  obtain ⟨t,ht⟩ := card_pos.mp (Nat.pos_of_ne_zero hd)
  obtain ⟨hs, e⟩ := ml.mp hs
  obtain ⟨ht, st⟩ := mu.mp ht
  simp only [mem_insert, mem_singleton]
  rcases h.lock us ut eu ht hs st with ⟨_,sub⟩ | ⟨_,sub⟩
  · exact Or.inl (eq_of_subset_of_card_le sub (by omega))
  · exact Or.inr (eq_of_subset_of_card_le sub (by rw [compSize]; omega))

lemma down_unique (F : Family) (n : #s ≤ 5) {a b : B} (ha : a ∈ F.down s)
    (hb : b ∈ F.down s) (ca : 3 ≤ #a) (cb : 3 ≤ #b)
    (da : #a ≤ 4) (db : #b ≤ 4) : a = b := by
  obtain ⟨ha,sa⟩ := md.mp ha
  obtain ⟨hb,sb⟩ := md.mp hb
  have va := (mp.mp ha).1
  have vb := (mp.mp hb).1
  have diff : ∀ t ∈ F.v, #(t : B) = 0 ∨ 2 ≤ #t := by
    intro t ht
    by_cases he : t = ∅
    · simp [he]
    · exact Or.inr (F.wide ht he)
  have := diff _ (F.diff va vb)
  have := diff _ (F.diff vb va)
  have := diff _ (F.cap va vb)
  have := card_union_add_card_inter a b
  have := card_sdiff_add_card_inter a b
  have hba := card_sdiff_add_card_inter b a
  rw [inter_comm b a] at hba
  have := card_le_card (union_subset sa sb)
  have eq : #(a ∩ b) = #a ∧ #a = #b := by omega
  exact (eq_of_subset_of_card_le (inter_subset_left (s₂ := b) (s₁ := a))
    eq.1.ge).symm.trans (eq_of_subset_of_card_le inter_subset_right (by omega))

end Family

open Family

lemma sumBound {α : Type} {f : α → ℕ} {S : Finset α} {n m : ℕ} (h : #S ≤ n)
    (hh : ∀ a ∈ S, f a ≤ m) : S.sum f ≤ n*m := by
  simpa only [smul_eq_mul] using (sum_le_card_nsmul S f m hh).trans
    (show #S • m ≤ n*m by rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ h)

lemma sparse {α : Type} {f : α → ℕ} {S : Finset α} {n m : ℕ}
    (h : #{x ∈ S | f x ≠ 0} ≤ n) (hh : ∀ a ∈ S, f a ≤ m) : S.sum f ≤ n*m := by
  have hs := sumBound (f := f) h (m := m) (fun a ha => hh a (mem_filter.mp ha).1)
  rw [sum_subset (filter_subset _ _) (by intro a ha hne; by_contra bad; exact hne (mem_filter.mpr ⟨ha,bad⟩))] at hs
  simpa using hs

lemma sparseTwo {f : B → ℕ} {S : Fam} {m : ℕ} (u : B)
    (h : ∀ s ∈ S, f s ≠ 0 → s ∈ ({u, uᶜ} : Fam))
    (hh : ∀ a ∈ S, f a ≤ m) : S.sum f ≤ 2*m := by
  apply sparse _ hh
  apply le_trans _ (card_le_two (a := u) (b := uᶜ))
  apply card_le_card
  intro a ha
  exact h a (mem_filter.mp ha).1 (mem_filter.mp ha).2

structure Table where
  p : ℕ → X → X
  inj : ∀ i, Function.Injective (p i)
  fresh : ∀ (i : ℕ) (x : X) {a b : ℕ}, a < 8 → b < 8 → p (i+a) x = p (i+b) x → a = b

namespace Table
variable (D : Table) {i n : ℕ} {s t : B}

def F (i : ℕ) : Family where
  v := univ.filter (fun a : B => a.image (D.p i) = a.image (D.p (i+1)))
  nil := by simp
  top := by
    simp only [mem_filter, mem_univ, true_and]
    have full (j : ℕ) : (univ : B).image (D.p j) = univ :=
      eq_of_subset_of_card_le (subset_univ _) (by rw [card_image_of_injective _ (D.inj j)])
    rw [full, full]
  cap := by
    intro s t hs ht
    simp only [mem_filter, mem_univ, true_and] at *
    rw [image_inter _ _ (D.inj _), image_inter _ _ (D.inj _), hs, ht]
  diff := by
    intro s t hs ht
    simp only [mem_filter, mem_univ, true_and] at *
    rw [image_sdiff _ _ (D.inj _), image_sdiff _ _ (D.inj _), hs, ht]
  wide := by
    intro s hs ne
    by_contra! bad
    have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr ne)
    obtain ⟨x,rfl⟩ := card_eq_one.mp (show #s = 1 by omega)
    simp at hs
    have := D.fresh i x (a := 0) (b := 1) (by decide) (by decide) hs
    omega

lemma valid {D : Table} (hs : s ∈ (D.F i).v) :
    s.image (D.p i) = s.image (D.p (i+1)) := (mem_filter.mp hs).2

-- In a nested interval all the consecutive images of a surviving row
-- must lie in the columns of the largest member.
def Pool (i n : ℕ) (s c : B) : Prop :=
  ∃ x ∈ s, ∀ j ≤ n, D.p (i+j) x ∈ c

lemma room {k : ℕ} (h : D.Pool i n s (s.image (D.p k))) (hn : n < 8) : n+1 ≤ #s := by
  obtain ⟨x, hx, he⟩ := h
  have sub : (range (n+1)).image (fun j => D.p (i+j) x) ⊆ s.image (D.p k) := by
    intro y hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact he j (Nat.le_of_lt_succ (mem_range.mp hj))
  have hc := card_le_card sub
  rw [card_image_of_injOn, card_range, card_image_of_injective _ (D.inj _)] at hc
  · exact hc
  · intro a ha b hb hab
    exact D.fresh i x (lt_of_lt_of_le (mem_range.mp ha) hn)
      (lt_of_lt_of_le (mem_range.mp hb) hn) hab

lemma seed (i : ℕ) (h : s ≠ ∅) : D.Pool i 0 s (s.image (D.p i)) := by
  obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr h
  exact ⟨x,hx, fun j hj => by obtain rfl : j = 0 := (by omega); exact mem_image_of_mem _ hx⟩

lemma prepend (hs : s ∈ (D.F i).v) (sub : t ⊆ s)
    (h : D.Pool (i+1) n t (t.image (D.p (i+1)))) :
    D.Pool i (n+1) s (s.image (D.p i)) := by
  obtain ⟨x,hx,he⟩ := h
  refine ⟨x,sub hx, ?_⟩
  rintro (_|j) hj
  · exact mem_image_of_mem _ (sub hx)
  · rw [valid hs, show i+j.succ = i+1+j by omega]
    exact image_mono _ sub (he j (by omega))

lemma append (hs : s ∈ (D.F (i+n)).v) (sub : t ⊆ s)
    (h : D.Pool i n t (t.image (D.p (i+n)))) :
    D.Pool i (n+1) s (s.image (D.p (i+(n+1)))) := by
  obtain ⟨x,hx,he⟩ := h
  refine ⟨x,sub hx, ?_⟩
  intro j hj
  by_cases eq : j = n+1
  · subst j; exact mem_image_of_mem _ (sub hx)
  · rw [← Nat.add_assoc, ← valid hs]
    exact image_mono _ sub (he j (by omega))

lemma link (i : ℕ) : Link (D.F i) (D.F (i+1)) := by
  intro s hs ht he
  have ne : s ≠ ∅ := by intro e; simp [e] at he
  have := D.room (D.prepend hs Subset.rfl
    (D.prepend ht Subset.rfl (D.seed _ ne))) (by decide)
  omega

def path : ℕ → ℕ → B → ℕ
  | _, 0, _ => 1
  | i, n+1, s => ∑ t ∈ (D.F i).down s, path (i+1) n t

def count (i n : ℕ) := D.path i n univ

lemma path_succ (i n : ℕ) (s : B) :
    D.path i (n+1) s = ∑ t ∈ (D.F i).down s, D.path (i+1) n t := by rw [path]

lemma first (i n : ℕ) :
    D.count i (n+1) = ∑ t ∈ (D.F i).proper, D.path (i+1) n t := by
  simp [count, path_succ, down]

lemma one (i : ℕ) (s : B) : D.path i 1 s = #((D.F i).down s) := by
  simp [path]

lemma countOne (i : ℕ) : D.count i 1 = #(D.F i).proper := by simp [count,one,down]

lemma second (i n : ℕ) :
    D.count i (n+2) = ∑ t ∈ (D.F (i+1)).proper,
      #((D.F i).up t) * D.path (i+2) n t := by
  rw [D.first]
  simp only [path_succ, down, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  rw [← sum_filter]
  simp [up]

lemma nextStep (h : D.path i (n+1) s ≠ 0) :
    ∃ t ∈ (D.F i).down s, D.path (i+1) n t ≠ 0 := by
  by_contra! bad
  exact h ((D.path_succ _ _ _).trans (sum_eq_zero bad))

lemma poolPath (h : D.path i (n+1) s ≠ 0) : D.Pool i (n+1) s (s.image (D.p i)) := by
  induction n generalizing i s with
  | zero =>
    obtain ⟨t,ht,_⟩ := D.nextStep h
    obtain ⟨hp,sub⟩ := md.mp ht
    have h₀ := D.prepend (mp.mp hp).1 Subset.rfl (D.seed (i+1) (mp.mp hp).2.1)
    obtain ⟨x,hx,hv⟩ := h₀
    exact ⟨x, sub hx, fun j hj => image_mono _ sub (hv j hj)⟩
  | succ n ih =>
    obtain ⟨t,ht,htp⟩ := D.nextStep h
    obtain ⟨hp,sub⟩ := md.mp ht
    obtain ⟨x,hx,hv⟩ := D.prepend (mp.mp hp).1 Subset.rfl (ih htp)
    exact ⟨x, sub hx, fun j hj => image_mono _ sub (hv j hj)⟩

lemma pathSize (hs : s ∈ (D.F i).proper) (h : D.path (i+1) (n+1) s ≠ 0)
    (hn : n ≤ 5) : n+3 ≤ #s :=
  D.room (D.prepend (mp.mp hs).1 Subset.rfl (D.poolPath h)) (by omega)

lemma longZero (i n : ℕ) (h : 6 ≤ n) (h' : n ≤ 7) : D.count i n = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k+2 := ⟨n-2, by omega⟩
  rw [D.first]
  apply sum_eq_zero
  intro s hs
  by_contra ne
  have := D.pathSize hs ne (by omega)
  have := widths hs
  omega

-- Record transitions admitting a three-element cut.
def tax (i : ℕ) := if 0 < (D.F i).odd then 1 else 0

lemma oneBound (i : ℕ) : D.count i 1 + 8 * D.tax i ≤ 14 := by
  rw [D.countOne, tax]
  split
  · next h => have := oddBound h; omega
  · have := (D.F i).allBound; omega

lemma sumFourDown {F G : Family} (h : Link F G) :
    (∑ s ∈ F.level 4, #(G.down s)) ≤ 6 := by
  by_cases ex : ∃ u ∈ F.level 4, u ∈ G.v
  · obtain ⟨u, hu, hg⟩ := ex
    obtain ⟨hu, eu⟩ := ml.mp hu
    exact sparseTwo (f := fun s => #(G.down s)) (m := 3) u
      (fun _ hs => h.down_lock (mp.mp hu).1 hg eu hs)
      (fun _ hs => h.down_bound (ml.mp hs).1)
  · apply sumBound (n := 6) (m := 1) F.fours
    intro s hs
    exact nonfull (fun hg => ex ⟨s,hs,hg⟩) (ml.mp hs).2.le

lemma twoBound (i : ℕ) : D.count i 2 ≤ 18 := by
  rw [D.first]
  simp only [one]
  have h := D.link i
  by_cases ho : 0 < (D.F i).odd
  · exact sumBound (n := 6) (m := 3) (oddBound ho) (fun _ hs => h.down_bound hs)
  · rw [(D.F i).levelSum]
    have h₀ : (D.F i).level 3 = ∅ := card_eq_zero.mp (Nat.eq_zero_of_not_pos ho)
    have h₁ : (D.F i).level 5 = ∅ := by
      apply card_eq_zero.mp
      have := (D.F i).level_eq 3 (by decide)
      rw [h₀, card_empty] at this
      exact this.symm
    have hz : (∑ s ∈ (D.F i).level 2, #((D.F (i+1)).down s)) = 0 :=
      sum_eq_zero fun s hs => h.down_zero (ml.mp hs).1 (ml.mp hs).2
    have h₆ : #((D.F i).level 6) ≤ 4 :=
      ((D.F i).level_eq 6 (by decide)).le.trans (D.F i).pairs
    have hh := sumBound (f := fun s => #((D.F (i+1)).down s)) h₆ (m := 3)
      (fun _ hs => h.down_bound (ml.mp hs).1)
    rw [hz, h₀, h₁, sum_empty]
    rw [zero_add,zero_add,add_zero]
    exact Nat.add_le_add (sumFourDown h) hh

-- A common split can raise a triple count to 18, but forces both
-- neighboring triple counts to vanish by the five distinct images rule.
def special (i : ℕ) : Prop :=
  ∃ u : B, #u = 4 ∧ u ∈ (D.F i).v ∧ u ∈ (D.F (i+1)).v ∧ u ∈ (D.F (i+2)).v

def weight (i : ℕ) (s : B) := #((D.F i).up s) * #((D.F (i+2)).down s)

lemma threeEq (i : ℕ) : D.count i 3 = ((D.F (i+1)).proper.sum (D.weight i)) := by
  rw [D.second]
  simp only [one]; rfl

lemma noSplit (h : ¬D.special i) (hs : s ∈ (D.F (i+1)).level 4) : D.weight i s ≤ 3 := by
  obtain ⟨hs, es⟩ := ml.mp hs
  have l := (D.link i).up_bound hs
  have r := (D.link (i+1)).down_bound hs
  unfold weight
  by_cases e : s ∈ (D.F i).v
  · have n : s ∉ (D.F (i+2)).v := fun hh => h ⟨s,es,e,(mp.mp hs).1,hh⟩
    exact Nat.mul_le_mul l (nonfull n es.le)
  · have n : sᶜ ∉ (D.F i).v := fun hh => e (by simpa using compl hh)
    rw [up_eq]
    exact Nat.mul_le_mul (nonfull n (by rw [compSize,es])) r

lemma sumMidNo (h : ¬D.special i) :
    ((D.F (i+1)).level 4).sum (D.weight i) ≤ 6 := by
  by_cases ex : ∃ u ∈ (D.F (i+1)).level 4, u ∈ (D.F i).v
  · obtain ⟨u,hu,hl⟩ := ex
    obtain ⟨hu,e⟩ := ml.mp hu
    apply sparseTwo (m := 3) u _ (fun _ hs => D.noSplit h hs)
    intro s hs hn
    exact (D.link i).up_lock hl (mp.mp hu).1 e hs (left_ne_zero_of_mul hn)
  by_cases ey : ∃ u ∈ (D.F (i+1)).level 4, u ∈ (D.F (i+2)).v
  · obtain ⟨u,hu,hr⟩ := ey
    obtain ⟨hu,e⟩ := ml.mp hu
    apply sparseTwo (m := 3) u _ (fun _ hs => D.noSplit h hs)
    intro s hs hn
    exact (D.link (i+1)).down_lock (mp.mp hu).1 hr e hs (right_ne_zero_of_mul hn)
  apply sumBound (n := 6) (m := 1) (D.F (i+1)).fours
  intro s hs
  have n : sᶜ ∉ (D.F i).v := fun hh => ex ⟨s,hs,by simpa using compl hh⟩
  have n' : s ∉ (D.F (i+2)).v := fun hh => ey ⟨s,hs,hh⟩
  rw [weight,up_eq]
  exact Nat.mul_le_mul (nonfull n (by rw [compSize,(ml.mp hs).2])) (nonfull n' (ml.mp hs).2.le)

lemma sumMidYes (h : D.special i) :
    ((D.F (i+1)).level 4).sum (D.weight i) ≤ 18 := by
  obtain ⟨u,e,hl,hu,_⟩ := h
  apply sparseTwo (m := 9) u
  · intro s hs hn
    exact (D.link i).up_lock hl hu e hs (left_ne_zero_of_mul hn)
  · intro s hs
    exact Nat.mul_le_mul ((D.link i).up_bound (ml.mp hs).1)
      ((D.link (i+1)).down_bound (ml.mp hs).1)

lemma threeCore (i : ℕ) :
    D.count i 3 ≤ ((D.F (i+1)).level 4).sum (D.weight i) + 12 * D.tax (i+1) := by
  rw [D.threeEq, levelSum]
  have h₂ : ((D.F (i+1)).level 2).sum (D.weight i) = 0 := by
    apply sum_eq_zero
    intro s hs
    rw [weight, (D.link (i+1)).down_zero (ml.mp hs).1 (ml.mp hs).2, mul_zero]
  have h₆ : ((D.F (i+1)).level 6).sum (D.weight i) = 0 := by
    apply sum_eq_zero
    intro s hs
    rw [weight, (D.link i).up_zero (ml.mp hs).1 (ml.mp hs).2, zero_mul]
  have ho : #((D.F (i+1)).level 3) ≤ 2 * D.tax (i+1) := by
    rw [tax]
    split
    · exact (D.F (i+1)).triples
    · next h => unfold odd at h; omega
  have ho' : #((D.F (i+1)).level 5) ≤ 2 * D.tax (i+1) :=
    ((D.F (i+1)).level_eq 5 (by decide)).le.trans ho
  have h₃ := sumBound (f := D.weight i) ho (m := 3) (by
    intro s hs
    exact Nat.mul_le_mul ((D.link i).up_bound (ml.mp hs).1)
      ((D.F (i+2)).short (ml.mp hs).2.le))
  have h₅ := sumBound (f := D.weight i) ho' (m := 3) (by
    intro s hs
    rw [weight,up_eq]
    exact Nat.mul_le_mul ((D.F i).short (by rw [compSize,(ml.mp hs).2]))
      ((D.link (i+1)).down_bound (ml.mp hs).1))
  omega

lemma threeBound (h : ¬D.special i) : D.count i 3 ≤ 6 + 6 * D.tax (i+1) := by
  have hc := D.threeCore i
  have := D.sumMidNo h
  by_cases ho : 0 < (D.F (i+1)).odd
  · have e : (D.F (i+1)).level 4 = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro s hs
      exact noFour ho (mp.mp (ml.mp hs).1).1 (ml.mp hs).2
    rw [e,sum_empty,tax,if_pos ho] at hc
    rw [tax,if_pos ho]
    omega
  · rw [tax, if_neg ho] at hc
    omega

lemma specialBound (h : D.special i) : D.count i 3 ≤ 18 := by
  have hc := D.threeCore i
  have := D.sumMidYes h
  obtain ⟨u,e,_,hu,_⟩ := h
  rw [tax,if_neg (fun ho => noFour ho hu e)] at hc
  omega

lemma tripleExists (h : D.count i 3 ≠ 0) :
    ∃ a ∈ (D.F i).proper, ∃ b ∈ (D.F (i+1)).proper, ∃ c ∈ (D.F (i+2)).proper,
      b ⊆ a ∧ c ⊆ b := by
  by_contra bad
  apply h
  rw [D.threeEq]
  apply sum_eq_zero
  intro b hb
  by_contra ne
  obtain ⟨a,ha⟩ := card_pos.mp (Nat.pos_of_ne_zero
    (show #((D.F i).up b) ≠ 0 from left_ne_zero_of_mul ne))
  obtain ⟨c,hc⟩ := card_pos.mp (Nat.pos_of_ne_zero
    (show #((D.F (i+2)).down b) ≠ 0 from right_ne_zero_of_mul ne))
  exact bad ⟨a,(mu.mp ha).1,b,hb,c,(md.mp hc).1,(mu.mp ha).2,(md.mp hc).2⟩

lemma banR {u d : B} (e : #u = 4) (hu : u ∈ (D.F i).v)
    (hv : u ∈ (D.F (i+1)).v) (hw : u ∈ (D.F (i+2)).v)
    (hd : d ∈ (D.F (i+3)).proper) (sub : d ⊆ u) : False := by
  have h₁ := D.prepend (mp.mp hd).1 Subset.rfl (D.seed (i+4) (mp.mp hd).2.1)
  have h₂ := D.prepend hw sub h₁
  have h₃ := D.prepend hv Subset.rfl h₂
  have h₄ := D.prepend hu Subset.rfl h₃
  have := D.room h₄ (by decide)
  omega

lemma banL {u a : B} (e : #u = 4) (hu : u ∈ (D.F (i+1)).v)
    (hv : u ∈ (D.F (i+2)).v) (hw : u ∈ (D.F (i+3)).v)
    (ha : a ∈ (D.F i).proper) (sub : u ⊆ a) : False := by
  have h₁ := D.append (i := i) (n := 0) (mp.mp (pc ha)).1 Subset.rfl
    (D.seed i (mp.mp (pc ha)).2.1)
  have h₂ := D.append (i := i) (n := 1) (compl hu) (compl_le_compl sub) h₁
  have h₃ := D.append (i := i) (n := 2) (compl hv) Subset.rfl h₂
  have h₄ := D.append (i := i) (n := 3) (compl hw) Subset.rfl h₃
  have := D.room h₄ (by decide)
  rw [compSize] at this
  omega

lemma rightZero (h : D.special i) : D.count (i+1) 3 = 0 := by
  by_contra ne
  obtain ⟨u,e,hu,hv,hw⟩ := h
  obtain ⟨b,hb,c,hc,d,hd,bc,cd⟩ := D.tripleExists ne
  rcases (D.link (i+1)).lock hv hw e hb hc bc with ⟨_,sub⟩ | ⟨_,sub⟩
  · exact D.banR e hu hv hw hd (Subset.trans cd sub)
  · exact D.banR (by rw [compSize,e]) (compl hu) (compl hv) (compl hw) hd (Subset.trans cd sub)

lemma leftZero (h : D.special (i+1)) : D.count i 3 = 0 := by
  by_contra ne
  obtain ⟨u,e,hu,hv,hw⟩ := h
  obtain ⟨a,ha,b,hb,c,hc,ab,bc⟩ := D.tripleExists ne
  rcases (D.link (i+1)).lock hu hv e hb hc bc with ⟨sub,_⟩ | ⟨sub,_⟩
  · exact D.banL e hu hv hw ha (Subset.trans sub ab)
  · exact D.banL (by rw [compSize,e]) (compl hu) (compl hv) (compl hw) ha (Subset.trans sub ab)

lemma ceiling3 {a b c : B} (ha : a ∈ (D.F i).proper) (hb : b ∈ (D.F (i+1)).proper)
    (hc : c ∈ (D.F (i+2)).proper) (ab : b ⊆ a) (bc : c ⊆ b) : #c ≤ 4 := by
  have h₁ := D.append (i := i) (n := 0) (mp.mp (pc ha)).1 Subset.rfl
    (D.seed i (mp.mp (pc ha)).2.1)
  have h₂ := D.append (i := i) (n := 1) (mp.mp (pc hb)).1 (compl_le_compl ab) h₁
  have h₃ := D.append (i := i) (n := 2) (mp.mp (pc hc)).1 (compl_le_compl bc) h₂
  have := D.room h₃ (by decide)
  rw [compSize] at this
  omega

lemma extend (ht : t ∈ (D.F i).down s) (h : D.path (i+1) n t ≠ 0) :
    D.path i (n+1) s ≠ 0 := by
  rw [D.path_succ]
  exact Nat.ne_of_gt (lt_of_lt_of_le (Nat.pos_of_ne_zero h)
    (single_le_sum (f := D.path (i+1) n) (fun _ _ => Nat.zero_le _) ht))

lemma shorter (h : D.path i (n+1) s ≠ 0) : D.path i n s ≠ 0 := by
  induction n generalizing i s with
  | zero => simp [path]
  | succ n ih =>
    obtain ⟨t,ht,he⟩ := D.nextStep h
    exact D.extend ht (ih he)

lemma consecutive (h : D.count i 4 ≠ 0) :
    D.count i 3 ≠ 0 ∧ D.count (i+1) 3 ≠ 0 := by
  obtain ⟨a,_,ha⟩ := D.nextStep (i := i) (n := 3) (s := univ) h
  obtain ⟨b,hb,he⟩ := D.nextStep ha
  exact ⟨D.shorter (i := i) (n := 3) (s := univ) h,
    D.extend (md.mpr ⟨(md.mp hb).1,subset_univ _⟩) he⟩

def q (i : ℕ) (s : B) := #((D.F i).up s) * D.path (i+2) 2 s

lemma qShape (hs : s ∈ (D.F (i+1)).proper) (h : D.q i s ≠ 0) :
    (4 ≤ #s ∧ #s ≤ 5) ∧
    ∃ t ∈ (D.F (i+2)).down s, 3 ≤ #t ∧ #t ≤ 4 := by
  have hp : D.path (i+2) 2 s ≠ 0 := right_ne_zero_of_mul h
  obtain ⟨a,ha⟩ := card_pos.mp (Nat.pos_of_ne_zero (show #((D.F i).up s) ≠ 0 from
    left_ne_zero_of_mul h))
  obtain ⟨ha,sa⟩ := mu.mp ha
  obtain ⟨t, ht, htp⟩ := D.nextStep hp
  obtain ⟨hv,st⟩ := md.mp ht
  exact ⟨⟨D.pathSize hs hp (by decide), (D.link i).high ha hs sa⟩,
    t, ht, D.pathSize hv htp (by decide), D.ceiling3 ha hs hv sa st⟩

lemma oddOfFive {F : Family} (hs : s ∈ F.proper) (h : #s = 5) : 0 < F.odd :=
  card_pos.mpr ⟨sᶜ, ml.mpr ⟨pc hs, by rw [compSize,h]⟩⟩

-- For four consecutive proper cuts, use the second cut as the index.
-- Its size is four or five. At most two possible second cuts survive.
lemma qSupport (i : ℕ) :
    #{s ∈ (D.F (i+1)).proper | D.q i s ≠ 0} ≤ 2 := by
  let S := {s ∈ (D.F (i+1)).proper | D.q i s ≠ 0}
  change #S ≤ 2
  have facts (s : B) (hs : s ∈ S) := D.qShape (mem_filter.mp hs).1 (mem_filter.mp hs).2
  by_cases ho : 0 < (D.F (i+1)).odd
  · apply le_trans _ (((D.F (i+1)).level_eq 5 (by decide)).le.trans (D.F (i+1)).triples)
    apply card_le_card
    intro s hs
    have hp := (mem_filter.mp hs).1
    have := (facts s hs).1
    have hn : #s ≠ 4 := noFour ho (mp.mp hp).1
    exact ml.mpr ⟨hp,by omega⟩
  have four (s : B) (hs : s ∈ S) : #s = 4 := by
    have := (facts s hs).1
    have hn : #s ≠ 5 := fun e => ho (oddOfFive (mem_filter.mp hs).1 e)
    omega
  by_cases ht : 0 < (D.F (i+2)).odd
  · have ex (s : B) (hs : s ∈ S) : ∃ t ∈ (D.F (i+2)).level 3, t ⊆ s := by
      obtain ⟨t,hm,lo,hi⟩ := (facts s hs).2
      obtain ⟨hp,sub⟩ := md.mp hm
      have hn : #t ≠ 4 := noFour ht (mp.mp hp).1
      exact ⟨t,ml.mpr ⟨hp,by omega⟩,sub⟩
    choose! f hf hsub using ex
    apply le_trans _ (D.F (i+2)).triples
    apply card_le_card_of_injOn f (fun s hs => hf s hs)
    intro a ha b hb he
    have ea := four a ha
    have eb := four b hb
    have et := (ml.mp (hf a ha)).2
    apply compl_injective
    apply (D.F (i+1)).down_unique (s := (f a)ᶜ) (by rw [compSize,et])
    · exact md.mpr ⟨pc (mem_filter.mp ha).1,compl_le_compl (hsub a ha)⟩
    · rw [he]; exact md.mpr ⟨pc (mem_filter.mp hb).1,compl_le_compl (hsub b hb)⟩
    all_goals rw [compSize]; omega
  have fixed (s : B) (hs : s ∈ S) : s ∈ (D.F (i+2)).proper := by
    obtain ⟨t,hm,lo,hi⟩ := (facts s hs).2
    obtain ⟨hp,sub⟩ := md.mp hm
    have hn : #t ≠ 3 := fun e => ht (card_pos.mpr ⟨t,ml.mpr ⟨hp,e⟩⟩)
    have := four s hs
    exact (eq_of_subset_of_card_le sub (by omega)) ▸ hp
  by_cases e : S = ∅
  · simp [e]
  obtain ⟨u,hu⟩ := nonempty_iff_ne_empty.mpr e
  apply le_trans _ (card_le_two (a := u) (b := uᶜ))
  apply card_le_card
  intro s hs
  exact (D.link (i+1)).down_lock (mp.mp (mem_filter.mp hu).1).1 (mp.mp (fixed u hu)).1
    (four u hu) (ml.mpr ⟨(mem_filter.mp hs).1,four s hs⟩)
    (Nat.ne_of_gt (card_pos.mpr ⟨s,md.mpr ⟨fixed s hs,Subset.rfl⟩⟩))

lemma qWeight (hs : s ∈ (D.F (i+1)).proper) : D.q i s ≤ 3 := by
  by_cases hz : D.q i s = 0
  · omega
  have dims := (D.qShape hs hz).1
  obtain ⟨a,ha⟩ := card_pos.mp (Nat.pos_of_ne_zero (show #((D.F i).up s) ≠ 0 from
    left_ne_zero_of_mul hz))
  obtain ⟨ha,sa⟩ := mu.mp ha
  rw [q,path_succ,mul_sum]
  have bounds (t : B) (ht : t ∈ (D.F (i+2)).down s)
      (he : D.path (i+3) 1 t ≠ 0) : 3 ≤ #t ∧ #t ≤ 4 :=
    ⟨D.pathSize (md.mp ht).1 he (by decide),
      D.ceiling3 ha hs (md.mp ht).1 sa (md.mp ht).2⟩
  apply sparse (n := 1) (m := 3)
  · apply card_le_one.mpr
    intro b hb c hc
    obtain ⟨hb,nb⟩ := mem_filter.mp hb
    obtain ⟨hc,nc⟩ := mem_filter.mp hc
    have eb := bounds b hb (right_ne_zero_of_mul nb)
    have ec := bounds c hc (right_ne_zero_of_mul nc)
    exact (D.F (i+2)).down_unique dims.2 hb hc eb.1 ec.1 eb.2 ec.2
  intro t ht
  by_cases he : D.path (i+3) 1 t = 0
  · rw [he, mul_zero]; omega
  have et := bounds t ht he
  obtain ⟨ht,st⟩ := md.mp ht
  rw [one]
  by_cases h3 : #t = 3
  · exact Nat.mul_le_mul ((D.link i).up_bound hs) ((D.F (i+3)).short h3.le)
  have lim : #((D.F i).up s) ≤ 1 := by
    rw [up_eq]
    by_cases h5 : #s = 5
    · exact (D.F i).short (by rw [compSize,h5])
    have e : #s = 4 := by omega
    have eq := eq_of_subset_of_card_le st (by omega)
    subst t
    apply nonfull _ (by rw [compSize,e])
    intro hv
    obtain ⟨d,hd,_⟩ := D.nextStep he
    exact D.banR e (by simpa using compl hv) (mp.mp hs).1 (mp.mp ht).1
      (md.mp hd).1 (md.mp hd).2
  exact Nat.mul_le_mul lim ((D.link (i+2)).down_bound ht)

lemma fourBound (i : ℕ) : D.count i 4 ≤ 6 := by
  rw [D.second]
  exact sparse (f := D.q i) (n := 2) (m := 3) (D.qSupport i) (fun _ hs => D.qWeight hs)

lemma ceiling4 {a b c d : B} (ha : a ∈ (D.F i).proper) (hb : b ∈ (D.F (i+1)).proper)
    (hc : c ∈ (D.F (i+2)).proper) (hd : d ∈ (D.F (i+3)).proper)
    (ab : b ⊆ a) (bc : c ⊆ b) (cd : d ⊆ c) : #d ≤ 3 := by
  have h₁ := D.append (i := i) (n := 0) (mp.mp (pc ha)).1 Subset.rfl
    (D.seed i (mp.mp (pc ha)).2.1)
  have h₂ := D.append (i := i) (n := 1) (mp.mp (pc hb)).1 (compl_le_compl ab) h₁
  have h₃ := D.append (i := i) (n := 2) (mp.mp (pc hc)).1 (compl_le_compl bc) h₂
  have h₄ := D.append (i := i) (n := 3) (mp.mp (pc hd)).1 (compl_le_compl cd) h₃
  have := D.room h₄ (by decide)
  rw [compSize] at this
  omega

-- In a five-cut window the sizes are forced to be 6, 5, 4, 3, 2.
-- Once the second cut is chosen there is at most one extension.
lemma fiveTail {a b c : B} (ha : a ∈ (D.F i).proper) (hb : b ∈ (D.F (i+1)).proper)
    (hc : c ∈ (D.F (i+2)).proper) (ab : b ⊆ a) (bc : c ⊆ b) :
    D.path (i+3) 2 c ≤ 1 := by
  have bound := D.ceiling3 ha hb hc ab bc
  have hi (d : B) (hd : d ∈ (D.F (i+3)).down c) :=
    D.ceiling4 ha hb hc (md.mp hd).1 ab bc (md.mp hd).2
  rw [D.path_succ]
  apply sparse (n := 1) (m := 1)
  · apply card_le_one.mpr
    intro d hd e he
    obtain ⟨hd,nd⟩ := mem_filter.mp hd
    obtain ⟨he,ne⟩ := mem_filter.mp he
    exact (D.F (i+3)).down_unique (by omega) hd he
      (D.pathSize (md.mp hd).1 nd (by decide)) (D.pathSize (md.mp he).1 ne (by decide))
      ((hi d hd).trans (by decide)) ((hi e he).trans (by decide))
  intro d hd
  rw [D.one]
  exact (D.F (i+4)).short (hi d hd)

lemma fiveMiddle {a b : B} (ha : a ∈ (D.F i).proper) (hb : b ∈ (D.F (i+1)).proper)
    (ab : b ⊆ a) : D.path (i+2) 3 b ≤ 1 := by
  have bound := (D.link i).high ha hb ab
  have hi (c : B) (hc : c ∈ (D.F (i+2)).down b) := D.ceiling3 ha hb (md.mp hc).1 ab (md.mp hc).2
  rw [D.path_succ]
  apply sparse (n := 1) (m := 1)
  · apply card_le_one.mpr
    intro c hc d hd
    obtain ⟨hc,nc⟩ := mem_filter.mp hc
    obtain ⟨hd,nd⟩ := mem_filter.mp hd
    exact (D.F (i+2)).down_unique bound hc hd
      (le_trans (show 3 ≤ 4 by decide) (D.pathSize (md.mp hc).1 nc (by decide)))
      (le_trans (show 3 ≤ 4 by decide) (D.pathSize (md.mp hd).1 nd (by decide))) (hi c hc) (hi d hd)
  intro c hc
  exact D.fiveTail ha hb (md.mp hc).1 ab (md.mp hc).2

lemma fiveBound (i : ℕ) : D.count i 5 ≤ 2 * D.tax (i+1) := by
  rw [D.second]
  have aux (b : B) (hb : b ∈ (D.F (i+1)).proper)
      (ne : #((D.F i).up b) * D.path (i+2) 3 b ≠ 0) :
      #b = 5 ∧ #((D.F i).up b) * D.path (i+2) 3 b ≤ 1 := by
    obtain ⟨a, ha⟩ := card_pos.mp (Nat.pos_of_ne_zero (left_ne_zero_of_mul ne))
    obtain ⟨ha, sub⟩ := mu.mp ha
    have low := D.pathSize (n := 2) hb (right_ne_zero_of_mul ne) (by decide)
    have high := (D.link i).high ha hb sub
    have e : #b = 5 := by omega
    have lim : #((D.F i).up b) ≤ 1 := by
      rw [up_eq]; exact (D.F i).short (by rw [compSize,e])
    exact ⟨e,Nat.mul_le_mul lim (D.fiveMiddle ha hb sub)⟩
  refine le_trans (b := 2 * D.tax (i+1) * 1) ?_ (by simp)
  apply sparse
  · apply le_trans _ (show #((D.F (i+1)).level 5) ≤ 2 * D.tax (i+1) from ?_)
    · apply card_le_card
      intro b hb
      obtain ⟨hb,ne⟩ := mem_filter.mp hb
      exact ml.mpr ⟨hb,(aux b hb ne).1⟩
    · rw [level_eq _ 5 (by decide), tax]
      split
      · exact (D.F (i+1)).triples
      · next h => exact (Nat.eq_zero_of_not_pos h).le
  intro b hb
  by_cases ne : #((D.F i).up b) * D.path (i+2) 3 b ≠ 0
  · exact (aux b hb ne).2
  · omega

-- The five length-three windows and four length-four windows
-- separate into three groups, each with a base allowance of eighteen.
lemma pairCost (i : ℕ) :
    D.count i 3 + D.count i 4 + D.count (i+1) 3 ≤
      18 + 6 * D.tax (i+1) + 6 * D.tax (i+1+1) := by
  by_cases h : D.special i
  · have zero := D.rightZero h
    have z : D.count i 4 = 0 := by
      by_contra ne
      exact (D.consecutive ne).2 zero
    have := D.specialBound h
    omega
  by_cases k : D.special (i+1)
  · have zero := D.leftZero k
    have z : D.count i 4 = 0 := by
      by_contra ne
      exact (D.consecutive ne).1 zero
    have := D.specialBound k
    omega
  have := D.threeBound h
  have := D.threeBound k
  have := D.fourBound i
  omega

lemma centralCost (i : ℕ) :
    D.count i 4 + D.count (i+1) 3 + D.count (i+1) 4 ≤ 18 + 6 * D.tax (i+1+1) := by
  by_cases h : D.special (i+1)
  · have z : D.count i 4 = 0 := by
      by_contra ne
      exact (D.consecutive ne).1 (D.leftZero h)
    have z' : D.count (i+1) 4 = 0 := by
      by_contra ne
      exact (D.consecutive ne).2 (D.rightZero h)
    have := D.specialBound h
    omega
  have := D.threeBound h
  have := D.fourBound i
  have := D.fourBound (i+1)
  omega

-- Count all weakly decreasing chains including empty and full cuts.
def total : ℕ → ℕ → B → ℕ
  | _, 0, _ => 1
  | i, n+1, s => ∑ t ∈ (D.F i).part s, total (i+1) n t

lemma total_zero (i : ℕ) (s : B) : D.total i 0 s = 1 := by rw [total]
lemma total_step (i n : ℕ) (s : B) :
    D.total i (n+1) s = ∑ t ∈ (D.F i).part s, D.total (i+1) n t := by rw [total]

lemma total_nil (i n : ℕ) : D.total i n ∅ = 1 := by
  induction n generalizing i with
  | zero => rw [D.total_zero]
  | succ n ih =>
    have e : (D.F i).part ∅ = {∅} := by
      ext t
      simp only [Family.mt, mem_singleton, subset_empty]
      exact ⟨And.right, fun h => ⟨h ▸ (D.F i).nil, h⟩⟩
    rw [D.total_step,e,sum_singleton,ih]

lemma total_split (i n : ℕ) (s : B) :
    D.total i (n+1) s =
      (if s = univ then D.total (i+1) n univ else 0) +
        (1 + ∑ t ∈ (D.F i).down s, D.total (i+1) n t) := by
  rw [D.total_step,part,(D.F i).isolate,filter_insert,if_pos (empty_subset _),
    filter_insert]
  have z : (∅ : B) ≠ univ := by intro he; have := congrArg Finset.card he; simp at this
  have e : (univ : B) ⊆ s ↔ s = univ :=
    ⟨fun h => Subset.antisymm (subset_univ _) h, fun h => h ▸ Subset.rfl⟩
  by_cases he : s = univ
  · rw [if_pos (e.mpr he), if_pos he, sum_insert (by simp [z,mp]),
      sum_insert (by simp [mp]),D.total_nil]
    unfold down
    omega
  · rw [if_neg (fun hh => he (e.mp hh)), if_neg he, sum_insert (by simp [mp]),D.total_nil,zero_add]
    rfl

lemma total_tail (i n : ℕ) (s : B) (h : s ≠ univ) :
    D.total i n s = ∑ j ∈ range (n+1), D.path i j s := by
  induction n generalizing i s with
  | zero => simp [total,path]
  | succ n ih =>
    rw [D.total_split, if_neg h, zero_add, sum_range_succ', add_comm]
    simp only [path_succ, show D.path i 0 s = 1 by rw [path]]
    rw [sum_comm]
    exact congrArg (· + 1) (sum_congr rfl fun t ht =>
      ih (i+1) t (mp.mp (md.mp ht).1).2.2)

lemma total_full (i n : ℕ) :
    D.total i (n+1) univ = D.total (i+1) n univ + ∑ j ∈ range (n+2), D.count i j := by
  rw [D.total_split, if_pos rfl, sum_range_succ']
  congr 1
  rw [add_comm]
  simp only [count, path_succ, show D.path i 0 univ = 1 by rw [path]]
  rw [sum_comm]
  exact congrArg (· + 1) (sum_congr rfl fun t ht =>
    D.total_tail (i+1) n t (mp.mp (md.mp ht).1).2.2)

lemma count_zero (i : ℕ) : D.count i 0 = 1 := by simp [count,path]

set_option maxHeartbeats 1400000 in
lemma totalBound : D.total 0 7 univ ≤ 268 := by
  have h₀ := D.oneBound 0
  have h₁ := D.oneBound 1
  have h₂ := D.oneBound 2
  have h₃ := D.oneBound 3
  have h₄ := D.oneBound 4
  have h₅ := D.oneBound 5
  have h₆ := D.oneBound 6
  have g₀ := D.twoBound 0
  have g₁ := D.twoBound 1
  have g₂ := D.twoBound 2
  have g₃ := D.twoBound 3
  have g₄ := D.twoBound 4
  have g₅ := D.twoBound 5
  have p := D.pairCost 0
  have r := D.centralCost 1
  have q₀ := D.pairCost 3
  have f₀ := D.fiveBound 0
  have f₁ := D.fiveBound 1
  have f₂ := D.fiveBound 2
  have z₀ := D.longZero 0 6 (by decide) (by decide)
  have z₁ := D.longZero 1 6 (by decide) (by decide)
  have z₂ := D.longZero 0 7 (by decide) (by decide)
  simp only [total_full,total_zero,sum_range_succ,range_zero,sum_empty,count_zero,Nat.reduceAdd] at *
  omega

-- Bound a finite collection by branching on the next cut. The
-- separation hypothesis is restricted at each step to a single fiber.
lemma chainBound {α : Type} (cuts : α → ℕ → B) (decr : ∀ a j, cuts a (j+1) ⊆ cuts a j)
    (i n : ℕ) (s : B) (S : Finset α) (sub : ∀ a ∈ S, cuts a i ⊆ s)
    (validCuts : ∀ a ∈ S, ∀ j, i ≤ j → j < i+n → cuts a j ∈ (D.F j).v)
    (separate : ∀ a ∈ S, ∀ b ∈ S, (∀ j, i ≤ j → j < i+n → cuts a j = cuts b j) → a = b) :
    #S ≤ D.total i n s := by
  induction n generalizing i s S with
  | zero =>
    rw [D.total_zero]
    exact card_le_one.mpr fun a ha b hb => separate a ha b hb (by intro j h k; omega)
  | succ n ih =>
    have maps : ∀ a ∈ S, cuts a i ∈ (D.F i).part s :=
      fun a ha => Family.mt.mpr ⟨validCuts a ha i le_rfl (by omega), sub a ha⟩
    have eq := sum_fiberwise_of_maps_to (g := fun a => cuts a i) maps (fun _ => (1 : ℕ))
    simp only [sum_const, smul_eq_mul, mul_one] at eq
    rw [← eq, D.total_step]
    apply sum_le_sum
    intro t ht
    apply ih
    · intro a ha
      exact (mem_filter.mp ha).2 ▸ decr a i
    · intro a ha j hj lo
      exact validCuts a (mem_filter.mp ha).1 j (by omega) (by omega)
    · intro a ha b hb he
      obtain ⟨ha,ea⟩ := mem_filter.mp ha
      obtain ⟨hb,eb⟩ := mem_filter.mp hb
      apply separate a ha b hb
      intro j hj lo
      by_cases e : j = i
      · rw [e,ea,eb]
      · exact he j (by omega) (by omega)

end Table

def rank (j : ℕ) : X := ⟨j % 8, Nat.mod_lt _ (by decide)⟩

def board (I : Instance 8) (hl : IsLatin I) : Table where
  p := fun j x => (I.1 x).symm (rank j)
  inj := by
    intro j x y h
    change (I.1 x).symm (rank j) = (I.1 y).symm (rank j) at h
    let w := (I.1 x).symm (rank j)
    have hx : I.1 x w = rank j := (I.1 x).apply_symm_apply _
    have hy : I.1 y w = rank j := by
      change I.1 y ((I.1 x).symm (rank j)) = rank j
      rw [h]
      exact (I.1 y).apply_symm_apply _
    apply (I.2 w).injective
    apply Fin.ext
    have h₁ := hl x w
    have h₂ := hl y w
    rw [hx] at h₁
    rw [hy] at h₂
    omega
  fresh := by
    intro i x a b ha hb h
    have e := congrArg Fin.val ((I.1 x).symm.injective h)
    change (i+a)%8 = (i+b)%8 at e
    omega

variable {I : Instance 8}

abbrev Match (I : Instance 8) := {μ : Equiv.Perm X // IsStable I μ}

def cuts (a : Match I) (j : ℕ) : B := univ.filter (fun x => j < (I.1 x (a.val x)).val)

lemma decreasing (a : Match I) (j : ℕ) : cuts a (j+1) ⊆ cuts a j := by
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _, lt_trans (Nat.lt_succ_self j) (mem_filter.mp hx).2⟩

lemma validCuts (hl : IsLatin I) (a : Match I) (j : ℕ) (h : j < 7) :
    cuts a j ∈ ((board I hl).F j).v := by
  have e := stable_chain hl a.property (rank j) (rank (j+1))
    (by unfold rank; simp only; omega)
  have he : cuts a j = univ.filter (fun x => rank (j+1) ≤ I.1 x (a.val x)) := by
    ext x
    simp only [cuts,mem_filter,mem_univ,true_and,Fin.le_def,rank, Nat.mod_eq_of_lt (show j+1 < 8 by omega)]
    omega
  rw [he]
  exact mem_filter.mpr ⟨mem_univ _,e⟩

lemma cutsInj (a b : Match I) (h : ∀ j, 0 ≤ j → j < 0+7 → cuts a j = cuts b j) : a = b := by
  apply Subtype.ext
  apply Equiv.ext
  intro x
  apply (I.1 x).injective
  apply Fin.ext
  have same (j : ℕ) (hj : j < 7) :
      j < (I.1 x (a.val x)).val ↔ j < (I.1 x (b.val x)).val := by
    simpa [cuts] using Finset.ext_iff.mp (h j (Nat.zero_le j) hj) x
  by_contra ne
  rcases lt_or_gt_of_ne ne with l | l
  · have := same (I.1 x (a.val x)).val (by omega)
    omega
  · have := same (I.1 x (b.val x)).val (by omega)
    omega

end LatinEight

open LatinEight OMA.S_oeis_a351413

theorem OMA.solution : OMA.R_oeis_a351413_R1.H2 := by
  classical
  intro I hl
  change Nat.card (Match I) ≤ 268
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
  apply le_trans _ (board I hl).totalBound
  refine (board I hl).chainBound cuts decreasing 0 7 _ _
    (fun _ _ => Finset.subset_univ _) ?_ ?_
  · intro a _ j _ hj
    exact validCuts hl a j hj
  · intro a _ b _ he
    exact cutsInj a b he
