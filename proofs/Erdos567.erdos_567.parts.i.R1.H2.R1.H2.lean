import OMAReductions.R_Erdos567_erdos_567_parts_i_R1_H2_R1

/-! Extracting a sparse set by optimizing a penalized vertex count. -/

open SimpleGraph Finset
open scoped Classical

namespace SparseCube

variable {N : ℕ} (C : SimpleGraph (Fin N))

private lemma selectSet (t b : ℕ) :
    ∃ S : Finset (Fin N), (∀ x ∈ S, t * (S.filter (C.Adj x)).card ≤ b) ∧
      ∀ x ∉ S, b ≤ t * (S.filter (C.Adj x)).card := by
  let e := fun S : Finset (Fin N) => ∑ y ∈ S, (S.filter (C.Adj y)).card
  have step (S : Finset (Fin N)) (x : Fin N) (hx : x ∉ S) :
      e (insert x S) = e S + 2 * (S.filter (C.Adj x)).card := by
    unfold e
    rw [sum_insert hx, filter_insert, if_neg (C.loopless.irrefl x)]
    have aux (y : Fin N) : ((insert x S).filter (C.Adj y)).card =
        (S.filter (C.Adj y)).card + if C.Adj x y then 1 else 0 := by
      rw [filter_insert]
      by_cases h : C.Adj y x
      · rw [if_pos h, if_pos h.symm, card_insert_of_notMem (fun h => hx (mem_filter.mp h).1)]
      · rw [if_neg h, if_neg (fun a => h (SimpleGraph.Adj.symm a)), add_zero]
    simp_rw [aux]
    rw [sum_add_distrib, ← card_filter]
    rw [two_mul]
    ac_rfl
  let score := fun S : Finset (Fin N) => (↑(2 * b * S.card) : ℤ) - ↑(t * e S)
  obtain ⟨S, _, h⟩ := exists_max_image univ score univ_nonempty
  have cmp (A : Finset (Fin N)) (x : Fin N) (hx : x ∉ A) :
      score (insert x A) = score A + 2 * (b : ℤ) - 2 * ↑(t * (A.filter (C.Adj x)).card) := by
    unfold score
    rw [step A x hx, card_insert_of_notMem hx]
    push_cast
    ring
  refine ⟨S, ?_, ?_⟩
  · intro x hx
    have h' := cmp (S.erase x) x (notMem_erase _ _)
    have he : (S.erase x).filter (C.Adj x) = S.filter (C.Adj x) := by
      ext y
      simp only [mem_filter, mem_erase]
      exact ⟨fun a => ⟨a.1.2, a.2⟩, fun a => ⟨⟨a.2.ne.symm, a.1⟩, a.2⟩⟩
    rw [insert_erase hx, he] at h'
    have := h (S.erase x) (mem_univ _)
    omega
  · intro x hx
    have := h (insert x S) (mem_univ _)
    rw [cmp S x hx] at this
    omega

private lemma count (S T : Finset (Fin N))
    (bound : ∀ A : Finset (Fin N), A.card = 4 →
      (T.filter fun x => ∀ y ∈ A, C.Adj x y).card ≤ 3) :
    ∑ x ∈ T, (S.filter (C.Adj x)).card.choose 4 ≤ S.card ^ 4 * 3 := by
  let r := fun (x : Fin N) (A : Finset (Fin N)) => ∀ y ∈ A, C.Adj x y
  have eq (x : Fin N) : bipartiteAbove r (S.powersetCard 4) x =
      (S.filter (C.Adj x)).powersetCard 4 := by
    ext A
    simp only [bipartiteAbove, mem_filter, mem_powersetCard, r, subset_iff]
    grind
  calc
    _ = ∑ x ∈ T, (bipartiteAbove r (S.powersetCard 4) x).card := by
      simp_rw [eq, card_powersetCard]
    _ = _ := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r
    _ ≤ ∑ _A ∈ S.powersetCard 4, 3 :=
      sum_le_sum fun A h => bound A (mem_powersetCard.mp h).2
    _ ≤ _ := by simpa [card_powersetCard] using Nat.mul_le_mul_right 3 (Nat.choose_le_pow S.card 4)

private lemma lower (m t d : ℕ) (ht : t ^ 4 ≤ m) (hm : 0 < m)
    (hd : 4 ≤ d) (h : m ≤ t * d) :
    m ^ 3 ≤ 6144 * d.choose 4 := by
  apply le_of_mul_le_mul_left _ hm
  have ha := Nat.pow_sub_le_descFactorial d 4
  rw [Nat.descFactorial_eq_factorial_mul_choose] at ha
  calc
    m * m ^ 3 = m ^ 4 := by ring
    _ ≤ (t * (4 * (d + 1 - 4))) ^ 4 :=
      Nat.pow_le_pow_left (h.trans (Nat.mul_le_mul_left _ (by omega))) _
    _ = t ^ 4 * (4 ^ 4 * (d + 1 - 4) ^ 4) := by ring
    _ ≤ m * (4 ^ 4 * (Nat.factorial 4 * d.choose 4)) :=
      Nat.mul_le_mul ht (Nat.mul_le_mul_left _ ha)
    _ = _ := by rw [show Nat.factorial 4 = 24 by decide]; ring

private lemma four (S : Finset (Fin N)) (h : 4 ≤ S.card) :
    ∃ f : Bool × Bool → Fin N, Function.Injective f ∧ ∀ i, f i ∈ S := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (α := Bool × Bool) (β := ↥S) (by simpa using h)
  exact ⟨fun i => f i, Subtype.val_injective.comp f.injective, fun i => (f i).property⟩

end SparseCube

open SparseCube

theorem OMA.solution : OMA.R_Erdos567_erdos_567_parts_i_R1_H2_R1.H2 := by
  intro L
  let A := 5 * (L + 4)
  let k := A + 6144 * A ^ 4 * 3 + 1
  refine ⟨k, by unfold k; omega, ?_⟩
  intro m C hc
  by_cases hm : m = 0
  · exact ⟨∅, ⟨by simp [hm], by simp⟩, by simp [hm]⟩
  let t := m.sqrt.sqrt
  have ht : t ^ 4 ≤ m := by
    calc
      t ^ 4 = (t * t) * (t * t) := by ring
      _ ≤ m.sqrt * m.sqrt := Nat.mul_le_mul (Nat.sqrt_le _) (Nat.sqrt_le _)
      _ ≤ m := Nat.sqrt_le _
  let b := max m (4 * t)
  obtain ⟨S, hin, hout⟩ := selectSet C t b
  let T := univ \ S
  have bound (B : Finset (Fin (k * m))) (hb : B.card = 4) :
      (T.filter fun x => ∀ y ∈ B, C.Adj x y).card ≤ 3 := by
    by_contra! h
    obtain ⟨f, hf, hF⟩ := four B hb.ge
    obtain ⟨g, hg, hG⟩ := four _ h
    have edge (i j : Bool × Bool) : C.Adj (g i) (f j) :=
      (mem_filter.mp (hG i)).2 _ (hF j)
    let u := fun (p : Bool) (i : Bool × Bool) => if p then g i else f i
    have cross (p : Bool) (i j : Bool × Bool) : C.Adj (u p i) (u (!p) j) := by
      cases p
      · exact (edge j i).symm
      · exact edge i j
    have inj (p q : Bool) (i j : Bool × Bool) (e : u p i = u q j) :
        p = q ∧ i = j := by
      cases p <;> cases q
      · exact ⟨rfl, hf e⟩
      · exact ((edge j i).ne e.symm).elim
      · exact ((edge i j).ne e).elim
      · exact ⟨rfl, hg e⟩
    apply hc
    refine ⟨fun a b c => u (a ^^ b ^^ c) (b,c), ?_, ?_⟩
    · rintro ⟨a,b,c⟩ ⟨d,e,l⟩ he
      obtain ⟨hp, hi⟩ := inj (a ^^ b ^^ c) (d ^^ e ^^ l) (b,c) (e,l) he
      have heq : b = e ∧ c = l := Prod.mk.inj hi
      obtain ⟨rfl,rfl⟩ := heq
      have : a = d := by revert hp; cases a <;> cases d <;> cases b <;> cases c <;> decide
      rw [this]
    · intro a b c
      cases a <;> cases b <;> cases c <;>
        exact ⟨cross _ _ _, cross _ _ _, cross _ _ _⟩
  have tp : 0 < t := Nat.sqrt_pos.mpr (Nat.sqrt_pos.mpr (Nat.pos_of_ne_zero hm))
  have size : A * m ≤ S.card := by
    by_contra! hs
    have htcard : T.card = k * m - S.card := by simp [T, card_sdiff_of_subset]
    have hsum := count C S T bound
    have upper : T.card * m ^ 3 ≤ 6144 * ((A * m) ^ 4 * 3) := by
      calc
        _ = ∑ _x ∈ T, m ^ 3 := by simp
        _ ≤ ∑ x ∈ T, 6144 * (S.filter (C.Adj x)).card.choose 4 := by
          apply sum_le_sum
          intro x hx
          have hu := hout x (mem_sdiff.mp hx).2
          apply lower m t _ ht (Nat.pos_of_ne_zero hm)
          · apply le_of_mul_le_mul_left _ tp
            rw [mul_comm t 4]
            exact (le_max_right _ _).trans hu
          · exact (le_max_left _ _).trans hu
        _ ≤ _ := by
          rw [← mul_sum]
          exact Nat.mul_le_mul_left _ (hsum.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hs.le _)))
    have small : T.card ≤ 6144 * A ^ 4 * 3 * m := by
      apply le_of_mul_le_mul_right _ (show 0 < m ^ 3 by positivity)
      exact upper.trans_eq (by ring)
    have hk : k * m = A * m + 6144 * A ^ 4 * 3 * m + m := by unfold k; ring
    omega
  unfold A at size
  rw [mul_assoc, add_mul] at size
  by_cases h : 4 * t ≤ m
  · rw [show b = m from max_eq_left h] at hin
    exact ⟨S, ⟨by omega, hin⟩, by omega⟩
  rw [show b = 4 * t from max_eq_right (by omega)] at hin
  let P := S.powerset.filter fun U => ∀ x ∈ U, ∀ y ∈ U, ¬ C.Adj x y
  have empty : ∅ ∈ P := by simp [P]
  obtain ⟨U, hu, hmax⟩ := exists_max_image P Finset.card ⟨_, empty⟩
  obtain ⟨hus, hind⟩ := mem_filter.mp hu
  have sub := mem_powerset.mp hus
  let D := fun x => insert x (S.filter (C.Adj x))
  have cover : S ⊆ U.biUnion D := by
    intro x hx
    by_cases hx' : x ∈ U
    · exact mem_biUnion.mpr ⟨x, hx', mem_insert_self ..⟩
    by_contra hn
    have no (y : Fin (k * m)) (hy : y ∈ U) : ¬ C.Adj y x :=
      fun a => hn (mem_biUnion.mpr ⟨y, hy, mem_insert_of_mem (mem_filter.mpr ⟨hx,a⟩)⟩)
    have hp : insert x U ∈ P := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx sub), ?_⟩
      intro y hy0 z hz0
      rcases mem_insert.mp hy0 with rfl | hy <;> rcases mem_insert.mp hz0 with rfl | hz
      · exact C.loopless.irrefl _
      · exact fun a => no _ hz a.symm
      · exact no _ hy
      · exact hind _ hy _ hz
    have := hmax _ hp
    rw [card_insert_of_notMem hx'] at this
    omega
  have big : S.card ≤ U.card * 5 := by
    calc
      _ ≤ _ := (card_le_card cover).trans card_biUnion_le
      _ ≤ ∑ _x ∈ U, 5 := by
        apply sum_le_sum
        intro x hx
        have hh := hin x (sub hx)
        rw [mul_comm 4 t] at hh
        have hd := le_of_mul_le_mul_left hh tp
        exact (card_insert_le ..).trans (by omega)
      _ = _ := by simp
  refine ⟨U, ⟨by omega, ?_⟩, by omega⟩
  intro x hx
  have he : U.filter (C.Adj x) = ∅ := filter_eq_empty_iff.mpr (hind x hx)
  simp [he]
