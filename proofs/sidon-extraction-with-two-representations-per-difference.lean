import OMAStatements.S_sidon_extraction_with_two_representations_per_difference

open Finset
open OMA.S_sidon_extraction_with_two_representations_per_difference

namespace SidonExtraction

-- 把非平凡的等和分成三项等差数列和四个互异元素两类。
private def centers (A : Finset ℤ) (x : ℤ) : Finset ℤ :=
  A.filter fun y => x < y ∧ 2 * y - x ∈ A

private def triples (A : Finset ℤ) : Finset (ℤ × ℤ) :=
  (A ×ˢ A).filter fun p => p.2 ∈ centers A p.1

private def quads (A : Finset ℤ) : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
  ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter fun p =>
    p.1.1 < p.1.2 ∧ p.1.2 < p.2.1 ∧ p.2.1 < p.2.2 ∧
      p.1.1 + p.2.2 = p.1.2 + p.2.1

private def three (p : ℤ × ℤ) : Finset ℤ := {p.1, p.2, 2 * p.2 - p.1}

private def four (p : (ℤ × ℤ) × (ℤ × ℤ)) : Finset ℤ :=
  {p.1.1, p.1.2, p.2.1, p.2.2}

private lemma quad_bound {A : Finset ℤ} (h : AtMostTwo A) :
    (quads A).card ≤ 2 * A.card ^ 2 := by
  have hm : Set.MapsTo (fun p : (ℤ × ℤ) × (ℤ × ℤ) => p.1)
      (quads A : Set ((ℤ × ℤ) × (ℤ × ℤ))) (↑(A ×ˢ A : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) :=
    by
      intro p hp
      change p ∈ quads A at hp
      exact (mem_product.mp (mem_filter.mp hp).1).1
  rw [card_eq_sum_card_fiberwise hm]
  calc
    _ ≤ ∑ _p ∈ A ×ˢ A, 2 := by
      refine sum_le_sum ?_
      rintro ⟨a,b⟩ _
      by_cases hab : a < b
      · refine le_trans ?_ (h (b - a) (by omega))
        apply card_le_card_of_injOn (fun p => (p.2.2, p.2.1))
        · rintro ⟨⟨u,v⟩,c,d⟩ hp
          simp only [Finset.mem_coe, mem_filter, quads, mem_product, Prod.mk.injEq] at hp ⊢
          exact ⟨⟨hp.1.1.2.2, hp.1.1.2.1⟩, by omega⟩
        · rintro ⟨p,c,d⟩ hp ⟨q,e,f⟩ hq he
          have h₁ : p = (a,b) := (mem_filter.mp hp).2
          have h₂ : q = (a,b) := (mem_filter.mp hq).2
          simp only [Prod.mk.injEq] at he
          exact Prod.ext (h₁.trans h₂.symm) (Prod.ext he.2 he.1)
      · rw [show ((quads A).filter fun p => p.1 = (a,b)) = ∅ by
              apply eq_empty_iff_forall_notMem.mpr
              rintro ⟨⟨u,v⟩,c,d⟩ hp
              simp only [quads, mem_filter, Prod.mk.injEq] at hp
              omega]
        simp
    _ = _ := by simp [sq, mul_comm]

private lemma triple_count (A : Finset ℤ) :
    (triples A).card = ∑ x ∈ A, (centers A x).card := by
  have hm : Set.MapsTo (fun p : ℤ × ℤ => p.1) (triples A : Set (ℤ × ℤ)) (A : Set ℤ) :=
    by
      intro p hp
      change p ∈ triples A at hp
      exact (mem_product.mp (mem_filter.mp hp).1).1
  rw [card_eq_sum_card_fiberwise hm]
  refine sum_congr rfl fun x hx => ?_
  exact card_bij (fun p _ => p.2)
    (fun p hp => by
      obtain ⟨hp,he⟩ := mem_filter.mp hp
      rw [← he]
      exact (mem_filter.mp hp).2)
    (fun p hp q hq he =>
      Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) he)
    (fun y hy => ⟨(x,y), mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_product.mpr ⟨hx,(mem_filter.mp hy).1⟩,hy⟩,rfl⟩,rfl⟩)

-- 两个不同的中点若共用左端点 x，右端点的差就等于中点之差的两倍。
private lemma shared_bound {A : Finset ℤ} (h : AtMostTwo A) (a b : ℤ) (hab : a < b) :
    (A.filter fun x => a ∈ centers A x ∧ b ∈ centers A x).card ≤ 2 := by
  refine le_trans ?_ (h (2 * (b - a)) (by omega))
  apply card_le_card_of_injOn (fun x => (2 * b - x, 2 * a - x))
  · intro x hx
    simp only [Finset.mem_coe, mem_filter, centers, mem_product] at hx ⊢
    exact ⟨⟨hx.2.2.2.2, hx.2.1.2.2⟩, by omega⟩
  · intro x _ y _ he
    have := congrArg Prod.fst he
    dsimp at this
    omega

private lemma second_moment {A : Finset ℤ} (h : AtMostTwo A) :
    (∑ x ∈ A, (centers A x).card ^ 2) ≤ 3 * A.card ^ 2 := by
  calc
    _ = ∑ x ∈ A, ∑ p ∈ A ×ˢ A,
        if p ∈ (centers A x ×ˢ centers A x) then 1 else 0 := by
      refine sum_congr rfl fun x _ => ?_
      have hs : centers A x ⊆ A := filter_subset _ _
      rw [sq, ← card_product]
      exact card_eq_sum_ite (product_subset_product hs hs)
    _ = ∑ a ∈ A, ∑ b ∈ A, (A.filter fun x =>
        a ∈ centers A x ∧ b ∈ centers A x).card := by
      rw [sum_comm, sum_product]
      simp only [mem_product, sum_boole, Nat.cast_id]
    _ ≤ ∑ a ∈ A, ∑ b ∈ A, (2 + if a = b then A.card else 0) := by
      refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
      rcases lt_trichotomy a b with hab | hab | hab
      · exact (shared_bound h a b hab).trans (Nat.le_add_right _ _)
      · rw [if_pos hab]
        exact (card_filter_le _ _).trans (Nat.le_add_left _ _)
      · refine le_trans ?_ (Nat.le_add_right _ _)
        simpa only [and_comm] using shared_bound h b a hab
    _ = _ := by
      simp only [sum_add_distrib, sum_const, smul_eq_mul, sum_ite_eq]
      rw [sum_congr rfl (g := fun _ => A.card) (by intro a ha; simp [ha])]
      rw [sum_const, smul_eq_mul]
      ring

-- 用二次矩同时控制所有三项冲突的加权贡献。
private lemma triple_bound {A : Finset ℤ} (h : AtMostTwo A) (q : ℕ) :
    2 * q * (triples A).card ≤ 3 * A.card ^ 2 + A.card * q ^ 2 := by
  rw [triple_count, mul_sum]
  calc
    _ ≤ ∑ x ∈ A, ((centers A x).card ^ 2 + q ^ 2) := by
      refine sum_le_sum fun x _ => ?_
      rw [add_comm]
      exact two_mul_le_add_sq _ _
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, smul_eq_mul]
      exact Nat.add_le_add_right (second_moment h) _

private lemma budget {A : Finset ℤ} (h : AtMostTwo A) {q : ℕ}
    (hq : 3 ≤ q) (hn : 11 * A.card ≤ q ^ 3) :
    2 * (q * (triples A).card + (quads A).card) ≤ A.card * q ^ 3 := by
  have hq' : 3 * q ^ 2 ≤ q ^ 3 := by nlinarith [Nat.mul_le_mul_right (q ^ 2) hq]
  have h₁ := triple_bound h q
  have h₂ := quad_bound h
  have h₃ := Nat.mul_le_mul_left A.card hn
  have h₄ := Nat.mul_le_mul_left A.card hq'
  linarith

-- 对每个删除集 D 赋权 (q-1)^|D|，固定的 r 个元素同时保留的比例为 1/q^r。
private def active {α : Type} (E : Finset α) (pts : α → Finset ℤ)
    (U : Finset ℤ) : Finset α := E.filter fun e => pts e ⊆ U

private lemma total_weight (A : Finset ℤ) {q : ℕ} (hq : 3 ≤ q) :
    (∑ D ∈ A.powerset, (q - 1) ^ D.card) = q ^ A.card := by
  simpa only [prod_const, Nat.sub_add_cancel (show 1 ≤ q by omega)] using
    (prod_add_one (s := A) (f := fun _ => q - 1)).symm

private lemma weighted_count {α : Type} (A : Finset ℤ) (E : Finset α)
    (pts : α → Finset ℤ) (r : ℕ) {q : ℕ} (hq : 3 ≤ q)
    (he : ∀ e ∈ E, pts e ⊆ A ∧ (pts e).card = r) :
    (∑ D ∈ A.powerset, (q - 1) ^ D.card * (active E pts (A \ D)).card) * q ^ r =
      E.card * q ^ A.card := by
  have count (U : Finset ℤ) (w : ℕ) :
      w * (active E pts U).card = ∑ e ∈ E, if pts e ⊆ U then w else 0 := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
    rfl
  simp_rw [count]
  rw [sum_comm, sum_mul]
  apply sum_const_nat
  intro e he'
  obtain ⟨hs,hc⟩ := he e he'
  have hf : (A.powerset.filter fun D => pts e ⊆ A \ D) = (A \ pts e).powerset := by
    ext D
    simp only [mem_filter, mem_powerset, subset_sdiff, hs, true_and, disjoint_comm]
  rw [← sum_filter, hf, total_weight _ hq, ← pow_add, ← hc, card_sdiff_add_card_eq_card hs]

private lemma three_spec (A : Finset ℤ) (p : ℤ × ℤ) (hp : p ∈ triples A) :
    three p ⊆ A ∧ (three p).card = 3 := by
  rcases p with ⟨x,y⟩
  simp only [triples, mem_filter, mem_product, centers] at hp
  have h₁ : x ≠ y := by omega
  have h₂ : x ≠ 2 * y - x := by omega
  have h₃ : y ≠ 2 * y - x := by omega
  simp [three, insert_subset_iff, singleton_subset_iff, hp.1.1, hp.1.2, hp.2.2.2, h₁, h₂, h₃]

private lemma four_spec (A : Finset ℤ) (p : (ℤ × ℤ) × (ℤ × ℤ)) (hp : p ∈ quads A) :
    four p ⊆ A ∧ (four p).card = 4 := by
  rcases p with ⟨⟨a,b⟩,c,d⟩
  simp only [quads, mem_filter, mem_product] at hp
  obtain ⟨⟨⟨ha,hb⟩,hc,hd⟩,hab,hbc,hcd,_⟩ := hp
  simp [four, insert_subset_iff, singleton_subset_iff, ha, hb, hc, hd, hab.ne, hbc.ne, hcd.ne, (hab.trans hbc).ne,
    (hbc.trans hcd).ne, (hab.trans (hbc.trans hcd)).ne]

private lemma sampling_parameter (n : ℕ) (hn : 0 < n) :
    ∃ q : ℕ, 3 ≤ q ∧ 11 * n ≤ q ^ 3 ∧ q ^ 3 ≤ 27 * n := by
  have hex : ∃ q : ℕ, 11 * n ≤ q ^ 3 :=
    ⟨11 * n, Nat.le_self_pow (by decide) _⟩
  let q := Nat.find hex
  have hq : 11 * n ≤ q ^ 3 := Nat.find_spec hex
  have h₃ : 3 ≤ q := by
    by_contra! hc
    have := Nat.pow_le_pow_left (show q ≤ 2 by omega) 3
    omega
  refine ⟨q,h₃,hq,?_⟩
  by_cases he : q = 3
  · rw [he]
    omega
  have hm : ¬ 11 * n ≤ (q - 1) ^ 3 := Nat.find_min hex (show q - 1 < q by omega)
  have hl := Nat.pow_le_pow_left (show 3 * q ≤ 4 * (q - 1) by omega) 3
  rw [mul_pow, mul_pow] at hl
  norm_num at hl
  omega

private lemma average_arithmetic (n t f q w s u v : ℕ) (hq : 3 ≤ q)
    (hb : 2 * (q * t + f) ≤ n * q ^ 3)
    (hs : s * q ^ 1 = n * w) (ht : u * q ^ 3 = t * w) (hf : v * q ^ 4 = f * w) :
    n * w + (u + v) * (2 * q) ≤ s * (2 * q) := by
  have cost : (u + v) * (2 * q) ≤ n * w := by
    refine Nat.le_of_mul_le_mul_right ?_ (show 0 < q ^ 3 by positivity)
    calc
      _ = 2 * (q * (u * q ^ 3) + v * q ^ 4) := by ring
      _ = 2 * (q * t + f) * w := by rw [ht, hf]; ring
      _ ≤ n * q ^ 3 * w := Nat.mul_le_mul_right _ hb
      _ = _ := by ring
  rw [pow_one] at hs
  linarith

private lemma sample {A : Finset ℤ} (h : AtMostTwo A) {q : ℕ}
    (hq : 3 ≤ q) (hn : 11 * A.card ≤ q ^ 3) :
    ∃ U : Finset ℤ, U ⊆ A ∧
      A.card + ((active (triples A) three U).card + (active (quads A) four U).card) *
        (2 * q) ≤ U.card * (2 * q) := by
  let w := fun D : Finset ℤ => (q - 1) ^ D.card
  let t := fun D : Finset ℤ => (active (triples A) three (A \ D)).card
  let f := fun D : Finset ℤ => (active (quads A) four (A \ D)).card
  have hs := weighted_count A A (fun x => {x}) 1 hq (by
    intro x hx
    exact ⟨singleton_subset_iff.mpr hx,card_singleton x⟩)
  have single (D : Finset ℤ) : active A (fun x => {x}) (A \ D) = A \ D := by
    ext x
    simp [active, singleton_subset_iff]
  simp_rw [single] at hs
  have ht := weighted_count A (triples A) three 3 hq (three_spec A)
  have hf := weighted_count A (quads A) four 4 hq (four_spec A)
  have havg :
      (∑ D ∈ A.powerset, w D * (A.card + (t D + f D) * (2 * q))) ≤
       ∑ D ∈ A.powerset, w D * ((A \ D).card * (2 * q)) := by
    simp only [mul_add, ← mul_assoc, sum_add_distrib, ← sum_mul]
    rw [mul_comm _ A.card, show (∑ D ∈ A.powerset, w D) = q ^ A.card from total_weight A hq]
    rw [mul_assoc _ 2 q, mul_assoc _ 2 q]
    exact average_arithmetic _ _ _ _ _ _ _ _ hq (budget h hq hn) hs ht hf
  obtain ⟨D,_,hD⟩ := exists_le_of_sum_le (powerset_nonempty A) havg
  exact ⟨A \ D, sdiff_subset, Nat.le_of_mul_le_mul_left hD
    (pow_pos (show 0 < q - 1 by omega) _)⟩

-- 每个仍然存在的冲突都标记它的最小元素。多个冲突可以共用一次删除。
private def marked (A U : Finset ℤ) : Finset ℤ :=
  ((active (triples A) three U).image Prod.fst) ∪
    ((active (quads A) four U).image fun p => p.1.1)

private lemma mark_min {A U : Finset ℤ} (hu : U ⊆ A) {a b c d : ℤ}
    (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U) (hd : d ∈ U)
    (hac : a < c) (hcd : c ≤ d) (he : a + b = c + d) : a ∈ marked A U := by
  rcases hcd.eq_or_lt with h | h
  · subst d
    have hb' : 2 * c - a = b := by omega
    apply mem_union_left
    refine mem_image.mpr ⟨(a,c), ?_, rfl⟩
    simp only [active, mem_filter, triples, mem_product, centers, three,
      insert_subset_iff, singleton_subset_iff, hb']
    exact ⟨⟨⟨hu ha,hu hc⟩,hu hc,hac,hu hb⟩,ha,hc,hb⟩
  · apply mem_union_right
    refine mem_image.mpr ⟨((a,c),d,b), ?_, rfl⟩
    simp only [active, mem_filter, quads, mem_product, four,
      insert_subset_iff, singleton_subset_iff]
    exact ⟨⟨⟨⟨hu ha,hu hc⟩,hu hd,hu hb⟩,hac,h,by omega,he⟩,ha,hc,hd,hb⟩

private lemma clean {A U : Finset ℤ} (hu : U ⊆ A) : IsSidon (U \ marked A U) := by
  intro a ha b hb c hc d hd hab hcd he
  obtain ⟨ha,ha'⟩ := mem_sdiff.mp ha
  obtain ⟨hc,hc'⟩ := mem_sdiff.mp hc
  have hb' := (mem_sdiff.mp hb).1
  have hd' := (mem_sdiff.mp hd).1
  rcases lt_trichotomy a c with h | h | h
  · exact (ha' (mark_min hu ha hb' hc hd' h hcd he)).elim
  · exact ⟨h, by omega⟩
  · exact (hc' (mark_min hu hc hd' ha hb' h hab he.symm)).elim

private lemma extract {A : Finset ℤ} (h : AtMostTwo A) {q : ℕ}
    (hq : 3 ≤ q) (hn : 11 * A.card ≤ q ^ 3) :
    ∃ S : Finset ℤ, S ⊆ A ∧ IsSidon S ∧ A.card ≤ S.card * (2 * q) := by
  obtain ⟨U, hu, hsize⟩ := sample h hq hn
  refine ⟨U \ marked A U, sdiff_subset.trans hu, clean hu, ?_⟩
  have hm : (marked A U).card ≤ (active (triples A) three U).card +
      (active (quads A) four U).card :=
    (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  have hc : U.card ≤ (U \ marked A U).card +
      ((active (triples A) three U).card + (active (quads A) four U).card) :=
    card_le_card_sdiff_add_card.trans (Nat.add_le_add_left hm _)
  have hh := hsize.trans (Nat.mul_le_mul_right (2 * q) hc)
  rw [add_mul (U \ marked A U).card] at hh
  exact Nat.le_of_add_le_add_right hh

end SidonExtraction

open SidonExtraction

theorem OMA.solution : type_of% @OMA.S_sidon_extraction_with_two_representations_per_difference.main := by
  intro A h
  by_cases hz : A.card = 0
  · exact ⟨∅, empty_subset _, by simp [IsSidon], by simp [hz]⟩
  have hpos := Nat.pos_of_ne_zero hz
  obtain ⟨q,hq,hl,hr⟩ := sampling_parameter A.card hpos
  obtain ⟨S,hs,hsid,hsize⟩ := extract h hq hl
  refine ⟨S,hs,hsid,Nat.le_of_mul_le_mul_right ?_ hpos⟩
  calc
    _ = A.card ^ 3 := by ring
    _ ≤ (S.card * (2 * q)) ^ 3 := Nat.pow_le_pow_left hsize 3
    _ = (8 * S.card ^ 3) * q ^ 3 := by ring
    _ ≤ (8 * S.card ^ 3) * (27 * A.card) := Nat.mul_le_mul_left _ hr
    _ = _ := by ring
