import OMAReductions.R_arxiv_2107_05744_R3_H1_R1

-- Reduction arxiv-2107.05744.R3.H1.R1.H1.R2 of step arxiv-2107.05744.R3.H1.R1.H1
-- Credit: @kumagi

/-!
# Reflection multiplicities in a nearly injective projection

Write t(z) for the number of x in S with 2x-z in S. Credit to
@Cameron-Lyons for the empty-column reflection parity observation
(desk note 2986728). Here we combine a version not requiring a normal
form with a global second factorial moment bound. At most four nonvertical
differences are missing, so at least q(q-1)-8 ordered pairs have doubled
difference represented in S-S. On the other hand, two empty columns
contribute at least 2q-16 odd multiplicities in addition to S itself.
Thus if t is everywhere at most three, at least (q-12)/2 centers
have multiplicity three. This gives separate local and global questions
on doubled configurations, with a finite small-prime check left over.
-/

namespace OMA.R_arxiv_2107_05744_R3_H1_R1_H1_R2

open Finset OMA.S_arxiv_2107_05744

/-- Finite verification, primes 11 and 13. -/
def H1 : Prop :=
  ∀ (q : ℕ) [Fact q.Prime], 11 ≤ q → q < 17 →
    ∀ S : Finset (GroupPoints q), S.card = q → IsSidon S →
      ∀ a b : ZMod q, (a ≠ 0 ∨ b ≠ 0) →
        (S.offDiag.filter fun p => a * p.1.1 + b * p.1.2 = a * p.2.1 + b * p.2.2).card ≠ 4

/-- Local input. No four-point subset has a translated double inside S. -/
def H2 : Prop :=
  ∀ (q : ℕ) [Fact q.Prime], 17 ≤ q →
    ∀ S : Finset (GroupPoints q), S.card = q → IsSidon S →
      ∀ a b : ZMod q, (a ≠ 0 ∨ b ≠ 0) →
        (S.offDiag.filter fun p => a * p.1.1 + b * p.1.2 = a * p.2.1 + b * p.2.2).card = 4 →
          ∀ z : GroupPoints q, (S.filter fun x => x + x - z ∈ S).card ≤ 3

/-- Global input. Centers with exactly three representations are sparse. -/
def H3 : Prop :=
  ∀ (q : ℕ) [Fact q.Prime], 17 ≤ q →
    ∀ S : Finset (GroupPoints q), S.card = q → IsSidon S →
      ∀ a b : ZMod q, (a ≠ 0 ∨ b ≠ 0) →
        (S.offDiag.filter fun p => a * p.1.1 + b * p.1.2 = a * p.2.1 + b * p.2.2).card = 4 →
          8 * (univ.filter fun z : GroupPoints q =>
            (S.filter fun x => x + x - z ∈ S).card = 3).card ≤ q

variable {q : ℕ} [Fact q.Prime] {S : Finset (GroupPoints q)}

lemma diff_inj (hs : IsSidon S) :
    Set.InjOn (fun p : GroupPoints q × GroupPoints q => p.1 - p.2) ↑S.offDiag := by
  rintro ⟨x,y⟩ hp ⟨u,v⟩ hr he
  obtain ⟨hx,hy,hxy⟩ := mem_offDiag.mp hp
  obtain ⟨hu,hv,_⟩ := mem_offDiag.mp hr
  change x - y = u - v at he
  rcases hs x hx v hv u hu y hy (sub_eq_sub_iff_add_eq_add.mp he) with h|h
  · exact Prod.ext h.1 h.2.symm
  · exact (hxy h.1).elim

lemma double_inj (hq : 11 ≤ q) : Function.Injective (fun z : GroupPoints q => z + z) := by
  have h2 : (2 : ZMod q) ≠ 0 := by
    have h : ¬ q ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
    simpa using mt (ZMod.natCast_eq_zero_iff 2 q).mp h
  intro x y h
  apply Prod.ext
  · apply mul_left_cancel₀ h2
    simpa [two_mul] using congrArg Prod.fst h
  · apply mul_left_cancel₀ h2
    simpa [two_mul] using congrArg Prod.snd h

lemma column_size (a b : ZMod q) (hab : a ≠ 0 ∨ b ≠ 0) (c : ZMod q) :
    (univ.filter fun z : GroupPoints q => a*z.1 + b*z.2 = c).card = q := by
  refine Eq.trans ?_ (show (univ : Finset (ZMod q)).card = q by simp [ZMod.card])
  rcases hab with ha|hb
  · apply card_bij (fun z _ => z.2)
    · exact fun _ _ => mem_univ _
    · intro x hx y hy h
      have e := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
      rw [h] at e
      exact Prod.ext (mul_left_cancel₀ ha (add_right_cancel e)) h
    · intro t _
      refine ⟨((c-b*t)/a,t),mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
      simp [mul_div_cancel₀ _ ha]
  · apply card_bij (fun z _ => z.1)
    · exact fun _ _ => mem_univ _
    · intro x hx y hy h
      have e := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
      rw [h] at e
      exact Prod.ext h (mul_left_cancel₀ hb (add_left_cancel e))
    · intro t _
      refine ⟨(t,(c-a*t)/b),mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
      simp [mul_div_cancel₀ _ hb]

variable {f : GroupPoints q → ZMod q}

lemma empty_column (hc : S.card = q)
    (h4 : (S.offDiag.filter fun p => f p.1 = f p.2).card = 4) :
    ∃ c d, c ≠ d ∧ (∀ x ∈ S, f x ≠ c) ∧ (∀ x ∈ S, f x ≠ d) := by
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (S.offDiag.filter fun p => f p.1 = f p.2).card by omega)
  obtain ⟨hm,he⟩ := mem_filter.mp hp
  obtain ⟨hx,hy,hn⟩ := mem_offDiag.mp hm
  have herase : (S.erase p.1).image f = S.image f := by
    apply Subset.antisymm (image_mono f (erase_subset _ _))
    intro v hv
    obtain ⟨x,hx',rfl⟩ := mem_image.mp hv
    by_cases e : x = p.1
    · exact mem_image.mpr ⟨p.2,mem_erase.mpr ⟨Ne.symm hn,hy⟩,he.symm.trans (congrArg f e.symm)⟩
    · exact mem_image.mpr ⟨x,mem_erase.mpr ⟨e,hx'⟩,rfl⟩
  have hlt : (S.image f).card < (S.erase p.1).card := by
    rw [← herase]
    apply lt_of_le_of_ne card_image_le
    intro heq
    have hi := card_image_iff.mp heq
    have sub : (S.offDiag.filter fun u => f u.1 = f u.2) ⊆ {p,p.swap} := by
      rintro ⟨x,y⟩ h
      obtain ⟨hm',eq⟩ := mem_filter.mp h
      obtain ⟨h1,h2,hne⟩ := mem_offDiag.mp hm'
      change x ≠ y at hne
      change f x = f y at eq
      have hp2 : p.2 ∈ S.erase p.1 := mem_erase.mpr ⟨Ne.symm hn,hy⟩
      by_cases ex : x = p.1
      · subst x
        have ey : y = p.2 := hi (mem_erase.mpr ⟨hne.symm,h2⟩) hp2 (eq.symm.trans he)
        exact mem_insert.mpr (Or.inl (Prod.ext rfl ey))
      by_cases ey : y = p.1
      · subst y
        have e : x = p.2 := hi (mem_erase.mpr ⟨ex,h1⟩) hp2 (eq.trans he)
        exact mem_insert.mpr (Or.inr (mem_singleton.mpr (Prod.ext e rfl)))
      exact (hne (hi (mem_erase.mpr ⟨ex,h1⟩) (mem_erase.mpr ⟨ey,h2⟩) eq)).elim
    have hh := (card_le_card sub).trans (card_insert_le _ _)
    rw [h4,card_singleton] at hh
    omega
  rw [card_erase_of_mem hx,hc] at hlt
  have hu : (univ : Finset (ZMod q)).card = q := by simp [ZMod.card]
  obtain ⟨c,_,hc'⟩ := exists_mem_notMem_of_card_lt_card
    (show (S.image f).card < (univ : Finset (ZMod q)).card by omega)
  obtain ⟨d,_,hd⟩ := exists_mem_notMem_of_card_lt_card
    (show (insert c (S.image f)).card < (univ : Finset (ZMod q)).card by
      rw [card_insert_of_notMem hc']; omega)
  rw [mem_insert,not_or] at hd
  exact ⟨c,d,Ne.symm hd.1,fun x hx h => hc' (mem_image.mpr ⟨x,hx,h⟩),
    fun x hx h => hd.2 (mem_image.mpr ⟨x,hx,h⟩)⟩

omit [Fact q.Prime] in
lemma thin_column (h4 : (S.offDiag.filter fun p => f p.1 = f p.2).card = 4)
    (c : ZMod q) : (S.filter fun x => f x = c).card ≤ 2 := by
  let T := S.filter fun x => f x = c
  have h : T.offDiag ⊆ S.offDiag.filter fun p => f p.1 = f p.2 := by
    intro p hp
    obtain ⟨hx,hy,hn⟩ := mem_offDiag.mp hp
    obtain ⟨hx',ex⟩ := mem_filter.mp hx
    obtain ⟨hy',ey⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hx',hy',hn⟩,ex.trans ey.symm⟩
  have he := card_le_card h
  rw [offDiag_card, h4] at he
  change T.card ≤ 2
  by_contra! hh
  have hlt : T.card + 4 < T.card*T.card := by nlinarith
  omega

/-- All but four of the vectors outside the kernel occur as differences. -/
lemma missing (hc : S.card = q) (hs : IsSidon S)
    (hsub : ∀ x y, f (x-y) = f x - f y)
    (hcol : ∀ c, (univ.filter fun z => f z = c).card = q)
    (h4 : (S.offDiag.filter fun p => f p.1 = f p.2).card = 4) :
    ∃ E : Finset (GroupPoints q), E.card = 4 ∧
      ∀ d, f d ≠ 0 → d ∉ E → ∃ x ∈ S, ∃ y ∈ S, x-y = d := by
  let P := S.offDiag.filter (fun p => ¬f p.1 = f p.2)
  let D := P.image (fun p => p.1 - p.2)
  let U := univ.filter (fun z => ¬f z = 0)
  have hDU : D ⊆ U := by
    intro d hd
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hd
    exact mem_filter.mpr ⟨mem_univ _, by rw [hsub]; exact sub_ne_zero.mpr (mem_filter.mp hp).2⟩
  have hD : D.card = P.card := card_image_of_injOn
    (fun _ hx _ hy he => diff_inj hs (mem_filter.mp hx).1 (mem_filter.mp hy).1 he)
  refine ⟨U \ D, ?_, ?_⟩
  · have hP : 4 + P.card = q*q-q := by
      have h := card_filter_add_card_filter_not (s := S.offDiag) (fun p => f p.1 = f p.2)
      rw [h4,offDiag_card,hc] at h
      exact h
    have hU : q + U.card = q*q := by
      have h := card_filter_add_card_filter_not (s := univ) (fun z => f z = 0)
      rw [hcol,card_univ] at h
      simpa only [GroupPoints,Fintype.card_prod,ZMod.card] using h
    have := card_sdiff_add_card_eq_card hDU
    omega
  · intro d hd hmiss
    have h : d ∈ D := by
      by_contra h
      exact hmiss (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,hd⟩,h⟩)
    obtain ⟨p,hp,he⟩ := mem_image.mp h
    obtain ⟨hx,hy,_⟩ := mem_offDiag.mp (mem_filter.mp hp).1
    exact ⟨_,hx,_,hy,he⟩

lemma good_column (c : ZMod q) (hempty : ∀ x ∈ S, f x ≠ c)
    (hsub : ∀ x y, f (x-y) = f x - f y)
    (hcol : ∀ c, (univ.filter fun z => f z = c).card = q)
    (h4 : (S.offDiag.filter fun p => f p.1 = f p.2).card = 4)
    (E : Finset (GroupPoints q)) (hE : E.card = 4)
    (hd : ∀ d, f d ≠ 0 → d ∉ E → ∃ x ∈ S, ∃ y ∈ S, x-y = d) :
    ∃ G : Finset (GroupPoints q), Disjoint S G ∧ (∀ z ∈ G, f z = c) ∧ q ≤ G.card + 8 ∧
      ∀ z ∈ G, ∀ s ∈ S, ∃ x ∈ S, ∃ y ∈ S, x-y = z-s := by
  let C := univ.filter (fun z => f z = c)
  let B (e : GroupPoints q) := (S.filter fun x => f x = c - f e).image (fun x => x + e)
  have hB : (E.biUnion B).card ≤ 8 := by
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _e ∈ E, 2 := sum_le_sum (fun e _ => card_image_le.trans (thin_column h4 _))
      _ = _ := by simp [hE]
  refine ⟨C \ E.biUnion B, disjoint_left.mpr (fun z hz h =>
    hempty z hz (mem_filter.mp (mem_sdiff.mp h).1).2), fun _ h => (mem_filter.mp (mem_sdiff.mp h).1).2, ?_, ?_⟩
  · have ha := card_sdiff_add_card_inter C (E.biUnion B)
    have hb := card_le_card (inter_subset_right (s₁ := C) (s₂ := E.biUnion B))
    have hC : C.card = q := hcol c
    omega
  · intro z hz s hs
    obtain ⟨hz,hb⟩ := mem_sdiff.mp hz
    have hzc := (mem_filter.mp hz).2
    apply hd
    · rw [hsub,hzc]
      exact sub_ne_zero.mpr (hempty s hs).symm
    · intro h
      apply hb
      refine mem_biUnion.mpr ⟨z-s,h,mem_image.mpr ⟨s,mem_filter.mpr ⟨hs,?_⟩,?_⟩⟩
      · rw [hsub,hzc]; abel
      · abel

lemma odd_center (hc : S.card = q) (hs : IsSidon S) (hq : 11 ≤ q)
    {z : GroupPoints q} (hz : z ∉ S)
    (h : ∀ s ∈ S, ∃ x ∈ S, ∃ y ∈ S, x-y = z-s) :
    (S.filter fun x => x+x-z ∈ S).card % 2 = 1 := by
  let U := (S ×ˢ S).filter fun p => p.1+p.2-z ∈ S
  have hU : U.card = q := by
    refine Eq.trans ?_ hc
    apply card_bij (fun p _ => p.1)
    · intro p hp
      exact (mem_product.mp (mem_filter.mp hp).1).1
    · rintro ⟨s,x⟩ hx ⟨t,y⟩ hy he
      change s = t at he
      subst t
      obtain ⟨hx,hxz⟩ := mem_filter.mp hx
      obtain ⟨hy,hyz⟩ := mem_filter.mp hy
      obtain ⟨hs',hx⟩ := mem_product.mp hx
      obtain ⟨_,hy⟩ := mem_product.mp hy
      change s+x-z ∈ S at hxz
      change s+y-z ∈ S at hyz
      rcases hs x hx (s+y-z) hyz y hy (s+x-z) hxz (by abel) with hxy|hxy
      · exact Prod.ext rfl hxy.1
      · have es : s = z := by
          have ee : s+x = x+z := sub_eq_iff_eq_add.mp hxy.1.symm
          rw [add_comm x z] at ee
          exact add_right_cancel ee
        exact (hz (es ▸ hs')).elim
    · intro s hS
      obtain ⟨x,hx,y,hy,he⟩ := h s hS
      have e : s+x-z = y := by
        have hh := sub_eq_sub_iff_add_eq_add.mp he
        rw [add_comm x s] at hh
        exact sub_eq_iff_eq_add.mpr (hh.trans (add_comm _ _))
      exact ⟨(s,x),mem_filter.mpr ⟨mem_product.mpr ⟨hS,hx⟩,show s+x-z ∈ S from e.symm ▸ hy⟩,rfl⟩
  have hdiag : (U.filter fun p => p.1 = p.2).card = (S.filter fun x => x+x-z ∈ S).card := by
    apply card_bij (fun p _ => p.1)
    · rintro ⟨x,y⟩ hp
      obtain ⟨hp,he⟩ := mem_filter.mp hp
      change x = y at he
      subst y
      exact mem_filter.mpr ⟨(mem_product.mp (mem_filter.mp hp).1).1,(mem_filter.mp hp).2⟩
    · intro p hp r hr he
      exact Prod.ext he ((mem_filter.mp hp).2.symm.trans (he.trans (mem_filter.mp hr).2))
    · intro x hx
      obtain ⟨hx,hm⟩ := mem_filter.mp hx
      exact ⟨(x,x),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hx,hx⟩,hm⟩,rfl⟩,rfl⟩
  let V := U.filter fun p => ¬p.1 = p.2
  have hzero : ∑ _p ∈ V, (1 : ZMod 2) = 0 := by
    apply sum_involution (fun p _ => p.swap)
    · intro _ _; decide
    · intro p hp _ he
      exact (mem_filter.mp hp).2 (congrArg Prod.snd he)
    · exact fun _ _ => rfl
    · rintro ⟨x,y⟩ hp
      simp only [V,U,mem_filter,mem_product,Prod.swap_prod_mk] at hp ⊢
      exact ⟨⟨⟨hp.1.1.2,hp.1.1.1⟩, by rw [add_comm]; exact hp.1.2⟩, Ne.symm hp.2⟩
  have heven : V.card % 2 = 0 :=
    Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp (by simpa using hzero))
  have hadd : (S.filter fun x => x+x-z ∈ S).card + V.card = q := by
    rw [← hdiag,show _ + V.card = U.card from
      card_filter_add_card_filter_not (s := U) (fun p => p.1 = p.2),hU]
  have ho := Nat.odd_iff.mp ((Fact.out : q.Prime).odd_of_ne_two (by omega))
  omega

lemma first_moment (hc : S.card = q) :
    ∑ z : GroupPoints q, (S.filter fun x => x+x-z ∈ S).card = q*q := by
  let g (p : GroupPoints q × GroupPoints q) := p.1+p.1-p.2
  have he (z : GroupPoints q) : (S.filter fun x => x+x-z ∈ S).card =
      ((S ×ˢ S).filter fun p => g p = z).card := by
    apply card_bij (fun x _ => (x,x+x-z))
    · intro x hx
      exact mem_filter.mpr ⟨mem_product.mpr (mem_filter.mp hx),by simp [g]⟩
    · exact fun _ _ _ _ h => congrArg Prod.fst h
    · rintro ⟨x,y⟩ hp
      obtain ⟨hpair,h⟩ := mem_filter.mp hp
      change x+x-y = z at h
      subst z
      obtain ⟨hx,hy⟩ := mem_product.mp hpair
      exact ⟨x,mem_filter.mpr ⟨hx,by simpa using hy⟩,by simp⟩
  simp_rw [he]
  rw [sum_card_fiberwise_eq_card_filter]
  simp [hc]

lemma energy_lower (hc : S.card = q) (hs : IsSidon S) (hq : 11 ≤ q)
    (hsub : ∀ x y, f (x-y) = f x - f y)
    (h4 : (S.offDiag.filter fun p => f p.1 = f p.2).card = 4)
    (E : Finset (GroupPoints q)) (hE : E.card = 4)
    (hd : ∀ d, f d ≠ 0 → d ∉ E → ∃ x ∈ S, ∃ y ∈ S, x-y = d) :
    q*q ≤ q + 8 + ∑ z : GroupPoints q, (S.filter fun x => x+x-z ∈ S).offDiag.card := by
  let A (z : GroupPoints q) := S.filter (fun x => x+x-z ∈ S)
  let P := S.offDiag.filter (fun p => ¬ f p.1 = f p.2)
  let d (p : GroupPoints q × GroupPoints q) := p.1 - p.2
  let bad := P.filter (fun p => d p + d p ∈ E)
  have hb : bad.card ≤ 4 := by
    apply le_trans _ hE.le
    apply card_le_card_of_injOn (fun p => d p + d p)
    · exact fun _ h => (mem_filter.mp h).2
    · intro x hx y hy he
      exact diff_inj hs (mem_filter.mp (mem_filter.mp hx).1).1
        (mem_filter.mp (mem_filter.mp hy).1).1 (double_inj hq he)
  have hP : P ⊆ bad ∪ univ.biUnion (fun z => (A z).offDiag) := by
    rintro ⟨x,y⟩ hp
    by_cases he : (x-y)+(x-y) ∈ E
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,he⟩)
    obtain ⟨hm,hne⟩ := mem_filter.mp hp
    obtain ⟨hx,hy,hxy⟩ := mem_offDiag.mp hm
    have htwo : (2 : ZMod q) ≠ 0 := by
      have h : ¬q ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
      simpa using mt (ZMod.natCast_eq_zero_iff 2 q).mp h
    have hf : f ((x-y)+(x-y)) ≠ 0 := by
      rw [show x-y+(x-y) = (x-y) - (y-x) by abel, hsub, hsub, hsub,
        show f x - f y - (f y - f x) = 2*(f x - f y) by ring]
      exact mul_ne_zero htwo (sub_ne_zero.mpr hne)
    obtain ⟨u,hu,v,hv,huv⟩ := hd _ hf he
    have hrep : y+y-(x+x-u) = v := by
      calc
        _ = u-((x-y)+(x-y)) := by abel
        _ = v := by rw [← huv]; abel
    apply mem_union_right
    refine mem_biUnion.mpr ⟨x+x-u,mem_univ _,mem_offDiag.mpr ⟨?_,?_,hxy⟩⟩
    · exact mem_filter.mpr ⟨hx,by simpa using hu⟩
    · exact mem_filter.mpr ⟨hy,by change y+y-(x+x-u) ∈ S; rw [hrep]; exact hv⟩
  have hh := (card_le_card hP).trans (card_union_le _ _)
  have hsum : P.card ≤ 4 + ∑ z, (A z).offDiag.card :=
    hh.trans (Nat.add_le_add hb card_biUnion_le)
  have heq : 4 + P.card = q*q - q := by
    have he := card_filter_add_card_filter_not (s := S.offDiag) (fun p => f p.1 = f p.2)
    rw [h4,offDiag_card,hc] at he
    exact he
  change q*q ≤ q + 8 + ∑ z, (A z).offDiag.card
  omega

/-- Quantitative alternative. If no four-point pattern recurs at
scale two, many different centers must support a three-point pattern. -/
lemma many_centers (hc : S.card = q) (hs : IsSidon S) (hq : 11 ≤ q)
    (hsub : ∀ x y, f (x-y) = f x - f y)
    (hcol : ∀ c, (univ.filter fun z => f z = c).card = q)
    (h4 : (S.offDiag.filter fun p => f p.1 = f p.2).card = 4)
    (cap : ∀ z, (S.filter fun x => x+x-z ∈ S).card ≤ 3) :
    2*q ≤ 24 + 4 * (univ.filter fun z : GroupPoints q =>
      (S.filter fun x => x+x-z ∈ S).card = 3).card := by
  obtain ⟨E,hE,hd⟩ := missing hc hs hsub hcol h4
  obtain ⟨c,d,hcd,hemc,hemd⟩ := empty_column hc h4
  obtain ⟨X,hsx,hfx,hx,hrx⟩ := good_column c hemc hsub hcol h4 E hE hd
  obtain ⟨Y,hsy,hfy,hy,hry⟩ := good_column d hemd hsub hcol h4 E hE hd
  have hxy : Disjoint X Y := disjoint_left.mpr (fun z hz hz' =>
    hcd ((hfx z hz).symm.trans (hfy z hz')))
  let G := X ∪ Y
  have hG : G.card = X.card + Y.card := card_union_of_disjoint hxy
  have hdis : Disjoint S G := disjoint_union_right.mpr ⟨hsx,hsy⟩
  have hrep (z) (hz : z ∈ G) := (mem_union.mp hz).elim (hrx z) (hry z)
  let A (z : GroupPoints q) := S.filter fun x => x+x-z ∈ S
  have hodd (z) (hz : z ∈ S ∪ G) : (A z).card % 2 = 1 := by
    rcases mem_union.mp hz with hz|hz
    · have he : A z = {z} := by
        ext x
        rw [mem_singleton]
        constructor
        · intro hx
          obtain ⟨hx,hm⟩ := mem_filter.mp hx
          rcases hs x hx x hx (x+x-z) hm z hz (by abel) with e|e
          · exact e.2
          · exact e.1
        · rintro rfl
          exact mem_filter.mpr ⟨hz,by simpa using hz⟩
      simp [he]
    · exact odd_center hc hs hq (fun h => disjoint_left.mp hdis h hz) (hrep z hz)
  have point (z : GroupPoints q) :
      (A z).offDiag.card + (if z ∈ S ∪ G then 1 else 0) ≤
      (A z).card + 4 * (if (A z).card = 3 then 1 else 0) := by
    have ht : (A z).card ≤ 3 := cap z
    have ho := hodd z
    rw [offDiag_card]
    generalize (A z).card = t at *
    by_cases hz : z ∈ S ∪ G
    · have := ho hz
      rw [if_pos hz]
      interval_cases t <;> norm_num at *
    · rw [if_neg hz]
      interval_cases t <;> norm_num
  have htot := sum_le_sum (s := univ) (fun z _ => point z)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_boole,sum_boole] at htot
  have hem : (univ.filter fun z => z ∈ S ∪ G) = S ∪ G := by ext; simp
  rw [hem,card_union_of_disjoint hdis,hc] at htot
  have he : q*q ≤ q + 8 + ∑ z, (A z).offDiag.card :=
    energy_lower hc hs hq hsub h4 E hE hd
  have hsum : ∑ z, (A z).card = q*q := first_moment hc
  change 2*q ≤ 24 + 4 * (univ.filter fun z => (A z).card = 3).card
  simp only [Nat.cast_id] at htot
  omega

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2107_05744_R3_H1_R1.H1 := by
  intro small localBound sparse q inst hq S hc hs a b hab h4
  by_cases hq' : q < 17
  · exact small q hq hq' S hc hs a b hab h4
  have hlarge := le_of_not_gt hq'
  have cap := localBound q hlarge S hc hs a b hab h4
  have upper := sparse q hlarge S hc hs a b hab h4
  have lower := many_centers (f := fun z => a*z.1 + b*z.2) hc hs hq
    (by intro x y; simp only [Prod.fst_sub, Prod.snd_sub]; ring)
    (column_size a b hab) h4 cap
  omega

end OMA.R_arxiv_2107_05744_R3_H1_R1_H1_R2
