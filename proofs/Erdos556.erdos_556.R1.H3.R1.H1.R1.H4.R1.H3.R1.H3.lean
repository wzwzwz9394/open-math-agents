import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H3_R1

/-!
# Proof of `Erdos556.erdos_556.R1.H3.R1.H1.R1.H4.R1.H3.R1.H3` (`Top2CoreEngine`)

Self-contained Lean 4 formalization of the Top-2 Weighted 3-Connected Core Engine:
1. **Top-2 Weighted 3-Connected Core Existence**: Any bipartite graph on `a + b >= 3` vertices
   with weights `u v >= u_min >= 2 * D` (`D >= 1`) satisfying `phi2(V, u) < D * e(G)` contains a
   minimal-order core `K` with `|K| >= 4`, `G[K]` 3-connected (connected after removing any `0, 1, 2`
   vertices), `phi2(K, u) < D * e(G[K])`, and `u_min < D * d_K(v)` for all `v in K`.
2. **Exact Top-2 Cancellation**: If `E subseteq K` has `|K \ E| >= 3` and every `v in K` has at most
   `1` neighbor in `E`, then `phi2(K \ E, u - D) < D * e(G[K \ E])`.
-/

namespace Erdos556EvenH4H3H3

open SimpleGraph Finset
open scoped Classical

private def top2 {a b : ℕ} (S : Finset (Fin a ⊕ Fin b)) (u : Fin a ⊕ Fin b → ℕ) : ℕ :=
  (S.offDiag.image (fun p => u p.1 + u p.2)).max.getD 0

private def phi2 {a b : ℕ} (S : Finset (Fin a ⊕ Fin b)) (u : Fin a ⊕ Fin b → ℕ) : ℕ :=
  (∑ v ∈ S, u v) - top2 S u

private noncomputable def bipEdgesIn {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b))
    (S : Finset (Fin a ⊕ Fin b)) : ℕ :=
  (Finset.univ.filter fun p : Fin a × Fin b =>
    Sum.inl p.1 ∈ S ∧ Sum.inr p.2 ∈ S ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)).card

private lemma add_le_top2 {a b : ℕ} {S : Finset (Fin a ⊕ Fin b)} {u : Fin a ⊕ Fin b → ℕ}
    {x y : Fin a ⊕ Fin b} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) :
    u x + u y ≤ top2 S u := by
  have hmem : u x + u y ∈ S.offDiag.image (fun p => u p.1 + u p.2) :=
    Finset.mem_image.mpr ⟨(x, y), Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩, rfl⟩
  have hle := Finset.le_max hmem
  unfold top2
  cases hm : (S.offDiag.image (fun p => u p.1 + u p.2)).max with
  | bot => rw [hm] at hle; exact absurd hle (by simp)
  | coe m => rw [hm] at hle; exact WithBot.coe_le_coe.mp hle

private lemma exists_top2_eq {a b : ℕ} {S : Finset (Fin a ⊕ Fin b)} {u : Fin a ⊕ Fin b → ℕ}
    (hS : 2 ≤ S.card) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ top2 S u = u x + u y := by
  obtain ⟨x0, hx0, y0, hy0, hxy0⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  have hne : (S.offDiag.image (fun p => u p.1 + u p.2)).Nonempty :=
    ⟨u x0 + u y0, Finset.mem_image.mpr ⟨(x0, y0), Finset.mem_offDiag.mpr ⟨hx0, hy0, hxy0⟩, rfl⟩⟩
  obtain ⟨m, hm⟩ := Finset.max_of_nonempty hne
  have hm_mem : m ∈ S.offDiag.image (fun p => u p.1 + u p.2) := Finset.mem_of_max hm
  obtain ⟨⟨x, y⟩, hxy_mem, hxy_eq⟩ := Finset.mem_image.mp hm_mem
  obtain ⟨hx, hy, hne'⟩ := Finset.mem_offDiag.mp hxy_mem
  refine ⟨x, hx, y, hy, hne', ?_⟩
  unfold top2; rw [hm]; exact hxy_eq.symm

private lemma top2_le_sum {a b : ℕ} {S : Finset (Fin a ⊕ Fin b)} {u : Fin a ⊕ Fin b → ℕ} :
    top2 S u ≤ ∑ v ∈ S, u v := by
  by_cases h2 : 2 ≤ S.card
  · obtain ⟨x, hx, y, hy, hxy, heq⟩ := exists_top2_eq (u := u) h2
    rw [heq]
    have hsub : ({x, y} : Finset (Fin a ⊕ Fin b)) ⊆ S := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    calc u x + u y = ∑ v ∈ ({x, y} : Finset (Fin a ⊕ Fin b)), u v := by
            rw [Finset.sum_pair hxy]
      _ ≤ ∑ v ∈ S, u v := Finset.sum_le_sum_of_subset hsub
  · have hemp : S.offDiag = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      obtain ⟨h1, h2', hne⟩ := Finset.mem_offDiag.mp hp
      have := Finset.one_lt_card.mpr ⟨p.1, h1, p.2, h2', hne⟩
      omega
    unfold top2; rw [hemp]; change 0 ≤ _; exact Nat.zero_le _

private lemma top2_mono {a b : ℕ} {S T : Finset (Fin a ⊕ Fin b)} {u : Fin a ⊕ Fin b → ℕ}
    (hST : S ⊆ T) : top2 S u ≤ top2 T u := by
  by_cases h2 : 2 ≤ S.card
  · obtain ⟨x, hx, y, hy, hxy, heq⟩ := exists_top2_eq (u := u) h2
    rw [heq]; exact add_le_top2 (hST hx) (hST hy) hxy
  · have hemp : S.offDiag = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      obtain ⟨h1, h2', hne⟩ := Finset.mem_offDiag.mp hp
      have := Finset.one_lt_card.mpr ⟨p.1, h1, p.2, h2', hne⟩
      omega
    unfold top2; rw [hemp]; change 0 ≤ _; exact Nat.zero_le _

private lemma bipEdgesIn_le_two_of_card_three {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b))
    (S : Finset (Fin a ⊕ Fin b)) (hcard : S.card = 3) :
    bipEdgesIn G S ≤ 2 := by
  let SL := Finset.univ.filter (fun x : Fin a => Sum.inl x ∈ S)
  let SR := Finset.univ.filter (fun y : Fin b => Sum.inr y ∈ S)
  have hsum : SL.card + SR.card = S.card := by
    have hdisj : Disjoint (SL.image Sum.inl) (SR.image Sum.inr) := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz1
      obtain ⟨y, _, h⟩ := Finset.mem_image.mp hz2; cases h
    have hun : SL.image Sum.inl ∪ SR.image Sum.inr = S := by
      ext z; simp only [Finset.mem_union, Finset.mem_image, SL, SR, Finset.mem_filter, Finset.mem_univ, true_and]
      cases z with
      | inl x => constructor
                 · rintro (⟨x', hx', h⟩ | ⟨y', _, h⟩)
                   · injection h with h; rw [← h]; exact hx'
                   · cases h
                 · intro hx; left; exact ⟨x, hx, rfl⟩
      | inr y => constructor
                 · rintro (⟨x', _, h⟩ | ⟨y', hy', h⟩)
                   · cases h
                   · injection h with h; rw [← h]; exact hy'
                 · intro hy; right; exact ⟨y, hy, rfl⟩
    rw [← hun, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_image_of_injective _ Sum.inr_injective]
  have hsub : (Finset.univ.filter fun p : Fin a × Fin b =>
      Sum.inl p.1 ∈ S ∧ Sum.inr p.2 ∈ S ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)) ⊆ SL ×ˢ SR := by
    intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2.1⟩⟩
  have hle : bipEdgesIn G S ≤ SL.card * SR.card := by
    calc bipEdgesIn G S ≤ (SL ×ˢ SR).card := Finset.card_le_card hsub
      _ = SL.card * SR.card := Finset.card_product SL SR
  have hmul : SL.card * SR.card ≤ 2 := by
    have : SL.card = 0 ∨ SL.card = 1 ∨ SL.card = 2 ∨ SL.card = 3 := by omega
    rcases this with h | h | h | h <;> rw [h] at hsum ⊢ <;> omega
  omega

private lemma bipEdgesIn_erase {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b))
    (hbip : ∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (K : Finset (Fin a ⊕ Fin b)) (v : Fin a ⊕ Fin b) (hv : v ∈ K) :
    bipEdgesIn G K = bipEdgesIn G (K.erase v) + (K.filter (G.Adj v)).card := by
  let EK := Finset.univ.filter fun p : Fin a × Fin b =>
    Sum.inl p.1 ∈ K ∧ Sum.inr p.2 ∈ K ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)
  let EK' := Finset.univ.filter fun p : Fin a × Fin b =>
    Sum.inl p.1 ∈ K.erase v ∧ Sum.inr p.2 ∈ K.erase v ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)
  let Einc := Finset.univ.filter fun p : Fin a × Fin b =>
    Sum.inl p.1 ∈ K ∧ Sum.inr p.2 ∈ K ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2) ∧
      (Sum.inl p.1 = v ∨ Sum.inr p.2 = v)
  have hun : EK = EK' ∪ Einc := by
    ext p; simp only [EK, EK', Einc, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase]
    tauto
  have hdisj : Disjoint EK' Einc := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [EK', Einc, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hp1 hp2
    rcases hp2.2.2.2 with h | h
    · exact hp1.1.1 h
    · exact hp1.2.1.1 h
  have hinc_eq : Einc.card = (K.filter (G.Adj v)).card := by
    cases v with
    | inl x =>
      refine Finset.card_bij (fun p _ => Sum.inr p.2) ?_ ?_ ?_
      · intro p hp; simp only [Einc, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rcases hp.2.2.2 with h | h
        · injection h with hx; subst hx; exact Finset.mem_filter.mpr ⟨hp.2.1, hp.2.2.1⟩
        · cases h
      · intro p1 hp1 p2 hp2 h
        simp only [Einc, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
        have hx1 : p1.1 = x := by rcases hp1.2.2.2 with h1 | h1; exact Sum.inl.inj h1; cases h1
        have hx2 : p2.1 = x := by rcases hp2.2.2.2 with h2 | h2; exact Sum.inl.inj h2; cases h2
        exact Prod.ext (hx1.trans hx2.symm) (Sum.inr.inj h)
      · intro w hw; rw [Finset.mem_filter] at hw
        have hlr := hbip _ _ hw.2
        cases w with
        | inl x' => simp at hlr
        | inr y =>
          refine ⟨(x, y), ?_, rfl⟩
          simp only [Einc, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hv, hw.1, hw.2, Or.inl trivial⟩
    | inr y =>
      refine Finset.card_bij (fun p _ => Sum.inl p.1) ?_ ?_ ?_
      · intro p hp; simp only [Einc, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rcases hp.2.2.2 with h | h
        · cases h
        · injection h with hy; subst hy; exact Finset.mem_filter.mpr ⟨hp.1, hp.2.2.1.symm⟩
      · intro p1 hp1 p2 hp2 h
        simp only [Einc, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
        have hy1 : p1.2 = y := by rcases hp1.2.2.2 with h1 | h1; cases h1; exact Sum.inr.inj h1
        have hy2 : p2.2 = y := by rcases hp2.2.2.2 with h2 | h2; cases h2; exact Sum.inr.inj h2
        exact Prod.ext (Sum.inl.inj h) (hy1.trans hy2.symm)
      · intro w hw; rw [Finset.mem_filter] at hw
        have hlr := hbip _ _ hw.2
        cases w with
        | inr y' => simp at hlr
        | inl x =>
          refine ⟨(x, y), ?_, rfl⟩
          simp only [Einc, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hw.1, hv, hw.2.symm, Or.inr trivial⟩
  change EK.card = EK'.card + (K.filter (G.Adj v)).card
  rw [hun, Finset.card_union_of_disjoint hdisj, hinc_eq]

private lemma phi2_sdiff_add_le {a b : ℕ} {K E : Finset (Fin a ⊕ Fin b)} {u : Fin a ⊕ Fin b → ℕ}
    {u_min : ℕ} (hEK : E ⊆ K) (hK' : 2 ≤ (K \ E).card) (humin : ∀ v ∈ K, u_min ≤ u v) :
    phi2 (K \ E) u + E.card * u_min ≤ phi2 K u := by
  have hK2 : 2 ≤ K.card := le_trans hK' (Finset.card_le_card Finset.sdiff_subset)
  obtain ⟨p, hp, q, hq, hpq, htopK⟩ := exists_top2_eq (u := u) hK2
  have hsum_split : ∑ v ∈ K, u v = (∑ v ∈ K \ E, u v) + ∑ v ∈ E, u v := by
    rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hEK]
  have htopK_le : top2 K u ≤ ∑ v ∈ K, u v := top2_le_sum
  have htopK'_le : top2 (K \ E) u ≤ ∑ v ∈ K \ E, u v := top2_le_sum
  have hsub_u : ∀ S : Finset (Fin a ⊕ Fin b), S ⊆ K → S.card * u_min ≤ ∑ v ∈ S, u v := fun S hSK => by
    calc S.card * u_min = ∑ _v ∈ S, u_min := by simp
      _ ≤ ∑ v ∈ S, u v := Finset.sum_le_sum (fun v hv => humin v (hSK hv))
  unfold phi2
  by_cases hpE : p ∈ E
  · by_cases hqE : q ∈ E
    · -- Both `p, q in E`
      obtain ⟨z1, hz1, z2, hz2, hz12⟩ := Finset.one_lt_card.mp (by omega : 1 < (K \ E).card)
      have htop' : u z1 + u z2 ≤ top2 (K \ E) u := add_le_top2 hz1 hz2 hz12
      have hz1m : u_min ≤ u z1 := humin z1 (Finset.sdiff_subset hz1)
      have hz2m : u_min ≤ u z2 := humin z2 (Finset.sdiff_subset hz2)
      have hE2 : ({p, q} : Finset (Fin a ⊕ Fin b)) ⊆ E := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hsumE : ∑ v ∈ E, u v = (∑ v ∈ E \ {p, q}, u v) + (u p + u q) := by
        rw [← Finset.sum_pair hpq, ← Finset.sum_union Finset.sdiff_disjoint,
          Finset.sdiff_union_of_subset hE2]
      have hcardE : (E \ {p, q}).card = E.card - 2 := by
        rw [Finset.card_sdiff_of_subset hE2, Finset.card_pair hpq]
      have h2leE : 2 ≤ E.card := by
        have := Finset.card_le_card hE2; rw [Finset.card_pair hpq] at this; exact this
      have hrest := hsub_u (E \ {p, q}) (Finset.Subset.trans Finset.sdiff_subset hEK)
      rw [hcardE] at hrest
      have hmul_eq : (E.card - 2) * u_min + 2 * u_min = E.card * u_min := by
        rw [← Nat.add_mul, Nat.sub_add_cancel h2leE]
      omega
    · -- `p in E`, `q in K \ E`
      have hqK' : q ∈ K \ E := Finset.mem_sdiff.mpr ⟨hq, hqE⟩
      have hexz : ∃ z ∈ K \ E, z ≠ q := by
        obtain ⟨x1, hx1, x2, hx2, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (K \ E).card)
        by_cases h : x1 = q
        · exact ⟨x2, hx2, fun h2 => hne (h.trans h2.symm)⟩
        · exact ⟨x1, hx1, h⟩
      obtain ⟨z, hz, hzq⟩ := hexz
      have htop' : u q + u z ≤ top2 (K \ E) u := add_le_top2 hqK' hz hzq.symm
      have hzm : u_min ≤ u z := humin z (Finset.sdiff_subset hz)
      have hsumE : ∑ v ∈ E, u v = (∑ v ∈ E.erase p, u v) + u p := by
        rw [add_comm, Finset.add_sum_erase _ _ hpE]
      have hcardE : (E.erase p).card = E.card - 1 := Finset.card_erase_of_mem hpE
      have h1leE : 1 ≤ E.card := Finset.card_pos.mpr ⟨p, hpE⟩
      have hrest := hsub_u (E.erase p) (Finset.Subset.trans (Finset.erase_subset _ _) hEK)
      rw [hcardE] at hrest
      have hmul_eq : (E.card - 1) * u_min + u_min = E.card * u_min := by
        calc (E.card - 1) * u_min + u_min = (E.card - 1) * u_min + 1 * u_min := by simp
          _ = (E.card - 1 + 1) * u_min := (Nat.add_mul _ _ _).symm
          _ = E.card * u_min := by rw [Nat.sub_add_cancel h1leE]
      omega
  · by_cases hqE : q ∈ E
    · -- `p in K \ E`, `q in E`
      have hpK' : p ∈ K \ E := Finset.mem_sdiff.mpr ⟨hp, hpE⟩
      have hexz : ∃ z ∈ K \ E, z ≠ p := by
        obtain ⟨x1, hx1, x2, hx2, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (K \ E).card)
        by_cases h : x1 = p
        · exact ⟨x2, hx2, fun h2 => hne (h.trans h2.symm)⟩
        · exact ⟨x1, hx1, h⟩
      obtain ⟨z, hz, hzp⟩ := hexz
      have htop' : u p + u z ≤ top2 (K \ E) u := add_le_top2 hpK' hz hzp.symm
      have hzm : u_min ≤ u z := humin z (Finset.sdiff_subset hz)
      have hsumE : ∑ v ∈ E, u v = (∑ v ∈ E.erase q, u v) + u q := by
        rw [add_comm, Finset.add_sum_erase _ _ hqE]
      have hcardE : (E.erase q).card = E.card - 1 := Finset.card_erase_of_mem hqE
      have h1leE : 1 ≤ E.card := Finset.card_pos.mpr ⟨q, hqE⟩
      have hrest := hsub_u (E.erase q) (Finset.Subset.trans (Finset.erase_subset _ _) hEK)
      rw [hcardE] at hrest
      have hmul_eq : (E.card - 1) * u_min + u_min = E.card * u_min := by
        calc (E.card - 1) * u_min + u_min = (E.card - 1) * u_min + 1 * u_min := by simp
          _ = (E.card - 1 + 1) * u_min := (Nat.add_mul _ _ _).symm
          _ = E.card * u_min := by rw [Nat.sub_add_cancel h1leE]
      omega
    · -- Both `p, q in K \ E`
      have htop' : top2 K u ≤ top2 (K \ E) u := by
        rw [htopK]; exact add_le_top2 (Finset.mem_sdiff.mpr ⟨hp, hpE⟩) (Finset.mem_sdiff.mpr ⟨hq, hqE⟩) hpq
      have hrest := hsub_u E hEK
      omega

private lemma phi2_cut_superadd {a b : ℕ} {K A B S : Finset (Fin a ⊕ Fin b)}
    {u : Fin a ⊕ Fin b → ℕ}
    (hS : S.card ≤ 2) (hdisjAB : Disjoint A B) (hdisjAS : Disjoint A S) (hdisjBS : Disjoint B S)
    (hun : A ∪ B ∪ S = K) (hA : A.Nonempty) (hB : B.Nonempty)
    (hK1 : 2 ≤ (A ∪ S).card) (hK2 : 2 ≤ (B ∪ S).card) :
    phi2 (A ∪ S) u + phi2 (B ∪ S) u ≤ phi2 K u := by
  let K1 := A ∪ S
  let K2 := B ∪ S
  have hK1sub : K1 ⊆ K := by rw [← hun]; intro x hx; simp only [K1, Finset.mem_union] at hx ⊢; tauto
  have hK2sub : K2 ⊆ K := by rw [← hun]; intro x hx; simp only [K2, Finset.mem_union] at hx ⊢; tauto
  have hsum_eq : (∑ v ∈ K1, u v) + (∑ v ∈ K2, u v) = (∑ v ∈ K, u v) + ∑ v ∈ S, u v := by
    rw [Finset.sum_union hdisjAS, Finset.sum_union hdisjBS]
    have hK_sum : ∑ v ∈ K, u v = (∑ v ∈ A, u v) + (∑ v ∈ B, u v) + ∑ v ∈ S, u v := by
      rw [← hun, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisjAS, hdisjBS⟩),
        Finset.sum_union hdisjAB]
    omega
  have hK2c : 2 ≤ K.card := le_trans hK1 (Finset.card_le_card hK1sub)
  obtain ⟨p, hp, q, hq, hpq, htopK⟩ := exists_top2_eq (u := u) hK2c
  have htop_ineq : (∑ v ∈ S, u v) + top2 K u ≤ top2 K1 u + top2 K2 u := by
    rw [htopK]
    -- Check `S.card = 0, 1, 2`
    have hSc : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
    rcases hSc with hS0 | hS1 | hS2
    · -- `S = ∅`
      rw [Finset.card_eq_zero.mp hS0, Finset.sum_empty, zero_add]
      by_cases hp1 : p ∈ K1
      · by_cases hq1 : q ∈ K1
        · exact le_trans (add_le_top2 hp1 hq1 hpq) (Nat.le_add_right _ _)
        · have hq2 : q ∈ K2 := by
            rw [← hun] at hq; simp only [K1, K2, Finset.mem_union] at hq hq1 ⊢; tauto
          obtain ⟨p', hp', hpp'⟩ : ∃ p' ∈ K1, p' ≠ p := by
            obtain ⟨x1, hx1, x2, hx2, hne⟩ := Finset.one_lt_card.mp (by dsimp only [K1]; omega : 1 < K1.card)
            by_cases h : x1 = p
            · exact ⟨x2, hx2, fun h2 => hne (h.trans h2.symm)⟩
            · exact ⟨x1, hx1, h⟩
          obtain ⟨q', hq', hqq'⟩ : ∃ q' ∈ K2, q' ≠ q := by
            obtain ⟨x1, hx1, x2, hx2, hne⟩ := Finset.one_lt_card.mp (by dsimp only [K2]; omega : 1 < K2.card)
            by_cases h : x1 = q
            · exact ⟨x2, hx2, fun h2 => hne (h.trans h2.symm)⟩
            · exact ⟨x1, hx1, h⟩
          have h1 := add_le_top2 (u := u) hp1 hp' hpp'.symm
          have h2 := add_le_top2 (u := u) hq2 hq' hqq'.symm
          omega
      · have hp2 : p ∈ K2 := by
          rw [← hun] at hp; simp only [K1, K2, Finset.mem_union] at hp hp1 ⊢; tauto
        by_cases hq2 : q ∈ K2
        · exact le_trans (add_le_top2 (u := u) hp2 hq2 hpq) (Nat.le_add_left _ _)
        · have hq1 : q ∈ K1 := by
            rw [← hun] at hq; simp only [K1, K2, Finset.mem_union] at hq hq2 ⊢; tauto
          obtain ⟨p', hp', hpp'⟩ : ∃ p' ∈ K2, p' ≠ p := by
            obtain ⟨x1, hx1, x2, hx2, hne⟩ := Finset.one_lt_card.mp (by dsimp only [K2]; omega : 1 < K2.card)
            by_cases h : x1 = p
            · exact ⟨x2, hx2, fun h2 => hne (h.trans h2.symm)⟩
            · exact ⟨x1, hx1, h⟩
          obtain ⟨q', hq', hqq'⟩ : ∃ q' ∈ K1, q' ≠ q := by
            obtain ⟨x1, hx1, x2, hx2, hne⟩ := Finset.one_lt_card.mp (by dsimp only [K1]; omega : 1 < K1.card)
            by_cases h : x1 = q
            · exact ⟨x2, hx2, fun h2 => hne (h.trans h2.symm)⟩
            · exact ⟨x1, hx1, h⟩
          have h1 := add_le_top2 (u := u) hp2 hp' hpp'.symm
          have h2 := add_le_top2 (u := u) hq1 hq' hqq'.symm
          omega
    · -- `S = {s}`
      obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp hS1
      dsimp only [K1, K2] at *
      rw [Finset.sum_singleton]
      have hs1 : s ∈ A ∪ {s} := Finset.mem_union_right _ (Finset.mem_singleton_self s)
      have hs2 : s ∈ B ∪ {s} := Finset.mem_union_right _ (Finset.mem_singleton_self s)
      obtain ⟨a0, ha0⟩ := hA; obtain ⟨b0, hb0⟩ := hB
      have ha0s : a0 ≠ s := fun h => Finset.disjoint_left.mp hdisjAS ha0 (h ▸ Finset.mem_singleton_self s)
      have hb0s : b0 ≠ s := fun h => Finset.disjoint_left.mp hdisjBS hb0 (h ▸ Finset.mem_singleton_self s)
      by_cases hp1 : p ∈ A ∪ {s}
      · by_cases hq1 : q ∈ A ∪ {s}
        · have h1 := add_le_top2 (u := u) hp1 hq1 hpq
          have h2 := add_le_top2 (u := u) hs2 (Finset.mem_union_left _ hb0) hb0s.symm
          omega
        · have hqB : q ∈ B := by
            rw [← hun] at hq; simp only [Finset.mem_union] at hq hq1; tauto
          have hqs : q ≠ s := fun h => Finset.disjoint_left.mp hdisjBS hqB (h ▸ Finset.mem_singleton_self s)
          by_cases hps : p = s
          · subst hps
            have h1 := add_le_top2 (u := u) (Finset.mem_union_left _ ha0) hs1 ha0s
            have h2 := add_le_top2 (u := u) hs2 (Finset.mem_union_left _ hqB) hqs.symm
            omega
          · have h1 := add_le_top2 (u := u) hp1 hs1 hps
            have h2 := add_le_top2 (u := u) (Finset.mem_union_left _ hqB) hs2 hqs
            omega
      · have hpB : p ∈ B := by
          rw [← hun] at hp; simp only [Finset.mem_union] at hp hp1; tauto
        have hps : p ≠ s := fun h => Finset.disjoint_left.mp hdisjBS hpB (h ▸ Finset.mem_singleton_self s)
        by_cases hq2 : q ∈ B ∪ {s}
        · have h1 := add_le_top2 (u := u) (Finset.mem_union_left _ ha0) hs1 ha0s
          have h2 := add_le_top2 (u := u) (Finset.mem_union_left _ hpB) hq2 hpq
          omega
        · have hqA : q ∈ A := by
            rw [← hun] at hq; simp only [Finset.mem_union] at hq hq2; tauto
          have hqs : q ≠ s := fun h => Finset.disjoint_left.mp hdisjAS hqA (h ▸ Finset.mem_singleton_self s)
          have h1 := add_le_top2 (u := u) (Finset.mem_union_left _ hqA) hs1 hqs
          have h2 := add_le_top2 (u := u) (Finset.mem_union_left _ hpB) hs2 hps
          omega
    · -- `S = {s1, s2}`
      obtain ⟨s1, s2, hs12, rfl⟩ := Finset.card_eq_two.mp hS2
      dsimp only [K1, K2] at *
      rw [Finset.sum_pair hs12]
      have hs1_1 : s1 ∈ A ∪ {s1, s2} := Finset.mem_union_right _ (Finset.mem_insert_self s1 _)
      have hs2_1 : s2 ∈ A ∪ {s1, s2} := Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self s2))
      have hs1_2 : s1 ∈ B ∪ {s1, s2} := Finset.mem_union_right _ (Finset.mem_insert_self s1 _)
      have hs2_2 : s2 ∈ B ∪ {s1, s2} := Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self s2))
      by_cases hp1 : p ∈ A ∪ {s1, s2}
      · by_cases hq1 : q ∈ A ∪ {s1, s2}
        · have h1 := add_le_top2 (u := u) hp1 hq1 hpq
          have h2 := add_le_top2 (u := u) hs1_2 hs2_2 hs12
          omega
        · have hqB : q ∈ B := by
            rw [← hun] at hq; simp only [Finset.mem_union] at hq hq1; tauto
          have hqs2 : q ≠ s2 := fun h => Finset.disjoint_left.mp hdisjBS hqB
            (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self s2))
          have hqs1 : q ≠ s1 := fun h => Finset.disjoint_left.mp hdisjBS hqB
            (by rw [h]; exact Finset.mem_insert_self s1 _)
          by_cases hps1 : p = s1
          · subst hps1
            have h1 := add_le_top2 (u := u) hs1_1 hs2_1 hs12
            have h2 := add_le_top2 (u := u) hs1_2 (Finset.mem_union_left _ hqB) hqs1.symm
            omega
          · have h1 := add_le_top2 (u := u) hp1 hs1_1 hps1
            have h2 := add_le_top2 (u := u) (Finset.mem_union_left _ hqB) hs2_2 hqs2
            omega
      · have hpB : p ∈ B := by
          rw [← hun] at hp; simp only [Finset.mem_union] at hp hp1; tauto
        have hps2 : p ≠ s2 := fun h => Finset.disjoint_left.mp hdisjBS hpB
          (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self s2))
        by_cases hq2 : q ∈ B ∪ {s1, s2}
        · have h1 := add_le_top2 (u := u) hs1_1 hs2_1 hs12
          have h2 := add_le_top2 (u := u) (Finset.mem_union_left _ hpB) hq2 hpq
          omega
        · have hqA : q ∈ A := by
            rw [← hun] at hq; simp only [Finset.mem_union] at hq hq2; tauto
          have hqs1 : q ≠ s1 := fun h => Finset.disjoint_left.mp hdisjAS hqA
            (by rw [h]; exact Finset.mem_insert_self s1 _)
          have h1 := add_le_top2 (u := u) (Finset.mem_union_left _ hqA) hs1_1 hqs1
          have h2 := add_le_top2 (u := u) (Finset.mem_union_left _ hpB) hs2_2 hps2
          omega
  have h1 := top2_le_sum (S := K1) (u := u)
  have h2 := top2_le_sum (S := K2) (u := u)
  have h3 := top2_le_sum (S := K) (u := u)
  unfold phi2; dsimp only [K1, K2] at *; omega

/-- If `G.induce (K \ S)` is not connected (for `S subseteq K` with `(K \ S).card >= 1`),
then `K \ S` partitions into two nonempty disjoint sets `A, B` with no `G`-edges between them. -/
private lemma split_of_not_connected {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b))
    (K S : Finset (Fin a ⊕ Fin b)) (hSK : S ⊆ K) (hne : (K \ S).Nonempty)
    (hnc : ¬ (G.induce ((K \ S : Finset (Fin a ⊕ Fin b)) : Set (Fin a ⊕ Fin b))).Connected) :
    ∃ A B : Finset (Fin a ⊕ Fin b),
      A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ Disjoint A S ∧ Disjoint B S ∧
      A ∪ B ∪ S = K ∧ ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y := by
  let H := G.induce ((K \ S : Finset (Fin a ⊕ Fin b)) : Set (Fin a ⊕ Fin b))
  obtain ⟨v0, hv0⟩ := hne
  let r0 : ((K \ S : Finset (Fin a ⊕ Fin b)) : Set (Fin a ⊕ Fin b)) := ⟨v0, hv0⟩
  let A : Finset (Fin a ⊕ Fin b) := (K \ S).filter (fun w => ∃ hw : w ∈ K \ S, H.Reachable r0 ⟨w, hw⟩)
  let B : Finset (Fin a ⊕ Fin b) := (K \ S) \ A
  have hA_sub : A ⊆ K \ S := Finset.filter_subset _ _
  have hB_sub : B ⊆ K \ S := Finset.sdiff_subset
  have hA_ne : A.Nonempty := ⟨v0, Finset.mem_filter.mpr ⟨hv0, hv0, SimpleGraph.Reachable.refl r0⟩⟩
  have hB_ne : B.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hnc
    haveI : Nonempty ((K \ S : Finset (Fin a ⊕ Fin b)) : Set (Fin a ⊕ Fin b)) := ⟨r0⟩
    refine ⟨fun x y => ?_⟩
    have hxA : x.val ∈ A := by
      by_contra hnot; have : x.val ∈ B := Finset.mem_sdiff.mpr ⟨x.property, hnot⟩
      rw [hemp] at this; exact Finset.notMem_empty _ this
    have hyA : y.val ∈ A := by
      by_contra hnot; have : y.val ∈ B := Finset.mem_sdiff.mpr ⟨y.property, hnot⟩
      rw [hemp] at this; exact Finset.notMem_empty _ this
    obtain ⟨_, _, hrx⟩ := Finset.mem_filter.mp hxA
    obtain ⟨_, _, hry⟩ := Finset.mem_filter.mp hyA
    exact hrx.symm.trans hry
  have hdisjAB : Disjoint A B := Finset.disjoint_sdiff
  have hdisjAS : Disjoint A S := Finset.disjoint_of_subset_left hA_sub Finset.sdiff_disjoint
  have hdisjBS : Disjoint B S := Finset.disjoint_of_subset_left hB_sub Finset.sdiff_disjoint
  have hun : A ∪ B ∪ S = K := by
    rw [Finset.union_sdiff_of_subset hA_sub, Finset.sdiff_union_of_subset hSK]
  refine ⟨A, B, hA_ne, hB_ne, hdisjAB, hdisjAS, hdisjBS, hun, ?_⟩
  intro x hx y hy hadj
  obtain ⟨hxKS, hxKS', hrx⟩ := Finset.mem_filter.mp hx
  obtain ⟨hyKS, hyNotA⟩ := Finset.mem_sdiff.mp hy
  apply hyNotA
  refine Finset.mem_filter.mpr ⟨hyKS, hyKS, hrx.trans (SimpleGraph.Adj.reachable ?_)⟩
  exact hadj

/-- Part (a): Top-2 Weighted 3-Connected Core Existence. -/
theorem top2_core_exists (D a b u_min : ℕ) (hD : 1 ≤ D) (huminD : 2 * D ≤ u_min) (hab : 3 ≤ a + b)
    (G : SimpleGraph (Fin a ⊕ Fin b))
    (hbip : ∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (u : Fin a ⊕ Fin b → ℕ) (humin : ∀ v, u_min ≤ u v)
    (hlt : phi2 (Finset.univ : Finset (Fin a ⊕ Fin b)) u < D * bipEdgesIn G Finset.univ) :
    ∃ K : Finset (Fin a ⊕ Fin b), 4 ≤ K.card ∧
      (G.induce (K : Set (Fin a ⊕ Fin b))).Connected ∧
      (∀ x : (K : Set (Fin a ⊕ Fin b)),
        ((G.induce (K : Set (Fin a ⊕ Fin b))).induce {z | z ≠ x}).Connected) ∧
      (∀ x y : (K : Set (Fin a ⊕ Fin b)), x ≠ y →
        ((G.induce (K : Set (Fin a ⊕ Fin b))).induce {z | z ≠ x ∧ z ≠ y}).Connected) ∧
      phi2 K u < D * bipEdgesIn G K ∧
      ∀ v ∈ K, u_min < D * (K.filter (G.Adj v)).card := by
  let P : ℕ → Prop := fun n => ∃ K : Finset (Fin a ⊕ Fin b),
    K.card = n ∧ 3 ≤ K.card ∧ phi2 K u < D * bipEdgesIn G K
  have hexP : ∃ n, P n := ⟨a + b, Finset.univ, by simp, by simp [hab], hlt⟩
  let n0 := Nat.find hexP
  obtain ⟨K, hKcard, hK3, hKlt⟩ := Nat.find_spec hexP
  have hmin : ∀ K' : Finset (Fin a ⊕ Fin b), 3 ≤ K'.card → K'.card < K.card →
      D * bipEdgesIn G K' ≤ phi2 K' u := by
    intro K' h3 hlt'
    by_contra hbad; push Not at hbad
    have hge := Nat.find_min' hexP ⟨K', rfl, h3, hbad⟩
    omega
  -- `4 <= K.card`
  have hK4 : 4 ≤ K.card := by
    by_contra hlt4
    have hKeq3 : K.card = 3 := by omega
    have hed := bipEdgesIn_le_two_of_card_three G K hKeq3
    obtain ⟨p, hp, q, hq, hpq, htopK⟩ := exists_top2_eq (u := u) (by omega : 2 ≤ K.card)
    have hsub : ({p, q} : Finset (Fin a ⊕ Fin b)) ⊆ K := by
      intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption
    have hrest_ne : (K \ {p, q}).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro hemp
      have hcard := Finset.card_sdiff_of_subset hsub
      rw [hemp, Finset.card_empty, Finset.card_pair hpq] at hcard; omega
    obtain ⟨z, hz⟩ := hrest_ne
    have hsumK : ∑ v ∈ K, u v = (∑ v ∈ K \ {p, q}, u v) + (u p + u q) := by
      rw [← Finset.sum_pair hpq, ← Finset.sum_union Finset.sdiff_disjoint,
        Finset.sdiff_union_of_subset hsub]
    have hz_le : u z ≤ ∑ v ∈ K \ {p, q}, u v := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hz
    have hzm : u_min ≤ u z := humin z
    have hphi_ge : u_min ≤ phi2 K u := by unfold phi2; rw [hsumK, htopK]; omega
    have hD2 : D * bipEdgesIn G K ≤ 2 * D := by
      calc D * bipEdgesIn G K ≤ D * 2 := Nat.mul_le_mul_left D hed
        _ = 2 * D := Nat.mul_comm _ _
    omega
  -- `∀ v ∈ K, u_min < D * d_K(v)`
  have hdeg : ∀ v ∈ K, u_min < D * (K.filter (G.Adj v)).card := by
    intro v hv
    have hK'eq : K \ {v} = K.erase v := by
      ext z; simp [Finset.mem_sdiff, Finset.mem_erase, and_comm]
    have hK'card : (K \ {v}).card = K.card - 1 := by
      rw [hK'eq]; exact Finset.card_erase_of_mem hv
    have hmin' := hmin (K \ {v}) (by omega) (by omega)
    have hphi' := phi2_sdiff_add_le (K := K) (E := {v}) (u := u) (u_min := u_min)
      (Finset.singleton_subset_iff.mpr hv) (by omega) (fun w _ => humin w)
    rw [Finset.card_singleton, one_mul] at hphi'
    have hed := bipEdgesIn_erase G hbip K v hv
    rw [← hK'eq] at hed
    rw [hed, Nat.mul_add] at hKlt
    omega
  -- No separating cut `S subseteq K` of size `<= 2`
  have hno_cut : ∀ S : Finset (Fin a ⊕ Fin b), S ⊆ K → S.card ≤ 2 →
      (G.induce ((K \ S : Finset (Fin a ⊕ Fin b)) : Set (Fin a ⊕ Fin b))).Connected := by
    intro S hSK hSc
    by_contra hnc
    have hKS_ne : (K \ S).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset hSK]; omega
    obtain ⟨A, B, hAne, hBne, hdisjAB, hdisjAS, hdisjBS, hun, hnoEdge⟩ :=
      split_of_not_connected G K S hSK hKS_ne hnc
    let K1 := A ∪ S
    let K2 := B ∪ S
    have hK1_3 : 3 ≤ K1.card := by
      obtain ⟨v, hv⟩ := hAne
      have hvK : v ∈ K := by rw [← hun]; exact Finset.mem_union_left _ (Finset.mem_union_left _ hv)
      have hdv := hdeg v hvK
      have hd3 : 3 ≤ (K.filter (G.Adj v)).card := by
        by_contra hlt3
        have : D * (K.filter (G.Adj v)).card ≤ 2 * D := by
          calc D * (K.filter (G.Adj v)).card ≤ D * 2 := Nat.mul_le_mul_left D (by omega)
            _ = 2 * D := Nat.mul_comm _ _
        omega
      have hsubN : K.filter (G.Adj v) ⊆ K1 := by
        intro w hw; rw [Finset.mem_filter] at hw
        have hw' := hw.1; rw [← hun] at hw'
        simp only [K1, Finset.mem_union] at hw' ⊢
        rcases hw' with (hwA | hwB) | hwS
        · left; exact hwA
        · exact absurd hw.2 (hnoEdge v hv w hwB)
        · right; exact hwS
      exact le_trans hd3 (Finset.card_le_card hsubN)
    have hK2_3 : 3 ≤ K2.card := by
      obtain ⟨v, hv⟩ := hBne
      have hvK : v ∈ K := by rw [← hun]; exact Finset.mem_union_left _ (Finset.mem_union_right _ hv)
      have hdv := hdeg v hvK
      have hd3 : 3 ≤ (K.filter (G.Adj v)).card := by
        by_contra hlt3
        have : D * (K.filter (G.Adj v)).card ≤ 2 * D := by
          calc D * (K.filter (G.Adj v)).card ≤ D * 2 := Nat.mul_le_mul_left D (by omega)
            _ = 2 * D := Nat.mul_comm _ _
        omega
      have hsubN : K.filter (G.Adj v) ⊆ K2 := by
        intro w hw; rw [Finset.mem_filter] at hw
        have hw' := hw.1; rw [← hun] at hw'
        simp only [K2, Finset.mem_union] at hw' ⊢
        rcases hw' with (hwA | hwB) | hwS
        · exact absurd hw.2.symm (hnoEdge w hwA v hv)
        · left; exact hwB
        · right; exact hwS
      exact le_trans hd3 (Finset.card_le_card hsubN)
    have hKcard_sum : K.card = A.card + B.card + S.card := by
      rw [← hun, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisjAS, hdisjBS⟩),
        Finset.card_union_of_disjoint hdisjAB]
    have hK1_lt : K1.card < K.card := by
      rw [Finset.card_union_of_disjoint hdisjAS]; have := hBne.card_pos; omega
    have hK2_lt : K2.card < K.card := by
      rw [Finset.card_union_of_disjoint hdisjBS]; have := hAne.card_pos; omega
    have hmin1 := hmin K1 hK1_3 hK1_lt
    have hmin2 := hmin K2 hK2_3 hK2_lt
    have hsup := phi2_cut_superadd (u := u) hSc hdisjAB hdisjAS hdisjBS hun hAne hBne
      (by dsimp only [K1] at hK1_3; omega) (by dsimp only [K2] at hK2_3; omega)
    have hed_le : bipEdgesIn G K ≤ bipEdgesIn G K1 + bipEdgesIn G K2 := by
      let EK := Finset.univ.filter fun p : Fin a × Fin b =>
        Sum.inl p.1 ∈ K ∧ Sum.inr p.2 ∈ K ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)
      let E1 := Finset.univ.filter fun p : Fin a × Fin b =>
        Sum.inl p.1 ∈ K1 ∧ Sum.inr p.2 ∈ K1 ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)
      let E2 := Finset.univ.filter fun p : Fin a × Fin b =>
        Sum.inl p.1 ∈ K2 ∧ Sum.inr p.2 ∈ K2 ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)
      have hsubE : EK ⊆ E1 ∪ E2 := by
        intro p hp; simp only [EK, E1, E2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        have h1 := hp.1; have h2 := hp.2.1; rw [← hun] at h1 h2
        simp only [K1, K2, Finset.mem_union] at h1 h2 ⊢
        rcases h1 with (h1A | h1B) | h1S <;> rcases h2 with (h2A | h2B) | h2S
        · left; exact ⟨Or.inl h1A, Or.inl h2A, hp.2.2⟩
        · exact absurd hp.2.2 (hnoEdge _ h1A _ h2B)
        · left; exact ⟨Or.inl h1A, Or.inr h2S, hp.2.2⟩
        · exact absurd hp.2.2.symm (hnoEdge _ h2A _ h1B)
        · right; exact ⟨Or.inl h1B, Or.inl h2B, hp.2.2⟩
        · right; exact ⟨Or.inl h1B, Or.inr h2S, hp.2.2⟩
        · left; exact ⟨Or.inr h1S, Or.inl h2A, hp.2.2⟩
        · right; exact ⟨Or.inr h1S, Or.inl h2B, hp.2.2⟩
        · left; exact ⟨Or.inr h1S, Or.inr h2S, hp.2.2⟩
      exact le_trans (Finset.card_le_card hsubE) (Finset.card_union_le E1 E2)
    have hD_le : D * bipEdgesIn G K ≤ D * bipEdgesIn G K1 + D * bipEdgesIn G K2 := by
      rw [← Nat.mul_add]; exact Nat.mul_le_mul_left D hed_le
    change phi2 K1 u + phi2 K2 u ≤ phi2 K u at hsup
    omega
  -- Translate `hno_cut` into the three connectivity statements!
  refine ⟨K, hK4, ?_, ?_, ?_, hKlt, hdeg⟩
  · -- 0-cut: `(G.induce K).Connected`
    have hc0 := hno_cut ∅ (Finset.empty_subset K) (by simp)
    have hset : ((K \ ∅ : Finset (Fin a ⊕ Fin b)) : Set (Fin a ⊕ Fin b)) = (K : Set (Fin a ⊕ Fin b)) := by simp
    rwa [hset] at hc0
  · -- 1-cut
    intro x
    have hc1 := hno_cut {x.val} (Finset.singleton_subset_iff.mpr x.property) (by simp)
    have hne1 : Nonempty {z : (K : Set (Fin a ⊕ Fin b)) | z ≠ x} := by
      have hpos : 0 < (K \ {x.val}).card := by
        rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr x.property), Finset.card_singleton]; omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hw
      exact ⟨⟨⟨w, hw.1⟩, fun h => hw.2 (congrArg Subtype.val h)⟩⟩
    refine ⟨fun u1 u2 => ?_⟩
    have hu1 : u1.val.val ∈ K \ {x.val} :=
      Finset.mem_sdiff.mpr ⟨u1.val.property, fun h => u1.property (Subtype.ext (Finset.mem_singleton.mp h))⟩
    have hu2 : u2.val.val ∈ K \ {x.val} :=
      Finset.mem_sdiff.mpr ⟨u2.val.property, fun h => u2.property (Subtype.ext (Finset.mem_singleton.mp h))⟩
    obtain ⟨w⟩ := hc1.preconnected ⟨u1.val.val, hu1⟩ ⟨u2.val.val, hu2⟩
    let liftHom : (G.induce ((K \ {x.val} : Finset (Fin a ⊕ Fin b)) : Set (Fin a ⊕ Fin b))) →g
        ((G.induce (K : Set (Fin a ⊕ Fin b))).induce {z | z ≠ x}) :=
      { toFun := fun v => ⟨⟨v.val, (Finset.mem_sdiff.mp v.property).1⟩,
          fun h => (Finset.mem_sdiff.mp v.property).2 (Finset.mem_singleton.mpr (congrArg Subtype.val h))⟩
        map_rel' := fun h => h }
    exact ⟨w.map liftHom⟩
  · -- 2-cut
    intro x y _hxy
    have hc2 := hno_cut {x.val, y.val}
      (by intro z hz; simp at hz; rcases hz with rfl | rfl; exact x.property; exact y.property)
      (le_trans (Finset.card_insert_le _ _) (by simp))
    have hne2 : Nonempty {z : (K : Set (Fin a ⊕ Fin b)) | z ≠ x ∧ z ≠ y} := by
      have hsub2 : ({x.val, y.val} : Finset (Fin a ⊕ Fin b)) ⊆ K := by
        intro z hz; simp at hz; rcases hz with rfl | rfl; exact x.property; exact y.property
      have hle2 : ({x.val, y.val} : Finset (Fin a ⊕ Fin b)).card ≤ 2 :=
        le_trans (Finset.card_insert_le _ _) (by simp)
      have hpos : 0 < (K \ {x.val, y.val}).card := by rw [Finset.card_sdiff_of_subset hsub2]; omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hw
      exact ⟨⟨⟨w, hw.1⟩, ⟨fun h => hw.2 (Or.inl (congrArg Subtype.val h)),
        fun h => hw.2 (Or.inr (congrArg Subtype.val h))⟩⟩⟩
    refine ⟨fun u1 u2 => ?_⟩
    have hu1 : u1.val.val ∈ K \ {x.val, y.val} :=
      Finset.mem_sdiff.mpr ⟨u1.val.property, fun h => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h1 | h2
        · exact u1.property.1 (Subtype.ext h1)
        · exact u1.property.2 (Subtype.ext h2)⟩
    have hu2 : u2.val.val ∈ K \ {x.val, y.val} :=
      Finset.mem_sdiff.mpr ⟨u2.val.property, fun h => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h1 | h2
        · exact u2.property.1 (Subtype.ext h1)
        · exact u2.property.2 (Subtype.ext h2)⟩
    obtain ⟨w⟩ := hc2.preconnected ⟨u1.val.val, hu1⟩ ⟨u2.val.val, hu2⟩
    let liftHom : (G.induce ((K \ {x.val, y.val} : Finset (Fin a ⊕ Fin b)) : Set (Fin a ⊕ Fin b))) →g
        ((G.induce (K : Set (Fin a ⊕ Fin b))).induce {z | z ≠ x ∧ z ≠ y}) :=
      { toFun := fun v => ⟨⟨v.val, (Finset.mem_sdiff.mp v.property).1⟩,
          ⟨fun h => (Finset.mem_sdiff.mp v.property).2 (by rw [congrArg Subtype.val h]; exact Finset.mem_insert_self _ _),
           fun h => (Finset.mem_sdiff.mp v.property).2 (by rw [congrArg Subtype.val h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩⟩
        map_rel' := fun h => h }
    exact ⟨w.map liftHom⟩

/-- Part (b): Exact Top-2 Cancellation under single-cycle exception deletion (`<= 1` neighbor in `E`). -/
theorem top2_exact_cancel (D a b u_min : ℕ) (hD : 1 ≤ D) (huminD : 2 * D ≤ u_min)
    (G : SimpleGraph (Fin a ⊕ Fin b))
    (hbip : ∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (u : Fin a ⊕ Fin b → ℕ) (K E : Finset (Fin a ⊕ Fin b))
    (hEK : E ⊆ K) (hK'3 : 3 ≤ (K \ E).card) (humin : ∀ v ∈ K, u_min ≤ u v)
    (heps1 : ∀ v ∈ K, (E.filter (G.Adj v)).card ≤ 1)
    (hKlt : phi2 K u < D * bipEdgesIn G K) :
    phi2 (K \ E) (fun v => u v - D) < D * bipEdgesIn G (K \ E) := by
  let K' := K \ E
  let n1 := K'.card
  have hn1_3 : 3 ≤ n1 := hK'3
  let e := E.card
  -- Relation `phi2 K' (u - D) + (n1 - 2) * D = phi2 K' u`
  have hphi_shift : phi2 K' (fun v => u v - D) + (n1 - 2) * D = phi2 K' u := by
    have huD : ∀ v ∈ K', D ≤ u v := fun v hv => le_trans (by omega) (humin v (Finset.sdiff_subset hv))
    have hsum_sub : (∑ v ∈ K', (u v - D)) + n1 * D = ∑ v ∈ K', u v := by
      calc (∑ v ∈ K', (u v - D)) + n1 * D
          = (∑ v ∈ K', (u v - D)) + ∑ _v ∈ K', D := by simp [n1]
        _ = ∑ v ∈ K', (u v - D + D) := (Finset.sum_add_distrib).symm
        _ = ∑ v ∈ K', u v := Finset.sum_congr rfl (fun v hv => Nat.sub_add_cancel (huD v hv))
    have htop_sub : top2 K' (fun v => u v - D) + 2 * D = top2 K' u := by
      obtain ⟨x1, hx1, y1, hy1, hxy1, h1⟩ := exists_top2_eq (S := K') (u := fun v => u v - D) (by omega)
      obtain ⟨x2, hx2, y2, hy2, hxy2, h2⟩ := exists_top2_eq (S := K') (u := u) (by omega)
      have hle1 : u x1 - D + (u y1 - D) + 2 * D ≤ top2 K' u := by
        have hx := huD x1 hx1; have hy := huD y1 hy1
        have := add_le_top2 (u := u) hx1 hy1 hxy1; omega
      have hle2 : u x2 - D + (u y2 - D) ≤ top2 K' (fun v => u v - D) :=
        add_le_top2 (u := fun v => u v - D) hx2 hy2 hxy2
      have hx := huD x2 hx2; have hy := huD y2 hy2
      omega
    have htop1 := top2_le_sum (S := K') (u := fun v => u v - D)
    have htop2 := top2_le_sum (S := K') (u := u)
    have hmul : (n1 - 2) * D + 2 * D = n1 * D := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    unfold phi2; dsimp only at *; omega
  -- Edge decomposition `bipEdgesIn G K = bipEdgesIn G K' + e_EE + e_EK'`
  let EK := Finset.univ.filter fun p : Fin a × Fin b =>
    Sum.inl p.1 ∈ K ∧ Sum.inr p.2 ∈ K ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)
  let EK' := Finset.univ.filter fun p : Fin a × Fin b =>
    Sum.inl p.1 ∈ K' ∧ Sum.inr p.2 ∈ K' ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)
  let EEE := Finset.univ.filter fun p : Fin a × Fin b =>
    Sum.inl p.1 ∈ E ∧ Sum.inr p.2 ∈ E ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)
  let E12 := Finset.univ.filter fun p : Fin a × Fin b =>
    Sum.inl p.1 ∈ E ∧ Sum.inr p.2 ∈ K' ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)
  let E21 := Finset.univ.filter fun p : Fin a × Fin b =>
    Sum.inl p.1 ∈ K' ∧ Sum.inr p.2 ∈ E ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)
  have hsubE : EK ⊆ EK' ∪ EEE ∪ E12 ∪ E21 := by
    intro p hp; simp only [EK, EK', EEE, E12, E21, K', Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_sdiff] at hp ⊢
    by_cases h1 : Sum.inl p.1 ∈ E <;> by_cases h2 : Sum.inr p.2 ∈ E
    · left; left; right; exact ⟨h1, h2, hp.2.2⟩
    · left; right; exact ⟨h1, ⟨hp.2.1, h2⟩, hp.2.2⟩
    · right; exact ⟨⟨hp.1, h1⟩, h2, hp.2.2⟩
    · left; left; left; exact ⟨⟨hp.1, h1⟩, ⟨hp.2.1, h2⟩, hp.2.2⟩
  have hed_split : bipEdgesIn G K ≤ bipEdgesIn G K' + EEE.card + (E12.card + E21.card) := by
    have h1 := Finset.card_le_card hsubE
    have h2 := Finset.card_union_le (EK' ∪ EEE ∪ E12) E21
    have h3 := Finset.card_union_le (EK' ∪ EEE) E12
    have h4 := Finset.card_union_le EK' EEE
    change EK.card ≤ EK'.card + EEE.card + (E12.card + E21.card)
    omega
  -- Bound `E12.card + E21.card <= n1`
  have hE12_21 : E12.card + E21.card ≤ n1 := by
    let Ecross := E12 ∪ E21
    have hdisj12 : Disjoint E12 E21 := by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      simp only [E12, E21, K', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff] at hp1 hp2
      exact hp2.1.2 hp1.1
    have hcard_eq : Ecross.card = E12.card + E21.card := Finset.card_union_of_disjoint hdisj12
    rw [← hcard_eq]
    -- Map each `(x, y) in E12 ∪ E21` to its unique endpoint in `K'` (injective by `heps1`!)
    refine Finset.card_le_card_of_injOn
      (fun p : Fin a × Fin b => if Sum.inl p.1 ∈ K' then Sum.inl p.1 else Sum.inr p.2) ?_ ?_
    · intro p hp; dsimp only; rw [Finset.mem_coe, Finset.mem_union] at hp
      rcases hp with h12 | h21
      · simp only [E12, K', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff] at h12
        rw [if_neg (fun hc => (Finset.mem_sdiff.mp hc).2 h12.1)]
        exact Finset.mem_coe.mpr (Finset.mem_sdiff.mpr h12.2.1)
      · simp only [E21, Finset.mem_filter, Finset.mem_univ, true_and] at h21
        rw [if_pos h21.1]; exact Finset.mem_coe.mpr h21.1
    · intro p1 hp1 p2 hp2 heq
      dsimp only at heq
      rw [Finset.mem_coe, Finset.mem_union] at hp1 hp2
      rcases hp1 with h1 | h1 <;> rcases hp2 with h2 | h2
      · simp only [E12, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        have hn1 : Sum.inl p1.1 ∉ K' := fun hc => (Finset.mem_sdiff.mp hc).2 h1.1
        have hn2 : Sum.inl p2.1 ∉ K' := fun hc => (Finset.mem_sdiff.mp hc).2 h2.1
        rw [if_neg hn1, if_neg hn2] at heq
        have hy : p1.2 = p2.2 := Sum.inr.inj heq
        have hle1 := heps1 (Sum.inr p1.2) (Finset.sdiff_subset h1.2.1)
        have hm1 : Sum.inl p1.1 ∈ E.filter (G.Adj (Sum.inr p1.2)) :=
          Finset.mem_filter.mpr ⟨h1.1, h1.2.2.symm⟩
        have hm2 : Sum.inl p2.1 ∈ E.filter (G.Adj (Sum.inr p1.2)) :=
          Finset.mem_filter.mpr ⟨h2.1, hy ▸ h2.2.2.symm⟩
        have hxeq : Sum.inl p1.1 = Sum.inl p2.1 :=
          Finset.card_le_one.mp hle1 _ hm1 _ hm2
        exact Prod.ext (Sum.inl.inj hxeq) hy
      · simp only [E12, E21, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        have hn1 : Sum.inl p1.1 ∉ K' := fun hc => (Finset.mem_sdiff.mp hc).2 h1.1
        rw [if_neg hn1, if_pos h2.1] at heq; cases heq
      · simp only [E12, E21, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        have hn2 : Sum.inl p2.1 ∉ K' := fun hc => (Finset.mem_sdiff.mp hc).2 h2.1
        rw [if_pos h1.1, if_neg hn2] at heq; cases heq
      · simp only [E21, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        rw [if_pos h1.1, if_pos h2.1] at heq
        have hx : p1.1 = p2.1 := Sum.inl.inj heq
        have hle1 := heps1 (Sum.inl p1.1) (Finset.sdiff_subset h1.1)
        have hm1 : Sum.inr p1.2 ∈ E.filter (G.Adj (Sum.inl p1.1)) :=
          Finset.mem_filter.mpr ⟨h1.2.1, h1.2.2⟩
        have hm2 : Sum.inr p2.2 ∈ E.filter (G.Adj (Sum.inl p1.1)) :=
          Finset.mem_filter.mpr ⟨h2.2.1, hx ▸ h2.2.2⟩
        have hyeq : Sum.inr p1.2 = Sum.inr p2.2 :=
          Finset.card_le_one.mp hle1 _ hm1 _ hm2
        exact Prod.ext hx (Sum.inr.inj hyeq)
  -- Bound `2 * EEE.card <= e`
  have hEEE : 2 * EEE.card ≤ e := by
    have hL : EEE.card ≤ (E.filter (fun v => v.isLeft)).card := by
      refine Finset.card_le_card_of_injOn (fun p : Fin a × Fin b => Sum.inl p.1) ?_ ?_
      · intro p hp; simp only [EEE, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact ⟨hp.1, rfl⟩
      · intro p1 hp1 p2 hp2 heq
        simp only [EEE, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
        have hx : p1.1 = p2.1 := Sum.inl.inj heq
        have hle1 := heps1 (Sum.inl p1.1) (hEK hp1.1)
        have hm1 : Sum.inr p1.2 ∈ E.filter (G.Adj (Sum.inl p1.1)) :=
          Finset.mem_filter.mpr ⟨hp1.2.1, hp1.2.2⟩
        have hm2 : Sum.inr p2.2 ∈ E.filter (G.Adj (Sum.inl p1.1)) :=
          Finset.mem_filter.mpr ⟨hp2.2.1, hx ▸ hp2.2.2⟩
        exact Prod.ext hx (Sum.inr.inj (Finset.card_le_one.mp hle1 _ hm1 _ hm2))
    have hR : EEE.card ≤ (E.filter (fun v => !v.isLeft)).card := by
      refine Finset.card_le_card_of_injOn (fun p : Fin a × Fin b => Sum.inr p.2) ?_ ?_
      · intro p hp; simp only [EEE, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact ⟨hp.2.1, rfl⟩
      · intro p1 hp1 p2 hp2 heq
        simp only [EEE, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
        have hy : p1.2 = p2.2 := Sum.inr.inj heq
        have hle1 := heps1 (Sum.inr p1.2) (hEK hp1.2.1)
        have hm1 : Sum.inl p1.1 ∈ E.filter (G.Adj (Sum.inr p1.2)) :=
          Finset.mem_filter.mpr ⟨hp1.1, hp1.2.2.symm⟩
        have hm2 : Sum.inl p2.1 ∈ E.filter (G.Adj (Sum.inr p1.2)) :=
          Finset.mem_filter.mpr ⟨hp2.1, hy ▸ hp2.2.2.symm⟩
        exact Prod.ext (Sum.inl.inj (Finset.card_le_one.mp hle1 _ hm1 _ hm2)) hy
    have hpart : (E.filter (fun v => v.isLeft)).card + (E.filter (fun v => !v.isLeft)).card = e := by
      have hdisj : Disjoint (E.filter (fun v => v.isLeft)) (E.filter (fun v => !v.isLeft)) := by
        rw [Finset.disjoint_left]; intro v h1 h2
        simp only [Finset.mem_filter] at h1 h2; rw [h1.2] at h2; simp at h2
      have hun : E.filter (fun v => v.isLeft) ∪ E.filter (fun v => !v.isLeft) = E := by
        ext v; simp only [Finset.mem_union, Finset.mem_filter]
        cases hv : v.isLeft <;> simp
      rw [← Finset.card_union_of_disjoint hdisj, hun]
    omega
  -- Combine with `phi2 K' u + e * u_min <= phi2 K u`!
  have hphi_drop : phi2 K' u + e * u_min ≤ phi2 K u :=
    phi2_sdiff_add_le (K := K) (E := E) (u := u) (u_min := u_min) hEK (by omega) humin
  have he_cases : e = 0 ∨ e = 1 ∨ 2 ≤ e := by omega
  rcases he_cases with he0 | he1 | he2
  · -- `e = 0`: `EEE.card = 0`, `E12.card + E21.card = 0`!
    have hEemp : E = ∅ := Finset.card_eq_zero.mp he0
    have hK'eq : K' = K := by simp [K', hEemp]
    change phi2 K' (fun v => u v - D) < D * bipEdgesIn G K'
    rw [hK'eq] at hphi_shift ⊢; omega
  · -- `e = 1`: `EEE.card = 0`, `E12.card + E21.card <= n1`!
    have hEEE0 : EEE.card = 0 := by omega
    have hed1 : bipEdgesIn G K ≤ bipEdgesIn G K' + n1 := by omega
    have hD1 : D * bipEdgesIn G K ≤ D * bipEdgesIn G K' + D * n1 := by
      rw [← Nat.mul_add]; exact Nat.mul_le_mul_left D hed1
    have hmul : (n1 - 2) * D + 2 * D = n1 * D := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have hcomm : D * n1 = n1 * D := Nat.mul_comm _ _
    rw [he1, one_mul] at hphi_drop
    change phi2 K' (fun v => u v - D) < D * bipEdgesIn G K'
    omega
  · -- `e >= 2`: `2 * D * (EEE.card + E12.card + E21.card) <= e * D + 2 * n1 * D`
    have hed2 : 2 * bipEdgesIn G K ≤ 2 * bipEdgesIn G K' + e + 2 * n1 := by omega
    have hD2 : D * (2 * bipEdgesIn G K) ≤ D * (2 * bipEdgesIn G K' + e + 2 * n1) :=
      Nat.mul_le_mul_left D hed2
    have hmul1 : (n1 - 2) * D + 2 * D = n1 * D := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have hmul2 : e * (2 * D) ≤ e * u_min := Nat.mul_le_mul_left e huminD
    have hmul3 : 2 * (2 * D) ≤ e * (2 * D) := Nat.mul_le_mul_right (2 * D) he2
    have hring1 : D * (2 * bipEdgesIn G K) = 2 * (D * bipEdgesIn G K) := by ring
    have hring2 : D * (2 * bipEdgesIn G K' + e + 2 * n1) =
        2 * (D * bipEdgesIn G K') + e * D + 2 * (n1 * D) := by ring
    have hring3 : e * (2 * D) = 2 * (e * D) := by ring
    rw [hring1, hring2] at hD2
    rw [hring3] at hmul2 hmul3
    change phi2 K' (fun v => u v - D) < D * bipEdgesIn G K'
    omega

end Erdos556EvenH4H3H3

theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H3_R1.H3 :=
  ⟨fun D a b u_min hD huminD hab G hbip u humin hlt =>
     Erdos556EvenH4H3H3.top2_core_exists D a b u_min hD huminD hab G hbip u humin hlt,
   fun D a b u_min hD huminD G hbip u K E hEK hK'3 humin heps1 hKlt =>
     Erdos556EvenH4H3H3.top2_exact_cancel D a b u_min hD huminD G hbip u K E hEK hK'3 humin heps1 hKlt⟩
