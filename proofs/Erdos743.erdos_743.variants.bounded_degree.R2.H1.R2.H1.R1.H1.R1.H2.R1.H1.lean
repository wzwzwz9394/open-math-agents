import OMAReductions.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open Finset SimpleGraph
open scoped Classical

namespace OMA.P_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2_H1_R1_H1_R1_H2_R1_H1

/- First embed the vertices of degree at least three. An exponential sum
controls how many of their neighbors a host vertex can miss. Extend to
a bijection and swap vertices of degree at most two to remove bad edges. -/

private lemma numerical_budget {n b s p t : ℝ}
    (hb : 0 ≤ b) (hbs : 9 * b ≤ n) (hp : 0 ≤ p) (hps : p ≤ 2 * s - n)
    (ht : t ≤ 2 * p) (hs : 0 < s - b) :
    2 * b + min (2 * b) t + (b / (s - b)) * (s + p - t) ≤
      s - (n - 9 * b) / 2 := by
  let q := b / (s - b)
  have hq₀ : 0 ≤ q := div_nonneg hb hs.le
  have hq : q * (s - b) = b := div_mul_cancel₀ b hs.ne'
  have hq₂ : q ≤ 1 / 2 := (div_le_iff₀ hs).2 (by linarith)
  let u := min (2 * b) t
  have hu : u ≤ t := min_le_right _ _
  have hb₁ : 2 * b + u + q * (s + p - t) ≤
      2 * b + (1 - q) * u + q * (s + p) := by nlinarith [mul_nonneg hq₀ (sub_nonneg.mpr hu)]
  change 2 * b + u + q * (s + p - t) ≤ _
  apply hb₁.trans
  by_cases h : b ≤ 2 * s - n
  · have hu' : u ≤ 2*b := min_le_left _ _
    have h1 := mul_le_mul_of_nonneg_left hu' (show 0 ≤ 1 - q by linarith)
    have h2 := mul_le_mul_of_nonneg_left hps hq₀
    have h3 := mul_nonneg (show 0 ≤ 1 - 2*q by linarith)
      (show 0 ≤ s - (n + b) / 2 by linarith)
    nlinarith
  · have hu' : u ≤ 2 * p := hu.trans ht
    have h1 := mul_le_mul_of_nonneg_left hu' (show 0 ≤ 1 - q by linarith)
    have h2 := mul_le_mul_of_nonneg_left hps (show 0 ≤ 2 - q by linarith)
    have h3 := mul_nonneg (show 0 ≤ 3 - 2*q by linarith)
      (show 0 ≤ (n + b) / 2 - s by linarith)
    nlinarith

private lemma pick_extension {V : Type*} [Fintype V] {S : Finset V}
    (hS : S.Nonempty) (bad : V → V → Prop) (L : V → ℝ)
    {q lam w ε : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1) (he : 0 ≤ ε) (he₁ : ε ≤ 1)
    (hlw : 0 ≤ lam * w) (hlw' : lam * w ≤ ε)
    (hbad : ∀ a, ((S.filter (bad a)).card : ℝ) ≤ q * S.card) :
    ∃ x ∈ S, ∑ a, Real.exp (lam * (L a + if bad a x then w else 0)) ≤
      Real.exp (lam * w * (q + ε)) * ∑ a, Real.exp (lam * L a) := by
  have hminor : Real.exp (lam * w) - 1 ≤ lam * w * (1 + ε) := by
    have h := Real.abs_exp_sub_one_sub_id_le
      (show |lam * w| ≤ 1 by rw [abs_of_nonneg hlw]; linarith)
    have hsq := mul_le_mul_of_nonneg_left hlw' hlw
    nlinarith [(abs_le.mp h).2]
  have hmajor : 1 + q * (Real.exp (lam * w) - 1) ≤ Real.exp (lam * w * (q + ε)) := by
    have h := mul_le_mul_of_nonneg_left hminor hq
    have h' := mul_le_mul_of_nonneg_right hq₁ (mul_nonneg hlw he)
    have ha : 0 ≤ lam * w * (q + ε) := mul_nonneg hlw (add_nonneg hq he)
    nlinarith [Real.add_one_le_exp (lam * w * (q + ε))]
  apply exists_le_of_sum_le hS
  rw [sum_comm]
  calc
    _ ≤ ∑ a : V, (S.card : ℝ) *
        (Real.exp (lam * w * (q + ε)) * Real.exp (lam * L a)) := by
      apply sum_le_sum
      intro a _
      have hsplit : (∑ x ∈ S, Real.exp (lam * (L a + if bad a x then w else 0))) =
          Real.exp (lam * L a) *
            ((S.card : ℝ) + (S.filter (bad a)).card * (Real.exp (lam * w) - 1)) := by
        calc
          _ = ∑ x ∈ S, (Real.exp (lam * L a) +
              if bad a x then Real.exp (lam * L a) * (Real.exp (lam * w) - 1) else 0) := by
            apply sum_congr rfl
            intro x _
            by_cases h : bad a x <;> simp [h, mul_add, Real.exp_add] <;> ring
          _ = _ := by
            rw [sum_add_distrib, ← sum_filter, sum_const, sum_const]
            simp only [nsmul_eq_mul]
            ring

      rw [hsplit]
      have hex : 0 ≤ Real.exp (lam * w) - 1 := by linarith [Real.one_le_exp hlw]
      have h := mul_le_mul_of_nonneg_right (hbad a) hex
      have h' := mul_le_mul_of_nonneg_left hmajor (show 0 ≤ (S.card : ℝ) by positivity)
      have hf : (S.card : ℝ) + (S.filter (bad a)).card * (Real.exp (lam * w) - 1) ≤
          (S.card : ℝ) * Real.exp (lam * w * (q + ε)) := by linarith
      calc
        _ ≤ Real.exp (lam * L a) * ((S.card : ℝ) * Real.exp (lam * w * (q + ε))) :=
          mul_le_mul_of_nonneg_left hf (Real.exp_nonneg _)
        _ = _ := by ring
    _ = _ := by simp [mul_sum, mul_assoc]

private lemma rooted_order {n : ℕ} (T : SimpleGraph (Fin n)) (hT : T.IsTree)
    (root : Fin n) :
    ∃ (par : Fin n → Fin n) (level : Fin n → ℕ),
      level root = 0 ∧
      (∀ u, u ≠ root → T.Adj u (par u) ∧ level u = level (par u) + 1) ∧
      (∀ u v, T.Adj u v → (par u = v ∧ level u = level v + 1) ∨
        (par v = u ∧ level v = level u + 1)) := by
  choose p hp hp_uniq using (fun v : Fin n => hT.existsUnique_path v root)
  let par : Fin n → Fin n := fun v => (p v).snd
  have hp_root : p root = Walk.nil := (hp_uniq root Walk.nil Walk.IsPath.nil).symm
  have hpar_adj : ∀ v : Fin n, v ≠ root → T.Adj v (par v) := fun v hv =>
    (p v).adj_snd (Walk.not_nil_of_ne hv)
  have hchild {u v : Fin n} (h : T.Adj u v) (hne : v ≠ par u) :
      par v = u ∧ (p v).length = (p u).length + 1 := by
    have hout : v ∉ (p u).support := fun hm =>
      hne (hT.isAcyclic.eq_snd_of_adj_start (hp u) h hm)
    have hc := (Walk.cons_isPath_iff h.symm (p u)).mpr ⟨hp u, hout⟩
    have heq : p v = Walk.cons h.symm (p u) := (hp_uniq v _ hc).symm
    simp [par, heq]
  have hdepth (v : Fin n) (hv : v ≠ root) : (p v).length = (p (par v)).length + 1 := by
    have hnil := Walk.not_nil_of_ne (p := p v) hv
    have he := (p v).cons_tail_eq hnil
    have hpath : (Walk.cons ((p v).adj_snd hnil) (p v).tail).IsPath := he.symm ▸ hp v
    have ht := hp_uniq (par v) (p v).tail ((Walk.cons_isPath_iff _ _).mp hpath).1
    conv_lhs => rw [← he]
    rw [Walk.length_cons, ht]
  refine ⟨par, fun v => (p v).length, by simp [hp_root], fun v hv => ⟨hpar_adj v hv, hdepth v hv⟩, ?_⟩
  intro u v huv
  by_cases h : v = par u
  · have hu : u ≠ root := by
      intro hu
      subst u
      have hv : v = root := by simpa [par, hp_root] using h
      exact huv.ne hv.symm
    exact Or.inl ⟨h.symm, h ▸ hdepth u hu⟩
  · exact Or.inr (hchild huv h)

private lemma neighbors_split {n : ℕ} (T : SimpleGraph (Fin n)) (L : Finset (Fin n))
    (par : Fin n → Fin n) (level : Fin n → ℕ)
    (hor : ∀ u v, T.Adj u v → (par u = v ∧ level u = level v + 1) ∨
        (par v = u ∧ level v = level u + 1)) :
    let I := fun v => L.filter (fun u => T.Adj v u ∧ level u < level v)
    let O := fun v => L.filter (fun u => T.Adj v u ∧ level v < level u)
    (∀ v, (L.filter (T.Adj v)).card = (I v).card + (O v).card) ∧
      (∑ v ∈ L, (I v).card) = ∑ v ∈ L, (O v).card := by
  dsimp only
  constructor
  · intro v
    rw [← card_union_of_disjoint]
    · congr 1
      ext u
      simp only [mem_filter, mem_union]
      constructor
      · intro ⟨hu, ha⟩
        rcases hor v u ha with h | h
        · exact Or.inl ⟨hu, ha, by omega⟩
        · exact Or.inr ⟨hu, ha, by omega⟩
      · rintro (⟨hu, ha, _⟩ | ⟨hu, ha, _⟩) <;> exact ⟨hu, ha⟩
    · rw [disjoint_filter]
      intro u _ h₁ h₂
      omega
  · simp only [card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    simp [T.adj_comm]

private lemma low_internal_count {n : ℕ} (T : SimpleGraph (Fin n))
    (root : Fin n) (par : Fin n → Fin n) (level : Fin n → ℕ)
    (hroot : level root = 0)
    (hpar : ∀ u, u ≠ root → T.Adj u (par u) ∧ level u = level (par u) + 1)
    (hor : ∀ u v, T.Adj u v → (par u = v ∧ level u = level v + 1) ∨
      (par v = u ∧ level v = level u + 1)) :
    let L := univ.filter fun v => T.degree v ≤ 2
    let P := univ.filter fun v => T.degree v = 2
    (∑ v ∈ L, (L.filter (T.Adj v)).card) ≤ 2 * P.card + 4 := by
  dsimp only
  let L := univ.filter fun v => T.degree v ≤ 2
  let P := univ.filter fun v => T.degree v = 2
  let O := fun v => L.filter (fun u => T.Adj v u ∧ level v < level u)
  have hs := neighbors_split T L par level hor
  have hOsub (v) : O v ⊆ T.neighborFinset v := fun u hu =>
    (mem_neighborFinset _ _ _).mpr ((mem_filter.mp hu).2.1)
  have hO (v) (hvL : v ∈ L) : (O v).card ≤ (if v ∈ P then 1 else 0) +
      (if v = root then 2 else 0) := by
    have hdeg : T.degree v ≤ 2 := (mem_filter.mp hvL).2
    by_cases hr : v = root
    · simpa [hr] using (card_le_card (hOsub v)).trans
        (show (T.neighborFinset v).card ≤ (if v ∈ P then 1 else 0) + 2 by
          rw [card_neighborFinset_eq_degree]; omega)
    · obtain ⟨hAdj, hdep⟩ := hpar v hr
      have hvpar : level (par v) < level v := by omega
      have hnot : par v ∉ O v := fun hm => by
        have ht := (mem_filter.mp hm).2.2
        omega
      have hm : par v ∈ T.neighborFinset v := (mem_neighborFinset _ _ _).mpr hAdj
      have hsub : insert (par v) (O v) ⊆ T.neighborFinset v := by
        intro w hw
        rcases mem_insert.mp hw with rfl | hw
        · exact hm
        · exact hOsub v hw
      have hc := card_le_card hsub
      rw [card_insert_of_notMem hnot, card_neighborFinset_eq_degree] at hc
      have hP : v ∈ P ↔ T.degree v = 2 := by simp [P]
      simp only [hr, if_false, add_zero, hP]
      split <;> omega
  have hsum := sum_le_sum (fun v hv => hO v hv)
  have hp : (∑ v ∈ L, if v ∈ P then 1 else 0) ≤ P.card := by
    rw [← sum_filter]
    simpa using card_le_card (show L.filter (· ∈ P) ⊆ P from fun v hv => (mem_filter.mp hv).2)
  have hrootSum : (∑ v ∈ L, if v = root then 2 else 0) ≤ 2 := by
    simp
    split <;> omega
  rw [sum_add_distrib] at hsum
  have hf := sum_congr (rfl : L = L) (fun v _ => hs.1 v)
  rw [sum_add_distrib, hs.2] at hf
  change (∑ v ∈ L, (L.filter (T.Adj v)).card) = (∑ v ∈ L, (O v).card) +
    (∑ v ∈ L, (O v).card) at hf
  change (∑ v ∈ L, (L.filter (T.Adj v)).card) ≤ 2 * P.card + 4
  omega

private noncomputable def halfLow {n : ℕ} (T : SimpleGraph (Fin n)) : Finset (Fin n) :=
  univ.filter fun u => T.degree u ≤ 2

private noncomputable def missing {n : ℕ} (G : SimpleGraph (Fin n)) (a : Fin n) : Finset (Fin n) :=
  univ.filter fun z => ¬ G.Adj a z

private lemma missing_bound {n : ℕ} (G : SimpleGraph (Fin n)) {b : ℝ}
    (hb : ∀ a, (n : ℝ) - G.degree a ≤ b) (a : Fin n) :
    ((missing G a).card : ℝ) ≤ b := by
  have he : missing G a = univ \ G.neighborFinset a := by ext; simp [missing]
  rw [he, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, Nat.cast_sub]
  · exact hb a
  · simpa using (card_le_card (subset_univ (G.neighborFinset a)))

private lemma missing_preimage {n : ℕ} (G : SimpleGraph (Fin n)) {f : Fin n → Fin n}
    {S : Finset (Fin n)} (hf : Set.InjOn f S) (a : Fin n) :
    (S.filter (fun z => ¬ G.Adj a (f z))).card ≤ (missing G a).card := by
  have hsub : (S.filter (fun z => ¬ G.Adj a (f z))).image f ⊆ missing G a := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
  have hc := card_le_card hsub
  rwa [card_image_of_injOn (hf.mono (fun _ h => (mem_filter.mp h).1))] at hc

private lemma switched_embedding {n : ℕ} (G T : SimpleGraph (Fin n)) {b : ℝ}
    (hb : ∀ a, (n : ℝ) - G.degree a ≤ b) (hbn : 9 * b < n)
    (u : Fin n → Fin n) (hu : Set.InjOn u (↑(univ \ halfLow T) : Set (Fin n)))
    (hU : ∀ x ∈ univ \ halfLow T, ∀ y ∈ univ \ halfLow T,
      T.Adj x y → G.Adj (u x) (u y))
    (hbudget : ∀ a, let L := halfLow T
      let H := univ \ L
      let t := ∑ x ∈ L, ((L.filter (T.Adj x)).card : ℝ)
      2*b + min (2*b) t +
        (∑ x ∈ H.filter (fun x => ¬ G.Adj a (u x)), ((L.filter (T.Adj x)).card : ℝ))
        < L.card) :
    ∃ f : Fin n → Fin n, Function.Injective f ∧ T.map f ≤ G := by
  let L := halfLow T
  let H := univ \ L
  let allowed := univ.filter (fun f : Equiv.Perm (Fin n) => ∀ x ∈ H, f x = u x)
  have hnonempty : allowed.Nonempty := by
    obtain ⟨g, hg⟩ := Finset.exists_equiv_extend_of_card_eq
      (α := Fin n) (t := (univ : Finset (Fin n))) (by simp)
      (subset_univ (H.image u)) hu
    let e := g.trans (Equiv.subtypeUnivEquiv (fun _ => mem_univ _))
    refine ⟨e, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    exact hg
  let good (f : Equiv.Perm (Fin n)) :=
    univ.filter fun xy : Fin n × Fin n => T.Adj xy.1 xy.2 ∧ G.Adj (f xy.1) (f xy.2)
  obtain ⟨f, hfa, hfmax⟩ := exists_max_image allowed (fun f => (good f).card) hnonempty
  have hfu (x) (hx : x ∈ H) : f x = u x := (mem_filter.mp hfa).2 x hx
  suffices he : ∀ x y, T.Adj x y → G.Adj (f x) (f y) by
    refine ⟨f, f.injective, ?_⟩
    rintro _ _ ⟨_, x, y, h, rfl, rfl⟩
    exact he x y h
  by_contra! h
  obtain ⟨x₀, z₀, ht, hg⟩ := h
  have hxz : x₀ ∈ L ∨ z₀ ∈ L := by
    by_contra! hn
    have hxH : x₀ ∈ H := mem_sdiff.mpr ⟨mem_univ _, hn.1⟩
    have hzH : z₀ ∈ H := mem_sdiff.mpr ⟨mem_univ _, hn.2⟩
    exact hg (by simpa only [hfu _ hxH, hfu _ hzH] using hU _ hxH _ hzH ht)
  have hbade : ∃ x ∈ L, ∃ z, T.Adj x z ∧ ¬ G.Adj (f x) (f z) := by
    rcases hxz with hx | hz
    · exact ⟨x₀, hx, z₀, ht, hg⟩
    · exact ⟨z₀, hz, x₀, ht.symm, fun e => hg e.symm⟩
  obtain ⟨x, hx, z, htxz, hgxz⟩ := hbade
  let A := (T.neighborFinset x).biUnion fun w => L.filter fun y => ¬ G.Adj (f w) (f y)
  let B := L.biUnion fun w => if G.Adj (f x) (f w) then ∅ else (L.filter (T.Adj w))
  let C := H.biUnion fun w => if G.Adj (f x) (f w) then ∅ else (L.filter (T.Adj w))
  have hA : (A.card : ℝ) ≤ 2*b := by
    have hx2 : T.degree x ≤ 2 := (mem_filter.mp hx).2
    calc
      _ ≤ ∑ w ∈ T.neighborFinset x, ((L.filter fun y => ¬ G.Adj (f w) (f y)).card : ℝ) := by
        exact_mod_cast card_biUnion_le
      _ ≤ ∑ _ ∈ T.neighborFinset x, b := by
        apply sum_le_sum
        intro w _
        have hc : ((L.filter fun y => ¬ G.Adj (f w) (f y)).card : ℝ) ≤
            (missing G (f w)).card := by exact_mod_cast missing_preimage G (f.injective.injOn (s := ↑L)) (f w)
        exact hc.trans (missing_bound G hb (f w))
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul, card_neighborFinset_eq_degree]
        have hb₀ : 0 ≤ b := (Nat.cast_nonneg _).trans (missing_bound G hb (f x))
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hx2) hb₀
  have hBraw : (B.card : ℝ) ≤ ∑ w ∈ L.filter (fun w => ¬ G.Adj (f x) (f w)),
      ((L.filter (T.Adj w)).card : ℝ) := by
    rw [sum_filter]
    exact_mod_cast (show B.card ≤ ∑ w ∈ L,
        if ¬ G.Adj (f x) (f w) then (L.filter (T.Adj w)).card else 0 by
      refine card_biUnion_le.trans (sum_le_sum fun w _ => ?_)
      by_cases hw : G.Adj (f x) (f w) <;> simp [hw])
  have hB : (B.card : ℝ) ≤ min (2*b) (∑ w ∈ L, ((L.filter (T.Adj w)).card : ℝ)) := by
    apply le_min
    · apply hBraw.trans
      calc
        _ ≤ ∑ _ ∈ L.filter (fun w => ¬ G.Adj (f x) (f w)), (2 : ℝ) := by
          apply sum_le_sum
          intro w hw
          have hwL := (mem_filter.mp hw).1
          have hw₂ : T.degree w ≤ 2 := (mem_filter.mp hwL).2
          have hs : L.filter (T.Adj w) ⊆ T.neighborFinset w :=
            fun a ha => (mem_neighborFinset _ _ _).mpr (mem_filter.mp ha).2
          exact_mod_cast (card_le_card hs).trans (by simpa using hw₂)
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul]
          have hh : ((L.filter fun w => ¬ G.Adj (f x) (f w)).card : ℝ) ≤
              (missing G (f x)).card := by
            exact_mod_cast missing_preimage G (f.injective.injOn (s := ↑L)) (f x)
          linarith [hh.trans (missing_bound G hb (f x))]
    · exact hBraw.trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _))
  have hC : (C.card : ℝ) ≤ ∑ w ∈ H.filter (fun w => ¬ G.Adj (f x) (u w)),
      ((L.filter (T.Adj w)).card : ℝ) := by
    rw [sum_filter]
    exact_mod_cast (show C.card ≤ ∑ w ∈ H,
        if ¬ G.Adj (f x) (u w) then (L.filter (T.Adj w)).card else 0 by
      refine card_biUnion_le.trans (sum_le_sum fun w hw => ?_)
      rw [hfu _ hw]
      by_cases hh : G.Adj (f x) (u w) <;> simp [hh])
  have hcard : (A ∪ B ∪ C).card < L.card := by
    have hbc : ((A ∪ B ∪ C).card : ℝ) ≤ (A.card : ℝ) + B.card + C.card := by
      exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
    have hd : ((A ∪ B ∪ C).card : ℝ) < L.card := by
      have hh := hbudget (f x)
      dsimp only at hh
      linarith
    exact_mod_cast hd
  obtain ⟨y, hy, hyavoid⟩ := exists_mem_notMem_of_card_lt_card hcard
  have hAy : ∀ w, T.Adj x w → G.Adj (f y) (f w) := by
    intro w hw
    by_contra hn
    apply hyavoid
    exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr
      ⟨w, (mem_neighborFinset _ _ _).mpr hw, mem_filter.mpr ⟨hy, fun hh => hn hh.symm⟩⟩))
  have hBCy : ∀ w, T.Adj y w → G.Adj (f x) (f w) := by
    intro w hw
    by_contra hn
    apply hyavoid
    by_cases hwL : w ∈ L
    · exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
        ⟨w, hwL, by simp [hn, hy, hw.symm]⟩))
    · exact mem_union_right _ (mem_biUnion.mpr
        ⟨w, mem_sdiff.mpr ⟨mem_univ _, hwL⟩, by simp [hn, hy, hw.symm]⟩)
  have hxy : x ≠ y := fun h => hgxz (h ▸ hAy z htxz)
  have hxy' : ¬ T.Adj x y := fun h => G.irrefl (hAy y h)
  let g := (Equiv.swap x y).trans f
  have hga : g ∈ allowed := by
    refine mem_filter.mpr ⟨mem_univ _, fun w hw => ?_⟩
    have hwL : w ∉ L := (mem_sdiff.mp hw).2
    simpa [g, Equiv.swap_apply_of_ne_of_ne
        (ne_of_mem_of_not_mem hx hwL).symm (ne_of_mem_of_not_mem hy hwL).symm]
      using hfu w hw
  have hgs (v w : Fin n) (hvw : T.Adj v w)
      (hgood : G.Adj (f v) (f w) ∨ v = x ∨ w = x) : G.Adj (g v) (g w) := by
    by_cases hvx : v = x
    · subst v
      have hwx : w ≠ x := hvw.ne.symm
      have hwy : w ≠ y := fun h => hxy' (h ▸ hvw)
      simpa [g, Equiv.swap_apply_of_ne_of_ne hwx hwy] using hAy w hvw
    by_cases hvy : v = y
    · subst v
      have hwx : w ≠ x := fun h => hxy' (h ▸ hvw.symm)
      have hwy : w ≠ y := hvw.ne.symm
      simpa [g, Equiv.swap_apply_of_ne_of_ne hwx hwy] using hBCy w hvw
    by_cases hwx : w = x
    · subst w
      simpa [g, Equiv.swap_apply_of_ne_of_ne hvx hvy] using (hAy v hvw.symm).symm
    by_cases hwy : w = y
    · subst w
      simpa [g, Equiv.swap_apply_of_ne_of_ne hvx hvy] using (hBCy v hvw.symm).symm
    simpa [g, Equiv.swap_apply_of_ne_of_ne hvx hvy, Equiv.swap_apply_of_ne_of_ne hwx hwy]
      using (hgood.resolve_right (not_or_intro hvx hwx))
  have hsub : good f ⊆ good g := by
    rintro ⟨v, w⟩ hm
    have hh := (mem_filter.mp hm).2
    exact mem_filter.mpr ⟨mem_univ _, hh.1, hgs v w hh.1 (Or.inl hh.2)⟩
  have hlt : (good f).card < (good g).card :=
    card_lt_card (ssubset_of_subset_of_ne hsub (by
      have hmem : (x, z) ∈ good g :=
        mem_filter.mpr ⟨mem_univ _, htxz, hgs x z htxz (Or.inr (Or.inl rfl))⟩
      have hnmem : (x, z) ∉ good f := fun h => hgxz (mem_filter.mp h).2.2
      intro he
      exact hnmem (he.symm ▸ hmem)))
  exact (not_lt_of_ge (hfmax _ hga)) hlt

private lemma place_weighted {n : ℕ} (G T : SimpleGraph (Fin n))
    (H : Finset (Fin n)) (root : Fin n) (par : Fin n → Fin n) (level : Fin n → ℕ)
    (hor : ∀ u v, T.Adj u v → (par u = v ∧ level u = level v + 1) ∨
      (par v = u ∧ level v = level u + 1))
    (w : Fin n → ℝ) {b q lam ε : ℝ}
    (hb : ∀ a, (n : ℝ) - G.degree a ≤ b)
    (hpos : 0 < (n : ℝ) - b - H.card)
    (hq : q = b / ((n : ℝ) - b - H.card)) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (hlam : 0 < lam) (he : 0 ≤ ε) (he₁ : ε ≤ 1)
    (hw : ∀ u, 0 ≤ w u) (hwe : ∀ u, lam * w u ≤ ε) :
    ∃ f : Fin n → Fin n, Set.InjOn f H ∧
      (∀ u ∈ H, ∀ v ∈ H, T.Adj u v → G.Adj (f u) (f v)) ∧
      ∀ a, (∑ u ∈ H.filter (fun u => ¬ G.Adj a (f u)), w u)
        ≤ (q + ε) * (∑ u ∈ H, w u) + Real.log n / lam := by
  let Ld (S : Finset (Fin n)) (f : Fin n → Fin n) (a : Fin n) :=
    ∑ u ∈ S, if ¬ G.Adj a (f u) then w u else 0
  have hex (S : Finset (Fin n)) (hsH : S ⊆ H) :
      ∃ f : Fin n → Fin n, Set.InjOn f S ∧
        (∀ u ∈ S, ∀ v ∈ S, T.Adj u v → G.Adj (f u) (f v)) ∧
        (∑ a, Real.exp (lam * Ld S f a)) ≤
          (n : ℝ) * Real.exp (lam * ((q + ε) * ∑ u ∈ S, w u)) := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      by_cases heS : S.Nonempty
      · obtain ⟨x, hx, hmax⟩ := exists_max_image S level heS
        let S' := S.erase x
        have hs' : S' ⊆ S := erase_subset _ _
        have hx' : x ∉ S' := notMem_erase _ _
        have hSS : insert x S' = S := insert_erase hx
        obtain ⟨f, hfi, hfG, hpot⟩ := ih S' (erase_ssubset hx) (hs'.trans hsH)
        let R : Finset (Fin n) := if par x ∈ S' then G.neighborFinset (f (par x)) else univ
        let A := R \ S'.image f
        have hR : (n : ℝ) - b ≤ R.card := by
          by_cases hp : par x ∈ S'
          · simpa only [R, hp, if_pos, card_neighborFinset_eq_degree] using
              (show (n : ℝ) - b ≤ G.degree (f (par x)) by linarith [hb (f (par x))])
          · have hb₀ : 0 ≤ b := (Nat.cast_nonneg _).trans (missing_bound G hb root)
            simp [R, hp]; linarith
        have hA : (n : ℝ) - b - H.card ≤ A.card := by
          have hr := card_le_card_sdiff_add_card (s := R) (t := S'.image f)
          have hr' : (R.card : ℝ) ≤ A.card + (S'.image f).card := by exact_mod_cast hr
          have hi := card_image_le (s := S') (f := f)
          have hle : (S'.image f).card ≤ H.card := hi.trans (card_le_card (hs'.trans hsH))
          have hr₀ : ((S'.image f).card : ℝ) ≤ H.card := by exact_mod_cast hle
          linarith
        have hAne : A.Nonempty := by
          rw [← card_pos]
          have h : 0 < (A.card : ℝ) := hpos.trans_le hA
          exact_mod_cast h
        have hmiss (a : Fin n) : ((A.filter fun y => ¬ G.Adj a y).card : ℝ) ≤ q * A.card := by
          have hsub : A.filter (fun y => ¬ G.Adj a y) ⊆ missing G a :=
            fun y hy => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2⟩
          have hcnt : ((A.filter fun y => ¬ G.Adj a y).card : ℝ) ≤ (missing G a).card := by
            exact_mod_cast card_le_card hsub
          have hh := mul_le_mul_of_nonneg_left hA hq₀
          have hqb : q * ((n : ℝ) - b - H.card) = b := by rw [hq, div_mul_cancel₀ _ hpos.ne']
          rw [hqb] at hh
          exact (hcnt.trans (missing_bound G hb a)).trans hh
        obtain ⟨y, hy, hyP⟩ := pick_extension hAne (fun a y => ¬ G.Adj a y) (Ld S' f)
          hq₀ hq₁ he he₁ (mul_nonneg hlam.le (hw x)) (hwe x) (fun a => by
            convert hmiss a using 3
            ext z
            simp only [mem_filter])
        let g := Function.update f x y
        have hgy : g x = y := Function.update_self _ _ _
        have hgf {z} (hz : z ∈ S') : g z = f z := Function.update_of_ne
          (fun e => hx' (e ▸ hz) : z ≠ x) _ _
        have hyf : ∀ z ∈ S', f z ≠ y := fun z hz e =>
          (mem_sdiff.mp hy).2 (mem_image.mpr ⟨z, hz, e⟩)
        have hnew (z : Fin n) (hz : z ∈ S') (hxz : T.Adj x z) : G.Adj y (f z) := by
          have hpz : par x = z := by
            rcases hor x z hxz with h | h
            · exact h.1
            · have hlt := hmax z (hs' hz)
              omega
          have hpS : par x ∈ S' := hpz.symm ▸ hz
          have hyR := (mem_sdiff.mp hy).1
          rw [show R = G.neighborFinset (f (par x)) by simp [R, hpS], hpz] at hyR
          exact ((mem_neighborFinset _ _ _).mp hyR).symm
        have hLd (a : Fin n) : Ld S g a = Ld S' f a + if ¬ G.Adj a y then w x else 0 := by
          unfold Ld
          rw [← hSS, sum_insert hx', hgy, add_comm]
          congr 1
          exact sum_congr rfl fun z hz => by rw [hgf hz]
        refine ⟨g, ?_, ?_, ?_⟩
        · intro a ha c hc hac
          change a ∈ S at ha
          change c ∈ S at hc
          rw [← hSS, mem_insert] at ha hc
          rcases ha with rfl | ha <;> rcases hc with rfl | hc
          · rfl
          · exact False.elim (hyf _ hc ((hgf hc).symm.trans (hac.symm.trans hgy)))
          · exact False.elim (hyf _ ha ((hgf ha).symm.trans (hac.trans hgy)))
          · exact hfi ha hc ((hgf ha).symm.trans (hac.trans (hgf hc)))
        · intro a ha c hc hadj
          rw [← hSS, mem_insert] at ha hc
          rcases ha with rfl | ha <;> rcases hc with rfl | hc
          · exact False.elim (T.irrefl hadj)
          · rw [hgy, hgf hc]
            exact hnew _ hc hadj
          · rw [hgf ha, hgy]
            exact (hnew _ ha hadj.symm).symm
          · rw [hgf ha, hgf hc]
            exact hfG _ ha _ hc hadj
        · simp_rw [hLd]
          have hyP' :
              (∑ a, Real.exp (lam * (Ld S' f a + if ¬ G.Adj a y then w x else 0))) ≤
                Real.exp (lam * w x * (q + ε)) * ∑ a, Real.exp (lam * Ld S' f a) := by
            convert hyP using 1
            apply sum_congr rfl
            intro a _
            by_cases ha : G.Adj a y <;> simp [ha]
          apply hyP'.trans
          apply (mul_le_mul_of_nonneg_left hpot (Real.exp_nonneg _)).trans
          have hws : (∑ u ∈ S, w u) = w x + ∑ u ∈ S', w u := by rw [← hSS, sum_insert hx']
          rw [hws, mul_left_comm, ← Real.exp_add]
          rw [show lam * w x * (q + ε) + lam * ((q + ε) * ∑ u ∈ S', w u) =
            lam * ((q + ε) * (w x + ∑ u ∈ S', w u)) by ring]
      · rw [not_nonempty_iff_eq_empty.mp heS]
        exact ⟨id, by simp, by simp, by simp [Ld]⟩
  obtain ⟨f, hfi, hfG, hpot⟩ := hex H (Subset.rfl)
  refine ⟨f, hfi, hfG, fun a => ?_⟩
  have hsingle : Real.exp (lam * Ld H f a) ≤ ∑ x, Real.exp (lam * Ld H f x) :=
    single_le_sum (f := fun x => Real.exp (lam * Ld H f x)) (fun x _ => Real.exp_nonneg _) (mem_univ a)
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (fun h => by simpa [h] using root.isLt)
  have ht := hsingle.trans hpot
  have hnlog : Real.exp (Real.log n) = (n : ℝ) := Real.exp_log hn
  rw [← hnlog, ← Real.exp_add, Real.exp_le_exp] at ht
  rw [sum_filter]
  change Ld H f a ≤ _
  have hz := div_mul_cancel₀ (Real.log n) hlam.ne'
  have ht' : Ld H f a * lam ≤ ((q + ε) * (∑ u ∈ H, w u) + Real.log n / lam) * lam := by
    rw [add_mul, hz]
    linarith
  exact le_of_mul_le_mul_right ht' hlam

private lemma tree_weight_account {n : ℕ} (hn : 2 ≤ n)
    (T : SimpleGraph (Fin n)) (hT : T.IsTree) :
    let L := halfLow T
    let H := univ \ L
    let P := univ.filter fun v => T.degree v = 2
    let w := fun v => ((L.filter (T.Adj v)).card : ℝ)
    P.card ≤ n - 2*H.card ∧ 2*H.card ≤ n ∧
      (∑ x ∈ H, w x) + ∑ x ∈ L, w x = L.card + P.card := by
  dsimp only
  let L := halfLow T
  let H := univ \ L
  let P := univ.filter fun v => T.degree v = 2
  have hparts : L.card + H.card = n := by
    have h := card_sdiff_add_card_eq_card (subset_univ L)
    simpa [H, add_comm] using h
  haveI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have hlo (v : Fin n) : 1 ≤ T.degree v := by
    simpa [hT.minDegree_eq_one_of_nontrivial] using T.minDegree_le_degree v
  have hLs : (∑ v ∈ L, T.degree v) = L.card + P.card := by
    calc
      _ = ∑ v ∈ L, (1 + if v ∈ P then 1 else 0) := by
        apply sum_congr rfl
        intro v hv
        have h := hlo v
        have hl : T.degree v ≤ 2 := (mem_filter.mp hv).2
        simp only [P, mem_filter, mem_univ, true_and]
        split <;> omega
      _ = _ := by
        rw [sum_add_distrib, ← sum_filter, sum_const, sum_const]
        have hLP : L.filter (· ∈ P) = P := by
          ext v
          simp [P, L, halfLow, and_iff_right_of_imp]; omega
        simp [hLP]
  have hHs : 3*H.card ≤ ∑ v ∈ H, T.degree v := by
    have hs := sum_le_sum (s := H) (f := fun _ => (3 : ℕ)) (g := fun v => T.degree v) fun v hv => by
      have h : v ∉ L := (mem_sdiff.mp hv).2
      simp [L, halfLow] at h
      omega
    simpa [mul_comm] using hs
  have htot := T.sum_degrees_eq_twice_card_edges
  have hTE : T.edgeFinset.card + 1 = n := by simpa only [Fintype.card_fin] using hT.card_edgeFinset
  have hp := sum_sdiff (f := fun u => T.degree u) (subset_univ L)
  change (∑ v ∈ H, T.degree v) + ∑ v ∈ L, T.degree v = ∑ v, T.degree v at hp
  have hhc : 2*H.card ≤ n := by omega
  refine ⟨?_, hhc, ?_⟩
  · change P.card ≤ n - 2*H.card
    omega
  ·
    have hlocal (v : Fin n) : T.degree v =
        (H.filter (T.Adj v)).card + (L.filter (T.Adj v)).card := by
      have he : (T.neighborFinset v \ (L.filter (T.Adj v))) = H.filter (T.Adj v) := by
        ext a
        simp [H]
        tauto
      have hs : L.filter (T.Adj v) ⊆ T.neighborFinset v :=
        fun a ha => (mem_neighborFinset _ _ _).mpr (mem_filter.mp ha).2
      rw [← he, card_sdiff_add_card_eq_card hs, card_neighborFinset_eq_degree]
    have hswap : (∑ v ∈ L, (H.filter (T.Adj v)).card) = ∑ v ∈ H, (L.filter (T.Adj v)).card := by
      simp only [card_filter]
      rw [sum_comm]
      simp only [T.adj_comm]
    have hc := sum_congr (s₁ := L) rfl (fun v _ => hlocal v)
    rw [sum_add_distrib, hswap, hLs] at hc
    exact_mod_cast hc.symm

theorem solve : OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2_H1_R1_H1_R1_H2_R1.H1 := by
  intro d hd
  let ε : ℝ := 1 / 32000
  let lam : ℝ := ε / (d + 1)
  have he : 0 < ε := by norm_num [ε]
  have hlam : 0 < lam := div_pos he (by positivity)
  have hlim := Real.isLittleO_log_id_atTop.bound (show 0 < lam / 16000 by positivity)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hlim
  obtain ⟨N, hN⟩ := exists_nat_ge M
  refine ⟨max N 32000, fun n hn G T hG hT hdT => ?_⟩
  have hn₀ : 32000 ≤ n := (le_max_right _ _).trans hn
  have hnN : N ≤ n := (le_max_left _ _).trans hn
  have hnR : (32000 : ℝ) ≤ n := by exact_mod_cast hn₀
  have hnr : 0 < (n : ℝ) := by linarith
  have hlog : Real.log n / lam ≤ (n : ℝ) / 16000 := by
    have hs := hM n (hN.trans (by exact_mod_cast hnN))
    simp only [id_eq, Real.norm_eq_abs, abs_of_nonneg hnr.le] at hs
    apply (div_le_iff₀ hlam).2
    linarith [(abs_le.mp (show |Real.log n| ≤ (lam / 16000) * n from hs)).2]
  let b : ℝ := (111 / 1000 : ℝ) * n
  let L := halfLow T
  let H := univ \ L
  let P := univ.filter fun v => T.degree v = 2
  let w (v : Fin n) : ℝ := ((L.filter (T.Adj v)).card : ℝ)
  let p : ℝ := P.card
  let s : ℝ := L.card
  let t := ∑ v ∈ L, w v
  let W := ∑ v ∈ H, w v
  let q := b / ((n : ℝ) - b - H.card)
  have hb (a : Fin n) : (n : ℝ) - G.degree a ≤ b := by
    have ha : (889 : ℝ) * n ≤ 1000 * G.degree a := by exact_mod_cast hG a
    unfold b
    linarith
  have hb₀ : 0 ≤ b := by positivity
  have hbs : 9*b < (n : ℝ) := by unfold b; linarith
  have hparts : L.card + H.card = n := by
    have h := card_sdiff_add_card_eq_card (subset_univ L)
    simpa [H, add_comm] using h
  have hpart : s + (H.card : ℝ) = n := by
    change (L.card : ℝ) + H.card = n
    exact_mod_cast hparts
  have ⟨hp, hh, hW⟩ := tree_weight_account (show 2 ≤ n by omega) T hT
  change P.card ≤ n - 2*H.card at hp
  change 2*H.card ≤ n at hh
  change W + t = s + p at hW
  have hpR : p ≤ 2*s - n := by
    have hp' : P.card + 2*H.card ≤ n := by omega
    have hpr : (P.card : ℝ) + 2*H.card ≤ n := by exact_mod_cast hp'
    change (P.card : ℝ) ≤ 2*s - n
    linarith
  have hhR : (2 : ℝ) * H.card ≤ n := by exact_mod_cast hh
  have hpos : 0 < (n : ℝ) - b - H.card := by linarith
  have hq : q = b / (s - b) := by unfold q; congr 1; linarith
  have hq₀ : 0 ≤ q := div_nonneg hb₀ hpos.le
  have hq₁ : q ≤ 1 := (div_le_iff₀ hpos).2 (by linarith)
  let root : Fin n := ⟨0, by omega⟩
  obtain ⟨par, level, hroot, hpar, hor⟩ := rooted_order T hT root
  have ht : t ≤ 2*p+4 := by
    have h := low_internal_count T root par level hroot hpar hor
    simpa only [p, t, w, L, P, halfLow, Nat.cast_sum, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      using (show (↑(∑ v ∈ L, (L.filter (T.Adj v)).card) : ℝ) ≤
        ↑(2 * P.card + 4) by exact_mod_cast h)
  have hw (v) : 0 ≤ w v := Nat.cast_nonneg _
  have hwe (v) : lam * w v ≤ ε := by
    have hwdeg : (L.filter (T.Adj v)).card ≤ T.degree v := by
      rw [← card_neighborFinset_eq_degree]
      exact card_le_card fun a ha => (mem_neighborFinset _ _ _).mpr (mem_filter.mp ha).2
    have hw' : w v ≤ d := by
      unfold w
      exact_mod_cast hwdeg.trans ((T.degree_le_maxDegree v).trans hdT)
    rw [show lam = ε / (d + 1) from rfl, div_mul_eq_mul_div]
    apply (div_le_iff₀ (show (0 : ℝ) < d + 1 by positivity)).2
    nlinarith
  obtain ⟨f, hfi, hfG, hload⟩ := place_weighted G T H root par level hor w hb hpos rfl
    hq₀ hq₁ hlam he.le (by norm_num [ε]) hw hwe
  have hWn : W ≤ 2 * n := by
    have ht₀ : 0 ≤ t := sum_nonneg fun v _ => hw v
    have hsle : s ≤ n := by
      have h := card_le_card (subset_univ L)
      unfold s
      exact_mod_cast (show L.card ≤ n by simpa using h)
    have hp₀ : 0 ≤ p := Nat.cast_nonneg _
    linarith
  apply switched_embedding G T hb hbs f hfi hfG
  intro a
  dsimp only
  change 2*b + min (2*b) t + (∑ v ∈ H.filter (fun v => ¬ G.Adj a (f v)), w v) < s
  have htr : t - 4 ≤ 2*p := by linarith
  have hnum := numerical_budget hb₀ hbs.le (show 0 ≤ p from Nat.cast_nonneg _) hpR htr
    (show 0 < s - b by linarith)
  rw [← hq] at hnum
  have hmin : min (2*b) t ≤ min (2*b) (t - 4) + 4 := by
    rw [← min_add_add_right]
    exact le_min (by linarith [min_le_left (2*b) t]) (by linarith [min_le_right (2*b) t])
  have hqW : q * W ≤ q * (s + p - (t-4)) :=
    mul_le_mul_of_nonneg_left (by linarith) hq₀
  have hεW : ε * W ≤ (n : ℝ) / 16000 := by
    have hm := mul_le_mul_of_nonneg_left hWn he.le
    have hr : ε * (2*(n : ℝ)) = n / 16000 := by unfold ε; ring
    exact hm.trans_eq hr
  have hL := hload a
  change (∑ v ∈ H.filter (fun v => ¬ G.Adj a (f v)), w v) ≤ (q + ε) * W + Real.log n / lam at hL
  rw [add_mul] at hL
  have hslack : (4 : ℝ) + (n : ℝ) / 8000 < (n - 9*b) / 2 := by
    unfold b
    linarith
  linarith

end OMA.P_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2_H1_R1_H1_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2_H1_R1_H1_R1_H2_R1.H1 := OMA.P_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2_H1_R1_H1_R1_H2_R1_H1.solve
