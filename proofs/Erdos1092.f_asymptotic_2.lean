import FormalConjectures.ErdosProblems.«1092»

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/207e1eb6174a4c7633d7edc0d12cc6368f8322f0/proofs/Erdos1092.f_asymptotic_2.lean
/-!
Use the previous proof's layered odd cycle, winding obstruction and two
cuts. Treat the apex as a constant row in the winding argument. Each
nonapex vertex has at most four neighbours, including at the two
boundaries. Retaining both row and column averaging factors gives
an edge budget of 6m/(t+1) in every m-vertex subgraph.
-/

open Finset SimpleGraph Filter Asymptotics
open scoped BigOperators Classical

namespace E1092

private abbrev R (t : ℕ) := Fin (t + 1)
private abbrev C (t : ℕ) := Fin (2 * t + 3)
private abbrev V (t : ℕ) := Option (R t × C t)
private def lv {t : ℕ} (i j : R t) : Prop := (i.1 = 0 ∧ j.1 = 0) ∨ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
private def nr {t : ℕ} (x y : C t) : Prop := x + 1 = y ∨ y + 1 = x

private def adj {t : ℕ} : V t → V t → Prop
  | none, none => False
  | none, some (i, _) | some (i, _), none => i.1 = t
  | some (i, x), some (j, y) => lv i j ∧ nr x y

private lemma sh_ne {t : ℕ} (x : C t) : x + 1 ≠ x := by
  intro h
  have e := congrArg Fin.val h
  rw [Fin.val_add_one] at e
  split at e
  · rename_i hx
    rw [hx, Fin.val_last] at e
    omega
  · omega

private def G (t : ℕ) : SimpleGraph (V t) where
  Adj := adj
  symm.symm
    | none, none, h | none, some _, h | some _, none, h => h
    | some (_, _), some (_, _), ⟨hl, hn⟩ => ⟨by unfold lv at *; tauto, hn.symm⟩
  loopless := ⟨by rintro (_ | x) h; exact h; exact h.2.elim (sh_ne x.2) (sh_ne x.2)⟩

private def ch (a b : Fin 3) : ℤ := if a = b then 0 else if a + 1 = b then 1 else -1
private def ch2 (a c : Fin 3) : ℤ := -2 * ch a c
private lemma two (a b c : Fin 3) (ab : a ≠ b) (bc : b ≠ c) : ch2 a c = ch a b + ch b c := by decide +revert
private lemma shs {t : ℕ} (f : C t → ℤ) : ∑ x, f (x + 1) = ∑ x, f x := Equiv.sum_comp (Equiv.addRight (1 : C t)) f
private def wnd {t : ℕ} (c : C t → Fin 3) : ℤ := ∑ i, ch2 (c i) (c (i + 1 + 1))

-- The two-step increments in adjacent rows split into the same two sums.
private lemma wnd_eq {t : ℕ} (f g : C t → Fin 3) (fg : ∀ i, f i ≠ g (i + 1)) (gf : ∀ i, g i ≠ f (i + 1)) :
    wnd f = wnd g := by
  let A i := ch (f i) (g (i + 1)); let B i := ch (g i) (f (i + 1))
  calc _ = ∑ i, (A i + B (i + 1)) := sum_congr rfl fun i _ => two _ _ _ (fg i) (gf (i + 1))
    _ = (∑ i, A i) + ∑ i, B i := by rw [sum_add_distrib, shs B]
    _ = ∑ i, (B i + A (i + 1)) := by rw [sum_add_distrib, shs A, add_comm]
    _ = _ := sum_congr rfl fun i _ => (two _ _ _ (gf i) (fg (i + 1))).symm

private lemma not3 (t : ℕ) : ¬(G t).Colorable 3 := by
  rintro ⟨K⟩
  let c (i : R t) (x : C t) := K (some (i, x))
  have same (i : R t) : wnd (c i) = wnd (c 0) := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      exact (wnd_eq _ _
        (fun x => K.valid (show (G t).Adj (some (i.succ, x)) (some (i.castSucc, x + 1))
          from ⟨.inr (.inr rfl), .inl rfl⟩))
        (fun x => K.valid (show (G t).Adj (some (i.castSucc, x)) (some (i.succ, x + 1))
          from ⟨.inr (.inl rfl), .inl rfl⟩))).trans ih
  have htop : wnd (c (Fin.last t)) = 0 := by
    have h (x) : c (Fin.last t) x ≠ K none := K.valid (show (G t).Adj (some (Fin.last t, x)) none from rfl)
    simpa [wnd, ch2, ch] using
      wnd_eq (c (Fin.last t)) (fun _ => K none) h (fun i => (h _).symm)
  have hf (x) : c 0 x ≠ c 0 (x + 1) :=
    K.valid (show (G t).Adj (some (0, x)) (some (0, x + 1)) from ⟨.inl ⟨rfl, rfl⟩, .inl rfl⟩)
  let A i := ch (c 0 i) (c 0 (i + 1))
  have heq : wnd (c 0) = 2 * ∑ i, A i := by
    calc _ = ∑ i, (A i + A (i + 1)) := sum_congr rfl fun i _ => two _ _ _ (hf i) (hf (i + 1))
      _ = _ := by rw [sum_add_distrib, shs A]; ring
  have one (a b : Fin 3) (h : a ≠ b) : Odd (ch a b) := by decide +revert
  -- The bottom row has an odd number of nonzero unit increments.
  choose z hz using fun i => (show ∃ z : ℤ, A i = 2 * z + 1 from one _ _ (hf i))
  have : ∑ i, A i = 2 * ∑ i, z i + (2 * t + 3 : ℤ) := by
    simp [hz, sum_add_distrib, mul_sum, C]
  have := (same (Fin.last t)).symm.trans htop
  omega

private lemma deg_le {t : ℕ} (i : R t) (x : C t) : (G t).degree (some (i, x)) ≤ 4 := by
  let L : Finset ℕ := {i.val - 1, i.val + 1}
  let S : Finset (C t) := {x - 1, x + 1}
  -- A step below the base stays on row zero. A step past the top reaches the apex.
  let f (z : ℕ × C t) : V t := if h : z.1 ≤ t then some (⟨z.1, by omega⟩, z.2) else none
  rw [← card_neighborFinset_eq_degree]
  refine (card_le_card (t := (L ×ˢ S).image f) ?_).trans
    (card_image_le.trans (by rw [card_product]; exact Nat.mul_le_mul card_le_two card_le_two))
  rintro (_ | ⟨j, y⟩) hz
  · have ht : i.val = t := ((G t).mem_neighborFinset _ _).mp hz
    exact mem_image.2 ⟨(i.val + 1, x + 1), by simp [L, S], by simp [f, ht]⟩
  obtain ⟨hl, hn⟩ := ((G t).mem_neighborFinset _ _).mp hz
  refine mem_image.2 ⟨(j.val, y), mem_product.2 ⟨?_, ?_⟩,
    by simp [f, show j.val ≤ t by omega]⟩
  · simp [L]; unfold lv at hl; omega
  · simp [S, eq_sub_iff_add_eq]; unfold nr at hn; grind

private def prot {t : ℕ} (k : R t) (b : C t) : V t → Prop
  | none => True | some (i, x) => i ≠ k ∧ x ≠ b

-- Below the deleted row use column parity relative to the cut. Above it use row parity.
private def pnt {t : ℕ} (k : R t) (b : C t) : V t → Fin 2
  | none => Fin.ofNat 2 (t + 1)
  | some (i, x) => Fin.ofNat 2 (if i.1 < k.1 then (x - b).1 else i.1)

private lemma pnt_ok {t : ℕ} {k : R t} {b : C t} {u v : V t} (hu : prot k b u) (hv : prot k b v) (h : (G t).Adj u v) :
    pnt k b u ≠ pnt k b v := by
  have cap (i : R t) (x : C t) (ht : i.1 = t) : pnt k b none ≠ pnt k b (some (i, x)) := by
    have hk := k.isLt; have hg : ¬i.1 < k.1 := by omega
    intro he; have := congrArg Fin.val he; simp only [pnt, hg, if_false, Fin.ofNat] at this; rw [ht] at this; omega
  have csucc {x y : C t} (hxy : x + 1 = y) (hy : y ≠ b) : (y - b).1 = (x - b).1 + 1 := by
    have heq : (x - b) + 1 = y - b := by rw [← hxy, sub_add_eq_add_sub]
    have hv := congrArg Fin.val heq; rw [Fin.val_add_one] at hv
    split at hv
    · exact (sub_ne_zero.mpr hy (Fin.ext hv.symm)).elim
    · exact hv.symm
  rcases u with _ | ⟨i, x⟩ <;> rcases v with _ | ⟨j, y⟩
  · exact h.elim
  · exact cap j y h
  · exact (cap i x h).symm
  · obtain ⟨hl, hn⟩ := h; obtain ⟨hik, hxb⟩ := hu; obtain ⟨hjk, hyb⟩ := hv
    have hi : i.1 ≠ k.1 := fun e => hik (Fin.ext e); have hj : j.1 ≠ k.1 := fun e => hjk (Fin.ext e)
    unfold lv at hl; intro he; have hv' := congrArg Fin.val he
    by_cases hk : i.1 < k.1
    · have hj' : j.1 < k.1 := by omega
      simp only [pnt, hk, hj', if_true, Fin.ofNat] at hv'
      rcases hn with e | e
      · have := csucc e hyb; omega
      · have := csucc e hxb; omega
    · have hj' : ¬j.1 < k.1 := by omega
      simp only [pnt, hk, hj', if_false, Fin.ofNat] at hv'; omega

private lemma del_small {t : ℕ} {J : Type*} [Fintype J] (F : SimpleGraph J) (f : J → V t) (hf : Function.Injective f)
    (hadj : ∀ ⦃v w⦄, F.Adj v w → (G t).Adj (f v) (f w)) :
    ∃ E : Finset (Sym2 J), E ⊆ F.edgeFinset ∧
      E.card * (t + 1) ≤ 6 * Fintype.card J ∧ (F.deleteEdges E).Colorable 2 := by
  -- Select a sparse row and a sparse column, counting vertices of the given subgraph.
  have sfib {k : ℕ} (hk : 0 < k) (g : J → Fin k) : ∃ b, (univ.filter (g · = b)).card * k ≤ Fintype.card J := by
    obtain ⟨b, hb⟩ := Fintype.exists_card_fiber_lt_of_card_lt_mul g
      (n := Fintype.card J / k + 1) (by simpa using Nat.lt_mul_div_succ _ hk)
    exact ⟨b, (Nat.mul_le_mul_right k (Nat.le_of_lt_succ hb)).trans (Nat.div_mul_le_self _ _)⟩
  obtain ⟨k, hk⟩ := sfib (by omega : 0 < t + 1) fun v => (f v).elim 0 Prod.fst
  obtain ⟨b, hb⟩ := sfib (by omega : 0 < 2 * t + 3) fun v => (f v).elim 0 Prod.snd
  let B := univ.filter fun v => ¬prot k b (f v)
  let E := B.biUnion fun v => F.incidenceFinset v
  have sub : B ⊆ univ.filter (fun v => (f v).elim 0 Prod.fst = k) ∪
      univ.filter (fun v => (f v).elim 0 Prod.snd = b) := fun v hv => by
    have h := (mem_filter.mp hv).2
    cases e : f v <;> simp [e, prot] at h ⊢
    tauto
  have bc : B.card * (2 * (t + 1)) ≤ 3 * Fintype.card J := by
    have h := (card_le_card sub).trans (card_union_le _ _)
    have h' := (Nat.mul_le_mul_left _ (by omega : 2 * (t + 1) ≤ 2 * t + 3)).trans hb
    nlinarith [Nat.mul_le_mul_right (2 * (t + 1)) h]
  have deg (v) (hv : v ∈ B) : F.degree v ≤ 4 := by
    have h := (mem_filter.mp hv).2
    cases hfv : f v with
    | none => exact (h (by simp [hfv, prot])).elim
    | some p =>
      refine le_trans ?_ (deg_le p.1 p.2)
      rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
      exact card_le_card_of_injOn f (fun w hw =>
        ((G t).mem_neighborFinset _ _).mpr (hfv ▸ hadj ((F.mem_neighborFinset _ _).mp hw))) hf.injOn
  have ec : E.card ≤ B.card * 4 :=
    card_biUnion_le.trans <|
      (sum_le_sum fun v hv => (F.card_incidenceFinset_eq_degree v).le.trans (deg v hv)).trans (by simp)
  refine ⟨E, fun e he => by obtain ⟨v, _, he⟩ := mem_biUnion.mp he; exact F.incidenceFinset_subset v he,
    by nlinarith, ⟨SimpleGraph.Coloring.mk (fun v => pnt k b (f v)) fun {v w} hva => ?_⟩⟩
  obtain ⟨hvw, hout⟩ := SimpleGraph.deleteEdges_adj.mp hva
  have safe a (ha : s(v, w) ∈ F.incidenceFinset a) : prot k b (f a) :=
    Classical.byContradiction fun h => hout (mem_biUnion.2 ⟨a, by simp [B, h], ha⟩)
  exact pnt_ok (safe v ((F.mem_incidenceFinset _ _).2 (F.mk'_mem_incidenceSet_left_iff.2 hvw)))
    (safe w ((F.mem_incidenceFinset _ _).2 (F.mk'_mem_incidenceSet_right_iff.2 hvw))) (hadj hvw)

/-- Quantitative finite counterexamples for every row parameter t. -/
theorem cylinder (t : ℕ) :
    ∃ n, ∃ F : SimpleGraph (Fin n),
      n = (t + 1) * (2 * t + 3) + 1 ∧ ¬F.Colorable 3 ∧
      ∀ H : Subgraph F, ∃ E : Finset (Sym2 H.verts),
        E ⊆ H.coe.edgeFinset ∧ E.card * (t + 1) ≤ 6 * Fintype.card H.verts ∧
        (H.coe.deleteEdges E).Colorable 2 := by
  let e := (Fintype.equivFin (V t)).symm
  refine ⟨_, (G t).comap e, by simp [V, R, C], ?_, fun H => ?_⟩
  · rintro ⟨K⟩
    exact not3 t ⟨Coloring.mk (fun v => K (e.symm v)) fun h =>
      K.valid (show (G t).Adj (e (e.symm _)) (e (e.symm _)) by simpa using h)⟩
  exact del_small H.coe (fun v => e v.1) (e.injective.comp Subtype.val_injective)
    (fun {_ _} h => H.adj_sub h)

theorem no_lin : ¬∃ g : ℕ → ℕ, Erdos1092.IsAdmissible 2 g ∧
    (fun n : ℕ => (n : ℝ)) =O[atTop] (fun n : ℕ => (g n : ℝ)) := by
  rintro ⟨g, hg, hbig⟩
  obtain ⟨C, hC⟩ := hbig.bound
  obtain ⟨N, hN⟩ := eventually_atTop.1 hC
  obtain ⟨B, hB⟩ := exists_nat_ge C
  let t := 6 * (N + B + 1)
  obtain ⟨n, F, _, bad, cut⟩ := cylinder t
  apply bad
  apply (chromaticNumber_le_iff_colorable (n := 3)).mp
  apply hg n F
  intro H
  obtain ⟨E, hes, hee, hec⟩ := cut H
  let m := Fintype.card H.verts
  change E.card * (t + 1) ≤ 6 * m at hee
  refine ⟨E, hes, ?_, chromaticNumber_le_iff_colorable.mpr hec⟩
  change E.card ≤ g m
  by_cases hn : N ≤ m
  · have h := hN m hn; simp only [Real.norm_eq_abs, Nat.abs_cast] at h
    have hnat : m ≤ B * g m := by exact_mod_cast h.trans (mul_le_mul_of_nonneg_right hB (by positivity))
    exact (Nat.mul_le_mul_right_iff (by omega : 0 < t + 1)).mp (by nlinarith [show 6 * B ≤ t + 1 by dsimp [t]; omega])
  · -- Below the eventual threshold, the deletion budget is strictly less than one.
    have : E.card = 0 := by
      by_contra hz
      have := Nat.mul_le_mul_right (t + 1) (show 1 ≤ E.card by omega)
      omega
    simp [this]

end E1092

theorem OMA.solution : type_of% @Erdos1092.f_asymptotic_2 := E1092.no_lin
