import OMAReductions.R_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

open MeasureTheory
open scoped Classical

namespace OMA.R_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1

private theorem forward_lt {n : ℕ} {G : SimpleGraph (Fin n)} {x : Fin n → ℝ}
    {a b : Fin n} (h : Relation.TransGen (fun i j => x i < x j ∧ G.Adj i j) a b) : x a < x b := by
  induction h with
  | single h => exact h.1
  | tail _ h ih => exact ih.trans h.1

private theorem forward_dist {n D : ℕ} {G : SimpleGraph (Fin n)} {x : Fin n → ℝ}
    {y : Fin n → EuclideanSpace ℝ (Fin D)}
    (he : ∀ a b, G.Adj a b → dist (x a) (x b) = dist (y a) (y b))
    {a b : Fin n} (h : Relation.TransGen (fun i j => x i < x j ∧ G.Adj i j) a b) : dist (y a) (y b) ≤ x b - x a := by
  induction h with
  | single h =>
    rw [← he _ _ h.2, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr h.1.le)]
    ring_nf
    exact le_rfl
  | @tail b c h₁ h₂ ih =>
    have hlast := he b c h₂.2
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr h₂.1.le)] at hlast
    linarith [dist_triangle (y a) (y b) (y c)]

private theorem linked {n D : ℕ} {G : SimpleGraph (Fin n)} {x : Fin n → ℝ}
    {y : Fin n → EuclideanSpace ℝ (Fin D)}
    (he : ∀ a b, G.Adj a b → dist (x a) (x b) = dist (y a) (y b))
    {a u v b : Fin n} (hab : G.Adj a b)
    (hau : Relation.TransGen (fun i j => x i < x j ∧ G.Adj i j) a u) (huv : Relation.TransGen (fun i j => x i < x j ∧ G.Adj i j) u v) (hvb : Relation.TransGen (fun i j => x i < x j ∧ G.Adj i j) v b) :
    dist (x u) (x v) = dist (y u) (y v) := by
  have h₁ := forward_dist he hau
  have h₂ := forward_dist he huv
  have h₃ := forward_dist he hvb
  have h₄ := he a b hab
  have ht := (forward_lt hau).trans ((forward_lt huv).trans (forward_lt hvb))
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht.le)] at h₄
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (forward_lt huv).le)]
  linarith [dist_triangle (y a) (y u) (y b), dist_triangle (y u) (y v) (y b)]

private theorem before_disjoint {n : ℕ} {x : Fin n → ℝ} {A B : Finset (Fin n)}
    (h : (∀ a ∈ A, ∀ b ∈ B, x a < x b)) : Disjoint A B :=
  Finset.disjoint_left.mpr fun a ha hb => (lt_irrefl _) (h a ha a hb)

private theorem subset_before {n : ℕ} {x : Fin n → ℝ}
    {A B A' B' : Finset (Fin n)} (h : (∀ a ∈ A, ∀ b ∈ B, x a < x b)) (ha : A' ⊆ A) (hb : B' ⊆ B) :
    (∀ a ∈ A', ∀ b ∈ B', x a < x b) :=
  fun a h₁ b h₂ => h a (ha h₁) b (hb h₂)

private theorem ordered_blocks {n : ℕ} (x : Fin n → ℝ) (hi : Function.Injective x) :
    ∃ I : Fin 6 → Finset (Fin n),
      (∀ i, (I i).card = n / 6) ∧ (∀ i j, i < j → (∀ a ∈ I i, ∀ b ∈ I j, x a < x b)) := by
  let C := Finset.univ.image x
  have hcard : C.card = n := by simp [C, Finset.card_image_of_injective _ hi]
  have hC : (C : Set ℝ) = Set.range x := by simp [C]
  let ex := Equiv.ofInjective x hi
  let ec := (C.orderIsoOfFin hcard).toEquiv.trans (OrderIso.setCongr _ _ hC).toEquiv
  let e := ec.trans ex.symm
  have he (a : Fin n) : x (e a) = (C.orderIsoOfFin hcard a : ℝ) :=
    congrArg Subtype.val (ex.apply_symm_apply (ec a))
  let block (i : Fin 6) : Fin (n / 6) ↪ Fin n :=
    ⟨fun a => ⟨i.val * (n / 6) + a.val, by
        have hi' : i.val < 6 := i.isLt
        have ha' := a.isLt
        have hm := Nat.mul_le_mul_right (n / 6) (show i.val + 1 ≤ 6 by omega)
        rw [Nat.add_mul, one_mul] at hm
        omega⟩,
      fun a b h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩
  refine ⟨fun i => Finset.univ.map ((block i).trans e.toEmbedding),
    fun i => by simp, ?_⟩
  intro i j hij a ha b hb
  obtain ⟨a', _, rfl⟩ := Finset.mem_map.mp ha
  obtain ⟨b', _, rfl⟩ := Finset.mem_map.mp hb
  change x (e (block i a')) < x (e (block j b'))
  rw [he, he]
  apply (C.orderIsoOfFin hcard).strictMono
  change i.val * (n / 6) + a'.val < j.val * (n / 6) + b'.val
  have hm := Nat.mul_le_mul_right (n / 6) (show i.val + 1 ≤ j.val from hij)
  rw [Nat.add_mul, one_mul] at hm
  have ha' := a'.isLt
  omega

private theorem intersection_card {α : Type*} [DecidableEq α] {A B C : Finset α}
    (hBA : B ⊆ A) (hCA : C ⊆ A) {k : ℕ}
    (hB : A.card ≤ B.card + k) (hC : A.card ≤ C.card + k) :
    A.card ≤ (B ∩ C).card + 2 * k := by
  have h := Finset.card_inter_add_card_union B C
  have h' := Finset.card_le_card (Finset.union_subset hBA hCA)
  omega

private theorem internal_edge {n s : ℕ} {G : SimpleGraph (Fin n)}
    (h : ∀ A B : Finset (Fin n), Disjoint A B → s ≤ A.card → s ≤ B.card →
        ∃ a ∈ A, ∃ b ∈ B, G.Adj a b) (U : Finset (Fin n)) (hu : 2 * s ≤ U.card) :
    ∃ a ∈ U, ∃ b ∈ U, G.Adj a b := by
  obtain ⟨A, hA, hAc⟩ := Finset.exists_subset_card_eq (show s ≤ U.card by omega)
  have hB := Finset.card_sdiff_add_card_eq_card hA
  obtain ⟨a, ha, b, hb, hab⟩ :=
    h A (U \ A) Finset.disjoint_sdiff (by omega) (by omega)
  exact ⟨a, hA ha, b, (Finset.mem_sdiff.mp hb).1, hab⟩

private theorem core {n s : ℕ} {G : SimpleGraph (Fin n)}
    (hn : 48 ≤ n) (hs : 24 * s ≤ n) (hh : ∀ A B : Finset (Fin n), Disjoint A B → s ≤ A.card → s ≤ B.card →
        ∃ a ∈ A, ∃ b ∈ B, G.Adj a b) (hr : ∀ x : Fin n → ℝ, Function.Injective x →
      let R := Relation.TransGen (fun a b => x a < x b ∧ G.Adj a b)
      ∀ A B : Finset (Fin n), A.card = n / 6 → B.card = n / 6 →
        ((∀ a ∈ A, ∀ b ∈ B, x a < x b) ∨ (∀ b ∈ B, ∀ a ∈ A, x b < x a)) →
        ∃ A' ⊆ A, A.card ≤ A'.card + n / 48 ∧
          ∀ a ∈ A', ∃ B' ⊆ B, s ≤ B'.card ∧
            ∀ b ∈ B', R a b ∨ R b a)
    (x : Fin n → ℝ) (hx : Function.Injective x) :
    ∃ U W : Finset (Fin n), n ≤ 6 * (U ∪ W).card ∧
      (∃ a ∈ U, ∃ b ∈ U, G.Adj a b) ∧ (∃ a ∈ W, ∃ b ∈ W, G.Adj a b) ∧
      ∀ (D : ℕ) (y : Fin n → EuclideanSpace ℝ (Fin D)),
        (∀ a b, G.Adj a b → dist (x a) (x b) = dist (y a) (y b)) →
        ∀ u ∈ U, ∀ v ∈ W, dist (x u) (x v) = dist (y u) (y v) := by
  obtain ⟨I, hc, ho⟩ := ordered_blocks x hx
  obtain ⟨U₀, hU₀, hcU₀, hR₀⟩ := hr x hx (I 1) (I 0) (hc 1) (hc 0)
    (Or.inr (ho 0 1 (by decide)))
  obtain ⟨U₂, hU₂, hcU₂, hR₂⟩ := hr x hx (I 1) (I 2) (hc 1) (hc 2)
    (Or.inl (ho 1 2 (by decide)))
  obtain ⟨W₃, hW₃, hcW₃, hR₃⟩ := hr x hx (I 4) (I 3) (hc 4) (hc 3)
    (Or.inr (ho 3 4 (by decide)))
  obtain ⟨W₅, hW₅, hcW₅, hR₅⟩ := hr x hx (I 4) (I 5) (hc 4) (hc 5)
    (Or.inl (ho 4 5 (by decide)))
  let U := U₀ ∩ U₂
  let W := W₃ ∩ W₅
  have hcU : n / 6 ≤ U.card + 2 * (n / 48) := hc 1 ▸
    intersection_card hU₀ hU₂ hcU₀ hcU₂
  have hcW : n / 6 ≤ W.card + 2 * (n / 48) := hc 4 ▸
    intersection_card hW₃ hW₅ hcW₃ hcW₅
  have hU : U ⊆ I 1 := fun a ha => hU₀ (Finset.mem_inter.mp ha).1
  have hW : W ⊆ I 4 := fun a ha => hW₃ (Finset.mem_inter.mp ha).1
  have hd := before_disjoint (subset_before (ho 1 4 (by decide)) hU hW)
  have hCard := Finset.card_union_of_disjoint hd
  refine ⟨U, W, by omega, internal_edge hh U (by omega), internal_edge hh W (by omega), ?_⟩
  intro D y he u hu v hv
  obtain ⟨A, hA, hsA, hPA⟩ := hR₀ u (Finset.mem_inter.mp hu).1
  obtain ⟨B, hB, hsB, hPB⟩ := hR₂ u (Finset.mem_inter.mp hu).2
  obtain ⟨C, hC, hsC, hPC⟩ := hR₃ v (Finset.mem_inter.mp hv).1
  obtain ⟨E, hE, hsE, hPE⟩ := hR₅ v (Finset.mem_inter.mp hv).2
  have hAE := subset_before (ho 0 5 (by decide)) hA hE
  have hBC := subset_before (ho 2 3 (by decide)) hB hC
  obtain ⟨a, ha, e, he', hae⟩ := hh A E (before_disjoint hAE) hsA hsE
  obtain ⟨b, hb, c, hc', hbc⟩ := hh B C (before_disjoint hBC) hsB hsC
  have hau : Relation.TransGen (fun i j => x i < x j ∧ G.Adj i j) a u :=
    (hPA a ha).resolve_left fun h => (ho 0 1 (by decide) a (hA ha) u (hU hu)).not_gt (forward_lt h)
  have hub : Relation.TransGen (fun i j => x i < x j ∧ G.Adj i j) u b :=
    (hPB b hb).resolve_right fun h => (ho 1 2 (by decide) u (hU hu) b (hB hb)).not_gt (forward_lt h)
  have hcv : Relation.TransGen (fun i j => x i < x j ∧ G.Adj i j) c v :=
    (hPC c hc').resolve_left fun h => (ho 3 4 (by decide) c (hC hc') v (hW hv)).not_gt (forward_lt h)
  have hve : Relation.TransGen (fun i j => x i < x j ∧ G.Adj i j) v e :=
    (hPE e he').resolve_right fun h => (ho 4 5 (by decide) v (hW hv) e (hE he')).not_gt (forward_lt h)
  exact linked he hae hau (hub.trans ((Relation.TransGen.single ⟨hBC b hb c hc', hbc⟩).trans hcv)) hve

def H1 : Prop :=
  ∀ κ : ℝ, 0 < κ → ∀ δ : ℝ, 0 < δ →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ p : Set.Icc (0 : ℝ) 1,
      (n : ℝ) ^ (-1 + κ) < (p : ℝ) →
      let s := ⌈(n : ℝ) ^ (1 - min κ 1 / 4)⌉₊
      24 * s ≤ n ∧
      1 - δ < (SimpleGraph.binomialRandom (Fin n) p).real
        {G | ∀ A B : Finset (Fin n), Disjoint A B → s ≤ A.card → s ≤ B.card →
        ∃ a ∈ A, ∃ b ∈ B, G.Adj a b}

def H2 : Prop :=
  ∀ κ : ℝ, 0 < κ → ∀ δ : ℝ, 0 < δ →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ p : Set.Icc (0 : ℝ) 1,
      (n : ℝ) ^ (-1 + κ) < (p : ℝ) →
      let s := ⌈(n : ℝ) ^ (1 - min κ 1 / 4)⌉₊
      1 - δ < (SimpleGraph.binomialRandom (Fin n) p).real
        {G | ∀ x : Fin n → ℝ, Function.Injective x →
      let R := Relation.TransGen (fun a b => x a < x b ∧ G.Adj a b)
      ∀ A B : Finset (Fin n), A.card = n / 6 → B.card = n / 6 →
        ((∀ a ∈ A, ∀ b ∈ B, x a < x b) ∨ (∀ b ∈ B, ∀ a ∈ A, x b < x a)) →
        ∃ A' ⊆ A, A.card ≤ A'.card + n / 48 ∧
          ∀ a ∈ A', ∃ B' ⊆ B, s ≤ B'.card ∧
            ∀ b ∈ B', R a b ∨ R b a}

theorem main : H1 → H2 → OMA.R_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1.H1 := by
  intro h₁ h₂ κ hκ δ hδ
  obtain ⟨N₁, hN₁⟩ := h₁ κ hκ (δ / 2) (half_pos hδ)
  obtain ⟨N₂, hN₂⟩ := h₂ κ hκ (δ / 2) (half_pos hδ)
  refine ⟨max 48 (max N₁ N₂), ?_⟩
  intro n hn p hp
  obtain ⟨hs, hA⟩ := hN₁ n (by omega) p hp
  have hB := hN₂ n (by omega) p hp
  let μ := SimpleGraph.binomialRandom (Fin n) p
  let s := ⌈(n : ℝ) ^ (1 - min κ 1 / 4)⌉₊
  let A : Set (SimpleGraph (Fin n)) := {G | ∀ A B : Finset (Fin n), Disjoint A B → s ≤ A.card → s ≤ B.card →
        ∃ a ∈ A, ∃ b ∈ B, G.Adj a b}
  let B : Set (SimpleGraph (Fin n)) := {G | ∀ x : Fin n → ℝ, Function.Injective x →
      let R := Relation.TransGen (fun a b => x a < x b ∧ G.Adj a b)
      ∀ A B : Finset (Fin n), A.card = n / 6 → B.card = n / 6 →
        ((∀ a ∈ A, ∀ b ∈ B, x a < x b) ∨ (∀ b ∈ B, ∀ a ∈ A, x b < x a)) →
        ∃ A' ⊆ A, A.card ≤ A'.card + n / 48 ∧
          ∀ a ∈ A', ∃ B' ⊆ B, s ≤ B'.card ∧
            ∀ b ∈ B', R a b ∨ R b a}
  have hBm := OMA.R_mo_485458_R1_H3_R1_H3_R1.measurable_graph B
  have hcompl : μ.real Bᶜ = 1 - μ.real B := by
    rw [measureReal_compl hBm, probReal_univ]
  have hinter : μ.real A - μ.real Bᶜ ≤ μ.real (A ∩ B) := by
    simpa only [Set.sdiff_compl] using (le_measureReal_sdiff (μ := μ) (s₁ := A) (s₂ := Bᶜ))
  refine lt_of_lt_of_le (show 1 - δ < μ.real (A ∩ B) by
    change 1 - δ / 2 < μ.real A at hA
    change 1 - δ / 2 < μ.real B at hB
    linarith) (measureReal_mono ?_)
  exact fun G hG => core (by omega) hs hG.1 hG.2

end OMA.R_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1

open MeasureTheory ProbabilityTheory unitInterval Filter
open scoped ENNReal Classical Topology

namespace OMA.P_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1

open OMA.R_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1

private noncomputable def cutSize (κ : ℝ) (n : ℕ) : ℕ :=
  ⌈(n : ℝ) ^ (1 - min κ 1 / 4)⌉₊

private def NoHoles {n : ℕ} (G : SimpleGraph (Fin n)) (s : ℕ) : Prop :=
  ∀ A B : Finset (Fin n), Disjoint A B → s ≤ A.card → s ≤ B.card →
    ∃ a ∈ A, ∃ b ∈ B, G.Adj a b

private theorem no_edges_bound {n : ℕ} (p : Set.Icc (0 : ℝ) 1)
    (A B : Finset (Fin n)) (hd : Disjoint A B) :
    (SimpleGraph.binomialRandom (Fin n) p).real
      {G | ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b} ≤ (1 - (p : ℝ)) ^ (A.card * B.card) := by
  let t := (A ×ˢ B).image (fun z => s(z.1, z.2))
  have ht : t.card = A.card * B.card := by
    rw [Finset.card_image_of_injOn, Finset.card_product]
    intro u hu v hv he
    obtain ⟨hu₁, hu₂⟩ := Finset.mem_product.mp hu
    obtain ⟨hv₁, _⟩ := Finset.mem_product.mp hv
    rcases Sym2.eq_iff.mp he with h | h
    · exact Prod.ext h.1 h.2
    · exact False.elim (Finset.disjoint_left.mp hd hv₁ (h.2 ▸ hu₂))
  let ν (i : Sym2 (Fin n)) : Measure Prop :=
    toNNReal p • Measure.dirac (¬ i.IsDiag) + toNNReal (σ p) • Measure.dirac False
  let (i : Sym2 (Fin n)) : IsProbabilityMeasure (ν i) := ⟨by simp [ν]⟩
  have hsubset : ((fun (G : SimpleGraph (Fin n)) e => e ∈ G.edgeSet) ''
      {G | ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b}) ⊆
      (↑t : Set (Sym2 (Fin n))).pi (fun _ => ({False} : Set Prop)) := by
    rintro q ⟨G, hG, rfl⟩ i hi
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    change (s(a, b) ∈ G.edgeSet) ∈ ({False} : Set Prop)
    simpa using hG a ha b hb
  rw [measureReal_def, SimpleGraph.binomialRandom_apply]
  refine (measureReal_mono (μ := Measure.infinitePi ν) hsubset).trans_eq ?_
  rw [measureReal_def, Measure.infinitePi_pi (μ := ν) (s := t)
    (fun _ _ => MeasurableSet.of_discrete)]
  have hfactor (i : Sym2 (Fin n)) (hi : i ∈ t) :
      ν i ({False} : Set Prop) = (toNNReal (σ p) : ℝ≥0∞) := by
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    have hn : a ≠ b := fun h => Finset.disjoint_left.mp hd ha (h ▸ hb)
    simp [ν, Sym2.mk_isDiag_iff, hn]
  rw [Finset.prod_congr rfl hfactor, Finset.prod_const, ht, ENNReal.toReal_pow]
  rfl

private theorem hole_probability {n s : ℕ} (p : Set.Icc (0 : ℝ) 1) :
    (SimpleGraph.binomialRandom (Fin n) p).real {G | ¬ NoHoles G s} ≤
      (4 : ℝ) ^ n * Real.exp (-(p : ℝ) * (s : ℝ) ^ 2) := by
  let μ := SimpleGraph.binomialRandom (Fin n) p
  let T := Finset (Fin n) × Finset (Fin n)
  let event (ab : T) : Set (SimpleGraph (Fin n)) :=
    {G | Disjoint ab.1 ab.2 ∧ s ≤ ab.1.card ∧ s ≤ ab.2.card ∧
      ∀ a ∈ ab.1, ∀ b ∈ ab.2, ¬ G.Adj a b}
  have hsub : {G : SimpleGraph (Fin n) | ¬ NoHoles G s} ⊆ ⋃ ab, event ab := by
    intro G hG
    change ¬ NoHoles G s at hG
    unfold NoHoles at hG
    push Not at hG
    obtain ⟨A, B, hd, hA, hB, he⟩ := hG
    exact Set.mem_iUnion.mpr ⟨(A, B), hd, hA, hB, he⟩
  have hb (ab : T) : μ.real (event ab) ≤ Real.exp (-(p : ℝ) * (s : ℝ) ^ 2) := by
    by_cases h : Disjoint ab.1 ab.2 ∧ s ≤ ab.1.card ∧ s ≤ ab.2.card
    · have hcard : (s : ℝ) ^ 2 ≤ (ab.1.card * ab.2.card : ℕ) := by
        rw [pow_two]
        exact_mod_cast Nat.mul_le_mul h.2.1 h.2.2
      calc
        _ ≤ (1 - (p : ℝ)) ^ (ab.1.card * ab.2.card) :=
          (measureReal_mono (fun _ hG => hG.2.2.2)).trans (no_edges_bound p _ _ h.1)
        _ ≤ (Real.exp (-(p : ℝ))) ^ (ab.1.card * ab.2.card) :=
          pow_le_pow_left₀ (sub_nonneg.mpr p.2.2) (Real.one_sub_le_exp_neg _) _
        _ ≤ _ := by
          rw [← Real.exp_nat_mul]
          apply Real.exp_le_exp.mpr
          nlinarith [mul_le_mul_of_nonpos_left hcard (neg_nonpos.mpr p.2.1)]
    · have hzero : event ab = ∅ := by
        ext G
        exact ⟨fun hG => False.elim (h ⟨hG.1, hG.2.1, hG.2.2.1⟩),
          False.elim⟩
      simpa only [hzero, measureReal_empty] using (Real.exp_pos (-(p : ℝ) * (s : ℝ) ^ 2)).le
  calc
    _ ≤ μ.real (⋃ ab, event ab) := measureReal_mono hsub
    _ ≤ ∑ ab, μ.real (event ab) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _ab : T, Real.exp (-(p : ℝ) * (s : ℝ) ^ 2) :=
      Finset.sum_le_sum fun ab _ => hb ab
    _ = _ := by
      simp [T, Fintype.card_finset, ← mul_pow]

private theorem cut_size_bound {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ n : ℕ in atTop, 24 * cutSize κ n ≤ n := by
  let α := min κ 1 / 4
  have ha : 0 < α := by dsimp [α]; positivity
  have ht := (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  filter_upwards [(eventually_atTop.mpr (tendsto_atTop_atTop.mp ht 48)), eventually_ge_atTop (48 : ℕ)] with n hpow hn
  have hn' : (48 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (n : ℝ) ^ (1 - α) * (n : ℝ) ^ α = n := by
    rw [← Real.rpow_add (by positivity : 0 < (n : ℝ)), sub_add_cancel, Real.rpow_one]
  have hreal : 48 * (n : ℝ) ^ (1 - α) ≤ n := by
    calc
      _ = (n : ℝ) ^ (1 - α) * 48 := mul_comm ..
      _ ≤ (n : ℝ) ^ (1 - α) * (n : ℝ) ^ α :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = _ := hp
  have hceil : (cutSize κ n : ℝ) ≤ (n : ℝ) ^ (1 - α) + 1 :=
    le_of_lt (Nat.ceil_lt_add_one (by positivity))
  exact_mod_cast (show 24 * (cutSize κ n : ℝ) ≤ n by linarith)

private theorem cut_exponent {κ : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (p : Set.Icc (0 : ℝ) 1) (hp : (n : ℝ) ^ (-1 + κ) < (p : ℝ)) :
    (n : ℝ) * (n : ℝ) ^ (κ / 2) ≤ (p : ℝ) * (cutSize κ n : ℝ) ^ 2 := by
  let α := min κ 1 / 4
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : 0 < (n : ℝ) := by positivity
  have he : 1 + κ / 2 ≤ (-1 + κ) + (1 - α) * 2 := by
    dsimp [α]
    linarith [min_le_left κ (1 : ℝ)]
  have hceil : (n : ℝ) ^ (1 - α) ≤ (cutSize κ n : ℝ) := Nat.le_ceil _
  calc
    _ = (n : ℝ) ^ (1 + κ / 2) := by rw [Real.rpow_add hnpos, Real.rpow_one]
    _ ≤ (n : ℝ) ^ ((-1 + κ) + (1 - α) * 2) := Real.rpow_le_rpow_of_exponent_le hn' he
    _ = (n : ℝ) ^ (-1 + κ) * ((n : ℝ) ^ (1 - α)) ^ 2 := by
      rw [Real.rpow_add hnpos, Real.rpow_mul hnpos.le, Real.rpow_two]
    _ ≤ _ := mul_le_mul hp.le (pow_le_pow_left₀ (by positivity) hceil 2)
      (by positivity) p.2.1

theorem result : H1 := by
  intro κ hκ δ hδ
  have ht := (tendsto_rpow_atTop (half_pos hκ)).comp tendsto_natCast_atTop_atTop
  have hexp : Tendsto (fun n : ℕ => Real.exp (-(n : ℝ))) atTop (𝓝 0) :=
    (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ 24 * cutSize κ n ≤ n ∧
      Real.log 4 + 1 ≤ (n : ℝ) ^ (κ / 2) ∧ Real.exp (-(n : ℝ)) < δ :=
    (eventually_ge_atTop 1).and ((cut_size_bound hκ).and
      ((eventually_atTop.mpr (tendsto_atTop_atTop.mp ht _)).and (hexp.eventually (gt_mem_nhds hδ))))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨N, fun n hn p hp => ?_⟩
  obtain ⟨hn₁, hsize, hpow, hsmall⟩ := hN n hn
  refine ⟨hsize, ?_⟩
  let μ := SimpleGraph.binomialRandom (Fin n) p
  let A : Set (SimpleGraph (Fin n)) := {G | NoHoles G (cutSize κ n)}
  have hcompl : μ.real Aᶜ = 1 - μ.real A := by
    rw [measureReal_compl (OMA.R_mo_485458_R1_H3_R1_H3_R1.measurable_graph A), probReal_univ]
  have hbound := cut_exponent (κ := κ) hn₁ p hp
  have hnum : (4 : ℝ) ^ n * Real.exp (-(p : ℝ) * (cutSize κ n : ℝ) ^ 2) ≤
      Real.exp (-(n : ℝ)) := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 4), ← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith [mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg n)]
  have hfail : μ.real Aᶜ < δ := (hole_probability p).trans_lt (hnum.trans_lt hsmall)
  change 1 - δ < μ.real A
  linarith

end OMA.P_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1

open MeasureTheory ProbabilityTheory unitInterval Filter
open scoped ENNReal Topology Classical

namespace OMA.P_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2

private theorem ordered_slices {n k m : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x)
    {B : Finset (Fin n)} (hc : k * m ≤ B.card) :
    ∃ slices : Fin k → Finset (Fin n),
      (∀ i, slices i ⊆ B ∧ (slices i).card = m) ∧
        ∀ i j, i < j → ∀ a ∈ slices i, ∀ b ∈ slices j, x a < x b := by
  let C := B.image x
  have hC : k * m ≤ C.card := by simpa [C, Finset.card_image_of_injective _ hx] using hc
  let e (i : Fin k) (j : Fin m) : Fin (k * m) :=
    ⟨i.val * m + j.val, by
      have h := Nat.mul_le_mul_right m (show i.val + 1 ≤ k from i.isLt)
      rw [Nat.add_mul, one_mul] at h
      have hj := j.isLt
      omega⟩
  have hpre (i : Fin k) (j : Fin m) :
      ∃ a ∈ B, x a = C.orderEmbOfCardLe hC (e i j) :=
    Finset.mem_image.mp (C.orderEmbOfCardLe_mem hC (e i j))
  choose f hf hfx using hpre
  refine ⟨fun i => Finset.univ.image (f i), ?_, ?_⟩
  · intro i
    refine ⟨fun a ha => ?_, ?_⟩
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha
      exact hf i j
    · rw [Finset.card_image_of_injective _ (fun a b hab => ?_), Finset.card_univ, Fintype.card_fin]
      have h := congrArg x hab
      rw [hfx, hfx] at h
      have he := congrArg Fin.val ((C.orderEmbOfCardLe hC).injective h)
      exact Fin.ext (Nat.add_left_cancel he)
  · intro i j hij a ha b hb
    obtain ⟨a', _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b', _, rfl⟩ := Finset.mem_image.mp hb
    rw [hfx, hfx]
    apply (C.orderEmbOfCardLe hC).strictMono
    change i.val * m + a'.val < j.val * m + b'.val
    have h := Nat.mul_le_mul_right m (show i.val + 1 ≤ j.val from hij)
    rw [Nat.add_mul, one_mul] at h
    have ha' := a'.isLt
    omega

-- Keep candidates in earlier slices that have enough neighbors in the next slice.
private theorem prune {n k m q : ℕ} {G : SimpleGraph (Fin n)}
    (hdeg : ∀ A B : Finset (Fin n), Disjoint A B → m ≤ B.card →
      ∃ A' ⊆ A, A.card ≤ A'.card + m ∧ ∀ a ∈ A', q ≤ (B.filter (G.Adj a)).card)
    (slices : Fin (k + 1) → Finset (Fin n))
    (hc : ∀ i, 2 * m ≤ (slices i).card)
    (hd : ∀ i : Fin k, Disjoint (slices i.castSucc) (slices i.succ)) :
    ∃ J : Fin (k + 1) → Finset (Fin n),
      (∀ i, J i ⊆ slices i ∧ (slices i).card ≤ (J i).card + m) ∧
        ∀ i : Fin k, ∀ a ∈ J i.castSucc, q ≤ ((J i.succ).filter (G.Adj a)).card := by
  induction k with
  | zero =>
    exact ⟨slices, fun _ => ⟨(fun _ h => h), Nat.le_add_right _ _⟩, fun i => i.elim0⟩
  | succ k ih =>
    obtain ⟨J, hJI, hJdeg⟩ := ih (fun i => slices i.succ) (fun i => hc i.succ)
      (fun i => hd i.succ)
    have hsize : m ≤ (J 0).card := by have hh := hc (Fin.succ 0); have hh' := (hJI 0).2; omega
    have hdis : Disjoint (slices 0) (J 0) :=
      (hd 0).mono_right (hJI 0).1
    obtain ⟨A, hA, hcA, hAdeg⟩ := hdeg (slices 0) (J 0) hdis hsize
    refine ⟨Fin.cons A J, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using And.intro hA hcA
      · simpa using hJI j
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hAdeg
      · simpa using hJdeg j

private theorem forward_layers {n k m q s : ℕ} {G : SimpleGraph (Fin n)}
    (hdeg : ∀ A B : Finset (Fin n), Disjoint A B → m ≤ B.card →
      ∃ A' ⊆ A, A.card ≤ A'.card + m ∧ ∀ a ∈ A', q ≤ (B.filter (G.Adj a)).card)
    (hgrow : ∀ X Y : Finset (Fin n), Disjoint X Y → X.card ≤ s →
      (∀ a ∈ X, q ≤ (Y.filter (G.Adj a)).card) →
        min s (2 * X.card) ≤ (Y.filter fun b => ∃ a ∈ X, G.Adj a b).card)
    {x : Fin n → ℝ} (hx : Function.Injective x)
    {A B : Finset (Fin n)} (ha : 2 * m ≤ A.card) (hb : k * (2 * m) ≤ B.card)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, x a < x b)
    (hk : 0 < k) (hs : 0 < s) (hsk : s ≤ 2 ^ k) :
    ∃ A' ⊆ A, A.card ≤ A'.card + m ∧
      ∀ a ∈ A', ∃ B' ⊆ B, s ≤ B'.card ∧
        ∀ b ∈ B', Relation.TransGen (fun i j => x i < x j ∧ G.Adj i j) a b := by
  obtain ⟨S, hSB, hSord⟩ := ordered_slices hx hb
  let slices : Fin (k + 1) → Finset (Fin n) := Fin.cons A S
  have hc (i : Fin (k + 1)) : 2 * m ≤ (slices i).card := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [slices] using ha
    · simp [slices, (hSB j).2]
  have ho (i : Fin k) : ∀ a ∈ slices i.castSucc, ∀ b ∈ slices i.succ, x a < x b := by
    cases k with
    | zero => exact i.elim0
    | succ k =>
      refine Fin.cases ?_ (fun j => ?_) i
      · intro a hma b hmb
        exact hAB a hma b ((hSB 0).1 hmb)
      · intro a hma b hmb
        exact hSord j.castSucc j.succ (Nat.lt_succ_self _) a hma b hmb
  have hd (i : Fin k) : Disjoint (slices i.castSucc) (slices i.succ) :=
    Finset.disjoint_left.mpr fun a ha hb => (lt_irrefl _) (ho i a ha a hb)
  obtain ⟨J, hJ, hJdeg⟩ := prune hdeg slices hc hd
  refine ⟨J 0, (hJ 0).1, (hJ 0).2, ?_⟩
  intro a hJa
  let r := fun i j => x i < x j ∧ G.Adj i j
  have hf (i : Fin (k + 1)) :
      ∃ X ⊆ J i, X.card = min s (2 ^ i.val) ∧ ∀ b ∈ X, Relation.ReflTransGen r a b := by
    refine Fin.induction ?_ (fun i hi => ?_) i
    · refine ⟨{a}, (Finset.singleton_subset_iff).2 hJa, by simp [Nat.min_eq_right (by omega : 1 ≤ s)], ?_⟩
      intro b hb
      rw [Finset.mem_singleton.mp hb]
    · obtain ⟨X, hX, hcard, hpaths⟩ := hi
      let Y := (J i.succ).filter fun b => ∃ c ∈ X, G.Adj c b
      have hdis : Disjoint X (J i.succ) :=
        (hd i).mono (hX.trans (hJ i.castSucc).1) (hJ i.succ).1
      change X.card = min s (2 ^ i.val) at hcard
      have hsize := hgrow X (J i.succ) hdis (hcard.trans_le (min_le_left _ _))
        (fun b hb => hJdeg i b (hX hb))
      have hpow : min s (2 ^ i.succ.val) ≤ Y.card := by
        change min s (2 ^ (i.val + 1)) ≤ _
        rw [pow_succ]
        rw [hcard] at hsize
        by_cases h : s ≤ 2 ^ i.val
        · rw [min_eq_left h] at hsize
          have h' : s ≤ 2 * s := by omega
          exact (min_le_left _ _).trans (by simpa only [min_eq_left h'] using hsize)
        · rw [min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge h)), Nat.mul_comm 2] at hsize
          exact hsize
      obtain ⟨Z, hZY, hZ⟩ := Finset.exists_subset_card_eq hpow
      refine ⟨Z, hZY.trans (Finset.filter_subset _ _), hZ, ?_⟩
      intro b hb
      obtain ⟨hbJ, c, hcX, hcb⟩ := Finset.mem_filter.mp (hZY hb)
      exact (hpaths c hcX).tail ⟨ho i c ((hJ i.castSucc).1 (hX hcX)) b ((hJ i.succ).1 hbJ), hcb⟩
  obtain ⟨X, hX, hXc, hXR⟩ := hf (Fin.last k)
  have he : Fin.last k = (⟨k-1, by omega⟩ : Fin k).succ := by
    apply Fin.ext
    change k = k - 1 + 1
    omega
  have hXB : X ⊆ B := by
    rw [he] at hX
    exact hX.trans ((hJ _).1.trans (hSB _).1)
  refine ⟨X, hXB, by simpa [Nat.min_eq_left hsk] using hXc.ge, ?_⟩
  intro b hb
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp (hXR b hb) with hab | hab
  · exact False.elim ((hAB a ((hJ 0).1 hJa) b (hXB hb)).ne (congrArg x hab.symm))
  · exact hab

private def cut {n : ℕ} (A B : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
  (A ×ˢ B).image fun z => s(z.1, z.2)

private theorem pair_map_injective {n : ℕ} {A B : Finset (Fin n)} (hd : Disjoint A B) :
    Set.InjOn (fun z : Fin n × Fin n => s(z.1, z.2)) (↑(A ×ˢ B) : Set _) := by
  intro u hu v hv he
  obtain ⟨_, hu₂⟩ := Finset.mem_product.mp hu
  obtain ⟨hv₁, _⟩ := Finset.mem_product.mp hv
  rcases Sym2.eq_iff.mp he with h | h
  · exact Prod.ext h.1 h.2
  · exact False.elim (Finset.disjoint_left.mp hd hv₁ (h.2 ▸ hu₂))

private theorem cut_card {n : ℕ} {A B : Finset (Fin n)} (hd : Disjoint A B) :
    (cut A B).card = A.card * B.card := by
  rw [cut, Finset.card_image_of_injOn (pair_map_injective hd), Finset.card_product]

private theorem cut_off_diagonal {n : ℕ} {A B : Finset (Fin n)} (hd : Disjoint A B)
    {i : Sym2 (Fin n)} (hi : i ∈ cut A B) : ¬ i.IsDiag := by
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
  exact fun h => Finset.disjoint_left.mp hd ha ((Sym2.mk_isDiag_iff.mp h).symm ▸ hb)

private noncomputable def cutCount {n : ℕ} (A B : Finset (Fin n)) (G : SimpleGraph (Fin n)) : ℕ :=
  ∑ a ∈ A, (B.filter (G.Adj a)).card

private theorem cut_count {n : ℕ} {A B : Finset (Fin n)} (hd : Disjoint A B)
    (G : SimpleGraph (Fin n)) :
    ((cut A B).filter fun i => i ∈ G.edgeSet).card = cutCount A B G := by
  rw [cut, Finset.filter_image, Finset.card_image_of_injOn]
  · rw [Finset.card_filter, Finset.sum_product]
    simp only [cutCount, SimpleGraph.mem_edgeSet, Finset.card_filter]
  · exact (pair_map_injective hd).mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))

-- The edge indicators factor under the product measure.
private theorem moment {n : ℕ} (p : Set.Icc (0 : ℝ) 1)
    (t : Finset (Sym2 (Fin n))) (ht : ∀ i ∈ t, ¬ i.IsDiag) (r : ℝ) :
    let ν (i : Sym2 (Fin n)) : Measure Prop :=
      toNNReal p • Measure.dirac (¬ i.IsDiag) + toNNReal (σ p) • Measure.dirac False
    ∫ u : Sym2 (Fin n) → Prop,
      Real.exp (r * ((t.filter fun i => u i).card : ℝ)) ∂Measure.infinitePi ν =
        (1 + (p : ℝ) * (Real.exp r - 1)) ^ t.card := by
  intro ν
  let (i : Sym2 (Fin n)) : IsProbabilityMeasure (ν i) := ⟨by simp [ν]⟩
  let f (i : Sym2 (Fin n)) (v : Prop) := if i ∈ t ∧ v then Real.exp r else 1
  have hprod (u : Sym2 (Fin n) → Prop) :
      Real.exp (r * ((t.filter fun i => u i).card : ℝ)) = ∏ i, f i (u i) := by
    simp only [f, Finset.prod_ite, Finset.prod_const]
    have he : Finset.univ.filter (fun i => i ∈ t ∧ u i) = t.filter u := by
      ext i
      simp
    rw [he, ← Real.exp_nat_mul, mul_comm r, one_pow, mul_one]
  simp_rw [hprod]
  rw [Measure.infinitePi_eq_pi, integral_fintype_prod_eq_prod]
  have hf (i : Sym2 (Fin n)) :
      (∫ v : Prop, f i v ∂ν i) =
        if i ∈ t then 1 + (p : ℝ) * (Real.exp r - 1) else 1 := by
    by_cases hi : i ∈ t
    · have hnd := ht i hi
      simp only [ν, hnd, if_pos hi]
      rw [integral_add_measure Integrable.of_finite Integrable.of_finite]
      simp [f, hi, integral_dirac, NNReal.smul_def]
      ring
    · simp [f, hi, probReal_univ]
  simp_rw [hf]
  simp [Finset.prod_const]

private theorem cut_tail {n : ℕ} (p : Set.Icc (0 : ℝ) 1) {A B : Finset (Fin n)}
    (hd : Disjoint A B) (r z : ℝ) :
    (SimpleGraph.binomialRandom (Fin n) p).real
      {G | z ≤ r * (cutCount A B G : ℝ)} ≤
        Real.exp ((p : ℝ) * (Real.exp r - 1) * (A.card * B.card : ℕ) - z) := by
  let t := cut A B
  let ν (i : Sym2 (Fin n)) : Measure Prop :=
    toNNReal p • Measure.dirac (¬ i.IsDiag) + toNNReal (σ p) • Measure.dirac False
  let (i : Sym2 (Fin n)) : IsProbabilityMeasure (ν i) := ⟨by simp [ν]⟩
  let μ := Measure.infinitePi ν
  let C : Set (Sym2 (Fin n) → Prop) :=
    {u | z ≤ r * ((t.filter fun i => u i).card : ℝ)}
  let f (u : Sym2 (Fin n) → Prop) := Real.exp (r * ((t.filter fun i => u i).card : ℝ))
  have hC : MeasurableSet C := C.to_countable.measurableSet
  have hsub : ((fun (G : SimpleGraph (Fin n)) i => i ∈ G.edgeSet) ''
    {G | z ≤ r * (cutCount A B G : ℝ)}) ⊆ C := by
    rintro _ ⟨G, hG, rfl⟩
    simpa only [C, t, Set.mem_ofPred_eq, cut_count hd] using hG
  have hleft :
      (∫ u, C.indicator (fun _ => Real.exp z) u ∂μ) = μ.real C * Real.exp z := by
    rw [integral_indicator hC, setIntegral_const]
    rfl
  have hmono : (∫ u, C.indicator (fun _ => Real.exp z) u ∂μ) ≤ ∫ u, f u ∂μ := by
    apply integral_mono Integrable.of_finite Integrable.of_finite
    intro u
    by_cases hu : u ∈ C
    · rw [Set.indicator_of_mem hu]
      exact Real.exp_le_exp.mpr hu
    · rw [Set.indicator_of_notMem hu]
      exact (Real.exp_pos _).le
  rw [hleft, moment p t (fun _ => cut_off_diagonal hd) r] at hmono
  have hm : 1 + (p : ℝ) * (Real.exp r - 1) ≤ Real.exp ((p : ℝ) * (Real.exp r - 1)) := by
    linarith [Real.add_one_le_exp ((p : ℝ) * (Real.exp r - 1))]
  have hnn : 0 ≤ 1 + (p : ℝ) * (Real.exp r - 1) := by
    nlinarith [mul_nonneg p.2.1 (Real.exp_pos r).le, p.2.2]
  have hbound := hmono.trans (pow_le_pow_left₀ hnn hm t.card)
  rw [← Real.exp_nat_mul] at hbound
  have hfinal : μ.real C ≤ Real.exp ((p : ℝ) * (Real.exp r - 1) * (A.card * B.card : ℕ) - z) := by
    have h' := (le_div_iff₀ (Real.exp_pos z)).2 hbound
    have htCard : t.card = A.card * B.card := cut_card hd
    rw [← Real.exp_sub, htCard] at h'
    simpa only [mul_comm ((A.card * B.card : ℕ) : ℝ)] using h'
  rw [measureReal_def, SimpleGraph.binomialRandom_apply]
  exact (measureReal_mono (μ := μ) hsub).trans hfinal


private def degreeGood {n : ℕ} (m q : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  ∀ A B : Finset (Fin n), Disjoint A B → m ≤ B.card →
    ∃ A' ⊆ A, A.card ≤ A'.card + m ∧ ∀ a ∈ A', q ≤ (B.filter (G.Adj a)).card

private def growthGood {n : ℕ} (s q : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  ∀ X Y : Finset (Fin n), Disjoint X Y → X.card ≤ s →
    (∀ a ∈ X, q ≤ (Y.filter (G.Adj a)).card) →
      min s (2 * X.card) ≤ (Y.filter fun b => ∃ a ∈ X, G.Adj a b).card

private theorem degree_failure {n m : ℕ} (p : Set.Icc (0 : ℝ) 1)
    (q : ℕ) (hq : q = ⌈(p : ℝ) * (m : ℝ) / 8⌉₊) :
    (SimpleGraph.binomialRandom (Fin n) p).real {G | ¬ degreeGood m q G} ≤
      (4 : ℝ) ^ n * Real.exp (-(p : ℝ) * (m : ℝ)^2 / 4) := by
  let μ := SimpleGraph.binomialRandom (Fin n) p
  let T := Finset (Fin n) × Finset (Fin n)
  let E (ab : T) : Set (SimpleGraph (Fin n)) :=
    {G | Disjoint ab.1 ab.2 ∧ ab.1.card = m ∧ m ≤ ab.2.card ∧
      ∀ a ∈ ab.1, (ab.2.filter (G.Adj a)).card < q}
  have hsub : {G : SimpleGraph (Fin n) | ¬ degreeGood m q G} ⊆ ⋃ ab, E ab := by
    intro G hG
    by_contra hbad
    apply hG
    intro A B hd hB
    let C := A.filter fun a => q ≤ (B.filter (G.Adj a)).card
    have hCA : C ⊆ A := Finset.filter_subset _ _
    refine ⟨C, hCA, ?_, fun a ha => (Finset.mem_filter.mp ha).2⟩
    by_contra! hac
    have hdiff := Finset.card_sdiff_add_card_eq_card hCA
    obtain ⟨X, hX, hx⟩ := Finset.exists_subset_card_eq (show m ≤ (A \ C).card by omega)
    have hxA : X ⊆ A := hX.trans Finset.sdiff_subset
    apply hbad
    refine Set.mem_iUnion.mpr ⟨(X, B), hd.mono_left hxA, hx, hB, ?_⟩
    intro a ha
    exact lt_of_not_ge fun h => (Finset.mem_sdiff.mp (hX ha)).2
      (Finset.mem_filter.mpr ⟨hxA ha, h⟩)
  have hneg : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
    rw [Real.exp_neg]
    rw [one_div]
    exact (inv_le_inv₀ (Real.exp_pos _) (by norm_num)).2 Real.exp_one_gt_two.le
  have hE (ab : T) : μ.real (E ab) ≤ Real.exp (-(p : ℝ) * (m : ℝ)^2 / 4) := by
    by_cases h : Disjoint ab.1 ab.2 ∧ ab.1.card = m ∧ m ≤ ab.2.card
    · have hcontains : E ab ⊆
          {G | -(p : ℝ) * (m : ℝ)^2 / 8 ≤ (-1 : ℝ) * (cutCount ab.1 ab.2 G : ℝ)} := by
        intro G hG
        have hbound : (cutCount ab.1 ab.2 G : ℝ) ≤ (p : ℝ) * (m : ℝ)^2 / 8 := by
          rw [cutCount, Nat.cast_sum]
          calc
            _ ≤ ∑ _a ∈ ab.1, (p : ℝ) * (m : ℝ) / 8 := by
              apply Finset.sum_le_sum
              intro a ha
              exact (Nat.lt_ceil.mp (hq ▸ hG.2.2.2 a ha)).le
            _ = _ := by simp [h.2.1]; ring
        change -(p : ℝ) * (m : ℝ)^2 / 8 ≤ (-1 : ℝ) * (cutCount ab.1 ab.2 G : ℝ)
        linarith only [hbound]
      refine (measureReal_mono hcontains).trans ((cut_tail p h.1 _ _).trans ?_)
      apply Real.exp_le_exp.mpr
      rw [Nat.cast_mul, h.2.1]
      have hcard : (m : ℝ) ≤ ab.2.card := by exact_mod_cast h.2.2
      have h₁ := mul_le_mul_of_nonneg_left (show Real.exp (-1 : ℝ) - 1 ≤ -(1 / 2) by linarith [hneg]) p.2.1
      have h₂ := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ (m : ℝ) * ab.2.card by positivity)
      have h₃ := mul_le_mul_of_nonpos_left hcard (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr p.2.1) (Nat.cast_nonneg m))
      nlinarith only [h₂, h₃, mul_nonneg p.2.1 (sq_nonneg (m : ℝ))]
    · have he : E ab = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ hG =>
        h ⟨hG.1, hG.2.1, hG.2.2.1⟩
      simpa only [he, measureReal_empty] using (Real.exp_pos (-(p : ℝ) * (m : ℝ)^2 / 4)).le
  calc
    _ ≤ μ.real (⋃ ab, E ab) := measureReal_mono hsub
    _ ≤ ∑ ab, μ.real (E ab) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _ab : T, Real.exp (-(p : ℝ) * (m : ℝ)^2 / 4) :=
      Finset.sum_le_sum fun ab _ => hE ab
    _ = _ := by simp [T, Fintype.card_finset, ← mul_pow]

private theorem growth_failure {n m s q : ℕ} (hn : 1 ≤ n) (p : Set.Icc (0 : ℝ) 1)
    (hsm : 32 * s ≤ m) (hq : (p : ℝ) * m / 8 ≤ q)
    (hsmall : (n : ℝ)^3 * Real.exp (-(p : ℝ) * m / 16) ≤ 1) :
    (SimpleGraph.binomialRandom (Fin n) p).real {G | ¬ growthGood s q G} ≤
      4 * (n : ℝ)^5 * Real.exp (-(p : ℝ) * m / 16) := by
  let μ := SimpleGraph.binomialRandom (Fin n) p
  let b₀ := Real.exp (-(p : ℝ) * m / 16)
  let T (a b : ℕ) := {X : Finset (Fin n) // X.card = a} × {Y : Finset (Fin n) // Y.card = b}
  let E (a b : Fin (n + 1)) (xy : T a.val b.val) : Set (SimpleGraph (Fin n)) :=
    {G | 0 < a.val ∧ b.val ≤ s ∧ b.val ≤ 2 * a.val ∧
      Disjoint xy.1.val xy.2.val ∧ q * a.val ≤ cutCount xy.1.val xy.2.val G}
  have hsub : {G : SimpleGraph (Fin n) | ¬ growthGood s q G} ⊆ ⋃ a, ⋃ b, ⋃ xy, E a b xy := by
    intro G hG
    change ¬ growthGood s q G at hG
    unfold growthGood at hG
    push Not at hG
    obtain ⟨X, Y, hd, hXs, hdeg, hsmall⟩ := hG
    let Z := Y.filter fun b => ∃ a ∈ X, G.Adj a b
    have hZ : Z.card < min s (2 * X.card) := hsmall
    have ha : X.card ≤ n := by simpa using Finset.card_le_univ X
    have hb : Z.card ≤ n := by simpa using Finset.card_le_univ Z
    let a : Fin (n + 1) := ⟨X.card, by omega⟩
    let b : Fin (n + 1) := ⟨Z.card, by omega⟩
    have hcard : q * X.card ≤ cutCount X Z G := by
      unfold cutCount
      calc
        _ = ∑ _x ∈ X, q := by simp [Nat.mul_comm]
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro x hx
          have hEq : Z.filter (G.Adj x) = Y.filter (G.Adj x) := by
            ext y
            simp only [Z, Finset.mem_filter]
            exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, x, hx, h.2⟩, h.2⟩⟩
          rw [hEq]
          exact hdeg x hx
    refine Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨b,
      Set.mem_iUnion.mpr ⟨(⟨X, rfl⟩, ⟨Z, rfl⟩), ?_⟩⟩⟩
    exact ⟨by dsimp [a]; omega, by dsimp [b]; omega, by dsimp [a, b]; omega,
      hd.mono_right (Finset.filter_subset _ _), hcard⟩
  have hb₀ : 0 ≤ (n : ℝ)^3 * b₀ := by positivity
  have hE (a b : Fin (n + 1)) :
      μ.real (⋃ xy, E a b xy) ≤ (n : ℝ)^3 * b₀ := by
    by_cases h : 0 < a.val ∧ b.val ≤ s ∧ b.val ≤ 2 * a.val
    · have hterm (xy : T a.val b.val) : μ.real (E a b xy) ≤ b₀ ^ a.val := by
        by_cases hxy : Disjoint xy.1.val xy.2.val
        · have hEvent : E a b xy ⊆
              {G | (q * a.val : ℕ) ≤ (1 : ℝ) * (cutCount xy.1.val xy.2.val G : ℝ)} := by
            intro G hG
            rw [Set.mem_ofPred_eq, one_mul]
            exact_mod_cast hG.2.2.2.2
          refine (measureReal_mono hEvent).trans ((cut_tail p hxy 1 _).trans ?_)
          rw [← Real.exp_nat_mul]
          apply Real.exp_le_exp.mpr
          rw [Nat.cast_mul, Nat.cast_mul, xy.1.2, xy.2.2]
          have hs' : (32 : ℝ) * b.val ≤ m := by exact_mod_cast (show 32 * b.val ≤ m by omega)
          have h₁ := mul_le_mul_of_nonneg_left
            (show Real.exp 1 - 1 ≤ 2 by linarith [Real.exp_one_lt_three]) p.2.1
          have h₂ := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ (a.val : ℝ) * b.val by positivity)
          have h₃ := mul_le_mul_of_nonneg_left hs' (mul_nonneg p.2.1 (Nat.cast_nonneg a.val))
          have h₄ := mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg a.val)
          nlinarith only [h₂, h₃, h₄]
        · have he : E a b xy = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ hG =>
            hxy hG.2.2.2.1
          simpa only [he, measureReal_empty] using (pow_nonneg (Real.exp_pos _).le a.val)
      have hcard : (Fintype.card (T a.val b.val) : ℝ) ≤ (n : ℝ) ^ (3 * a.val) := by
        simp only [T, Fintype.card_prod, Fintype.card_finset_len, Fintype.card_fin, Nat.cast_mul]
        have hc₁ : (n.choose a.val : ℝ) ≤ (n : ℝ) ^ a.val := by exact_mod_cast n.choose_le_pow a.val
        have hc₂ : (n.choose b.val : ℝ) ≤ (n : ℝ) ^ b.val := by exact_mod_cast n.choose_le_pow b.val
        refine (mul_le_mul hc₁ hc₂ (Nat.cast_nonneg _) (by positivity)).trans ?_
        rw [← pow_add]
        exact pow_le_pow_right₀ (by exact_mod_cast hn) (by omega)
      calc
        _ ≤ ∑ xy, μ.real (E a b xy) := measureReal_iUnion_fintype_le _
        _ ≤ ∑ _xy : T a.val b.val, b₀ ^ a.val :=
          Finset.sum_le_sum fun xy _ => hterm xy
        _ ≤ ((n : ℝ)^3 * b₀) ^ a.val := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow]
          rw [← pow_mul]
          exact mul_le_mul_of_nonneg_right hcard (by positivity)
        _ ≤ _ := by simpa using pow_le_pow_of_le_one hb₀ hsmall (show 1 ≤ a.val by omega)
    · have he (xy : T a.val b.val) : E a b xy = ∅ := Set.eq_empty_iff_forall_notMem.mpr
        fun _ hG => h ⟨hG.1, hG.2.1, hG.2.2.1⟩
      simpa only [he, Set.iUnion_empty, measureReal_empty] using hb₀
  calc
    _ ≤ μ.real (⋃ a, ⋃ b, ⋃ xy, E a b xy) := measureReal_mono hsub
    _ ≤ ∑ a, μ.real (⋃ b, ⋃ xy, E a b xy) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ (a : Fin (n + 1)), ∑ (b : Fin (n + 1)), (n : ℝ)^3 * b₀ := by
      exact Finset.sum_le_sum fun a _ => (measureReal_iUnion_fintype_le _).trans
        (Finset.sum_le_sum fun b _ => hE a b)
    _ = (n + 1 : ℝ)^2 * ((n : ℝ)^3 * b₀) := by simp; ring
    _ ≤ _ := by
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have h := pow_le_pow_left₀ (show 0 ≤ n + (1 : ℝ) by positivity)
        (show (n : ℝ) + 1 ≤ 2 * n by linarith) 2
      calc
        _ ≤ (2 * (n : ℝ))^2 * ((n : ℝ)^3 * b₀) := mul_le_mul_of_nonneg_right h hb₀
        _ = _ := by simp [b₀]; ring

private theorem power_exp_tends {α c : ℝ} (ha : 0 < α) (hc : 0 < c) (j : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ)^j * Real.exp (-c * (n : ℝ)^α)) atTop (𝓝 0) := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((j : ℝ) / α) c hc).comp
    ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop)
  refine ht.congr fun n => ?_
  change ((n : ℝ)^α)^((j : ℝ) / α) * Real.exp (-c * (n : ℝ)^α) =
    (n : ℝ)^j * Real.exp (-c * (n : ℝ)^α)
  rw [← Real.rpow_mul (by positivity), show α * ((j : ℝ) / α) = j by field_simp, Real.rpow_natCast]

private noncomputable def exponent (κ : ℝ) : ℝ := min κ 1 / 16
private noncomputable def layerCount (κ : ℝ) (n : ℕ) : ℕ := ⌈(n : ℝ)^exponent κ⌉₊
private noncomputable def layerHalf (κ : ℝ) (n : ℕ) : ℕ := n / (12 * layerCount κ n)
private noncomputable def cutSize (κ : ℝ) (n : ℕ) : ℕ := ⌈(n : ℝ)^(1 - min κ 1 / 4)⌉₊

private theorem large_scales {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ n : ℕ in atTop,
      48 ≤ n ∧ 0 < layerCount κ n ∧ layerHalf κ n ≤ n / 48 ∧
      layerCount κ n * (2 * layerHalf κ n) ≤ n / 6 ∧
      0 < cutSize κ n ∧ cutSize κ n ≤ 2 ^ layerCount κ n ∧
      32 * cutSize κ n ≤ layerHalf κ n ∧
      (n : ℝ) ^ (1 - exponent κ) / 48 ≤ layerHalf κ n := by
  let α := exponent κ
  have hα : 0 < α := by unfold α exponent; positivity
  have hα' : α ≤ 1 / 16 := by unfold α exponent; linarith [min_le_right κ (1 : ℝ)]
  have hev {a : ℝ} (ha : 0 < a) (C : ℝ) :
      ∀ᶠ n : ℕ in atTop, C ≤ (n : ℝ)^a :=
    eventually_atTop.mpr
      (tendsto_atTop_atTop.mp ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop) C)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [eventually_ge_atTop (48 : ℕ), hev hα 4,
    hev (show 0 < 1 - α by linarith) 48, hev (show 0 < 3 * α by positivity) 3072,
    (power_exp_tends hα hlog 1).eventually_le_const (by norm_num : (0 : ℝ) < 1)]
    with n hn hL hm hs htwo
  let L := layerCount κ n
  let m := layerHalf κ n
  let s := cutSize κ n
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hnpos : 0 < (n : ℝ) := by positivity
  have hLlower : (n : ℝ)^α ≤ L := Nat.le_ceil _
  have hLupper : (L : ℝ) ≤ 2 * (n : ℝ)^α := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ (n : ℝ)^α by positivity)
    change (L : ℝ) < (n : ℝ)^α + 1 at h
    linarith
  have hL4 : 4 ≤ L := by exact_mod_cast hL.trans hLlower
  have hd : 0 < 12 * L := by omega
  have hdiv : (12 * L) * m ≤ n := Nat.mul_div_le n _
  have hD : n < (12 * L) * (m + 1) := by
    have h₁ := Nat.div_add_mod n (12 * L)
    have h₂ := Nat.mod_lt n hd
    rw [Nat.mul_add, Nat.mul_one]
    change 12 * L * m + n % (12 * L) = n at h₁
    omega
  have hm₀ : m ≤ n / 48 := by
    apply (Nat.le_div_iff_mul_le (by decide)).2
    have hh := Nat.mul_le_mul_right m (show 48 ≤ 12 * L by omega)
    rw [Nat.mul_comm m 48]
    exact hh.trans hdiv
  have hm₁ : L * (2 * m) ≤ n / 6 := by
    apply (Nat.le_div_iff_mul_le (by decide)).2
    calc
      L * (2 * m) * 6 = (12 * L) * m := by ring
      _ ≤ n := hdiv
  have hmul : (n : ℝ) ^ (1 - α) * (n : ℝ)^α = n := by
    rw [← Real.rpow_add hnpos, sub_add_cancel, Real.rpow_one]
  have hmr : (n : ℝ)^(1 - α) / 48 ≤ m := by
    have hDr : (n : ℝ) < 12 * L * ((m : ℝ) + 1) := by exact_mod_cast hD
    have hbound : (n : ℝ) ^ (1 - α) ≤ 24 * ((m : ℝ) + 1) := by
      apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hnpos α)
      rw [hmul]
      nlinarith [mul_le_mul_of_nonneg_right hLupper
        (show 0 ≤ 12 * ((m : ℝ) + 1) by positivity)]
    linarith
  have hsr : (n : ℝ)^(1 - 4 * α) ≤ s := by
    change (n : ℝ)^(1 - 4 * α) ≤ (⌈(n : ℝ)^(1 - min κ 1 / 4)⌉₊ : ℕ)
    rw [show 1 - min κ 1 / 4 = 1 - 4 * α by unfold α exponent; ring]
    exact Nat.le_ceil _
  have hspos : 0 < s := by
    exact_mod_cast (Real.rpow_pos_of_pos hnpos (1 - 4 * α)).trans_le hsr
  have hsup : (s : ℝ) ≤ 2 * (n : ℝ)^(1 - 4 * α) := by
    have h := Nat.ceil_lt_add_one
      (show 0 ≤ (n : ℝ)^(1 - min κ 1 / 4) by positivity)
    change (s : ℝ) < (n : ℝ)^(1 - min κ 1 / 4) + 1 at h
    rw [show 1 - min κ 1 / 4 = 1 - 4 * α by unfold α exponent; ring] at h
    linarith [Real.one_le_rpow hn₁ (show 0 ≤ 1 - 4 * α by linarith)]
  have hsm : 32 * s ≤ m := by
    have hmul' : (n : ℝ) ^ (1 - 4 * α) * (n : ℝ)^(3 * α) = (n : ℝ)^(1 - α) := by
      rw [← Real.rpow_add hnpos]
      congr 1
      ring
    have hh := mul_le_mul_of_nonneg_left hs (show 0 ≤ (n : ℝ)^(1 - 4 * α) by positivity)
    rw [hmul'] at hh
    exact_mod_cast (show (32 : ℝ) * s ≤ m by linarith)
  have hsL : s ≤ 2 ^ L := by
    have hsn : s ≤ n := by omega
    refine hsn.trans ?_
    have htwo' : (n : ℝ) * Real.exp (-(Real.log 2 * (n : ℝ)^α)) ≤ 1 := by
      simpa only [pow_one, neg_mul] using htwo
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), one_mul] at htwo'
    have hTwo : (n : ℝ) ≤ (2 : ℝ)^L := by
      calc
        _ ≤ Real.exp (Real.log 2 * (n : ℝ)^α) := htwo'
        _ ≤ Real.exp (L * Real.log 2) := Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hLlower hlog.le])
        _ = _ := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    exact_mod_cast hTwo
  exact ⟨hn, by omega, hm₀, hm₁, hspos, hsL, hsm, hmr⟩

private theorem average_bounds {n m : ℕ} {κ α : ℝ}
    (hn : 0 < n) (p : Set.Icc (0 : ℝ) 1) (hp : (n : ℝ)^(-1 + κ) < (p : ℝ))
    (hm : (n : ℝ)^(1 - α) / 48 ≤ m) :
    (n : ℝ)^(κ - α) / 48 ≤ (p : ℝ)*m ∧
      (n : ℝ) * (n : ℝ)^(κ - 2 * α) / 2304 ≤ (p : ℝ) * (m : ℝ)^2 := by
  have hp' : 0 < (n : ℝ) := by exact_mod_cast hn
  have h₁ : (n : ℝ)^(-1 + κ) * (n : ℝ)^(1 - α) = (n : ℝ)^(κ - α) := by
    rw [← Real.rpow_add hp']
    congr 1
    ring
  have h₂ : (n : ℝ)^(κ - α) * (n : ℝ)^(1 - α) = (n : ℝ) * (n : ℝ)^(κ - 2 * α) := by
    calc
      _ = (n : ℝ)^(1 + (κ - 2 * α)) := by
        rw [← Real.rpow_add hp']
        congr 1
        ring
      _ = _ := by rw [Real.rpow_add hp', Real.rpow_one]
  have ha : (n : ℝ)^(κ - α) / 48 ≤ (p : ℝ)*m := by
    rw [← h₁, mul_div_assoc]
    exact mul_le_mul hp.le hm (by positivity) p.2.1
  refine ⟨ha, ?_⟩
  have hb := mul_le_mul ha hm (by positivity) (mul_nonneg p.2.1 (Nat.cast_nonneg m))
  rw [div_mul_div_comm, h₂] at hb
  linarith only [hb]

theorem result : OMA.R_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro κ hκ δ hδ
  let α := exponent κ
  have hα : α ≤ κ / 16 := by unfold α exponent; linarith [min_le_left κ (1 : ℝ)]
  have hα₁ : 0 < κ - α := by linarith
  have hα₂ : 0 < κ - 2 * α := by linarith
  have ht := (tendsto_rpow_atTop hα₂).comp tendsto_natCast_atTop_atTop
  have ht₁ : Tendsto (fun n : ℕ => Real.exp (-(n : ℝ))) atTop (𝓝 0) :=
    (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).comp tendsto_natCast_atTop_atTop
  have ht₂ : Tendsto
      (fun n : ℕ => 4 * ((n : ℝ)^5 * Real.exp (-(1 / 768) * (n : ℝ)^(κ - α)))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (power_exp_tends hα₁ (show (0 : ℝ) < 1 / 768 by norm_num) 5).const_mul 4
  have hsmall : 0 < min 1 (δ / 2) := lt_min one_pos (half_pos hδ)
  have hev := (large_scales hκ).and
    ((eventually_atTop.mpr (tendsto_atTop_atTop.mp ht (9216 * (Real.log 4 + 1)))).and
      ((ht₁.eventually_lt_const (half_pos hδ)).and (ht₂.eventually_lt_const hsmall)))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨N, fun n hn p hp => ?_⟩
  obtain ⟨⟨hn₁, hL, hm₁, hmL, hs, hsL, hsm, hmr⟩, hpow, hsmall₁, hsmall₂⟩ := hN n hn
  let L := layerCount κ n
  let m := layerHalf κ n
  let s := cutSize κ n
  let q := ⌈(p : ℝ) * (m : ℝ) / 8⌉₊
  let μ := SimpleGraph.binomialRandom (Fin n) p
  let P : Set (SimpleGraph (Fin n)) := {G | degreeGood m q G}
  let Q : Set (SimpleGraph (Fin n)) := {G | growthGood s q G}
  obtain ⟨ha, hb⟩ := average_bounds (show 0 < n by omega) p hp hmr
  change (n : ℝ)^(κ - α) / 48 ≤ (p : ℝ) * m at ha
  change (n : ℝ) * (n : ℝ)^(κ - 2 * α) / 2304 ≤ (p : ℝ) * (m : ℝ)^2 at hb
  change 9216 * (Real.log 4 + 1) ≤ (n : ℝ)^(κ - 2 * α) at hpow
  have hN₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hp₁ : μ.real Pᶜ < δ / 2 := by
    refine (degree_failure p q rfl).trans_lt ?_
    have hnum : (4 : ℝ) ^ n * Real.exp (-(p : ℝ) * (m : ℝ)^2 / 4) ≤ Real.exp (-(n : ℝ)) := by
      have hf : (4 : ℝ)^n = Real.exp (n * Real.log 4) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      rw [hf, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith only [hb, mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg n)]
    exact hnum.trans_lt hsmall₁
  have hE : Real.exp (-(p : ℝ) * (m : ℝ) / 16) ≤
      Real.exp (-(1 / 768) * (n : ℝ)^(κ - α)) := by
    apply Real.exp_le_exp.mpr
    linarith
  have hG : 4 * (n : ℝ)^5 * Real.exp (-(p : ℝ) * (m : ℝ) / 16) < min 1 (δ / 2) := by
    exact (mul_le_mul_of_nonneg_left hE (by positivity)).trans_lt (by simpa only [mul_assoc] using hsmall₂)
  have hsmall : (n : ℝ)^3 * Real.exp (-(p : ℝ) * (m : ℝ) / 16) ≤ 1 := by
    have h₃ : (n : ℝ)^3 ≤ (n : ℝ)^5 := pow_le_pow_right₀ hN₁ (by decide)
    have h₅ : (n : ℝ)^5 ≤ 4 * (n : ℝ)^5 := by linarith [pow_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) 5]
    exact (mul_le_mul_of_nonneg_right (h₃.trans h₅) (by positivity)).trans
      (hG.le.trans (min_le_left _ _))
  have hp₂ : μ.real Qᶜ < δ / 2 :=
    (growth_failure (show 1 ≤ n by omega) p hsm (Nat.le_ceil _) hsmall).trans_lt
      (hG.trans_le (min_le_right _ _))
  have hPQ : 1 - δ < μ.real (P ∩ Q) := by
    have hP : μ.real Pᶜ = 1 - μ.real P := by
      rw [measureReal_compl (OMA.R_mo_485458_R1_H3_R1_H3_R1.measurable_graph P), probReal_univ]
    have hlow : μ.real P - μ.real Qᶜ ≤ μ.real (P ∩ Q) := by
      simpa only [Set.sdiff_compl] using (le_measureReal_sdiff (μ := μ) (s₁ := P) (s₂ := Qᶜ))
    linarith
  refine hPQ.trans_le (measureReal_mono ?_)
  intro G hG x hx
  dsimp only
  intro A B hA hB hsep
  change m ≤ n / 48 at hm₁
  have hAl : 2 * m ≤ A.card := by omega
  have hBl : L * (2 * m) ≤ B.card := hB ▸ hmL
  rcases hsep with hAB | hBA
  · obtain ⟨A', hA', hAc, hAr⟩ :=
      forward_layers hG.1 hG.2 hx hAl hBl hAB hL hs hsL
    exact ⟨A', hA', hAc.trans (Nat.add_le_add_left hm₁ _), fun a ha => by
      obtain ⟨B', hB', hBc, hBr⟩ := hAr a ha
      exact ⟨B', hB', hBc, fun b hb => Or.inl (hBr b hb)⟩⟩
  · have hx' : Function.Injective (fun i => - x i) := fun a b h => hx (neg_injective h)
    have hlo : ∀ a ∈ A, ∀ b ∈ B, -x a < -x b :=
      fun a ha b hb => neg_lt_neg (hBA b hb a ha)
    obtain ⟨A', hA', hAc, hAr⟩ :=
      forward_layers hG.1 hG.2 hx' hAl hBl hlo hL hs hsL
    refine ⟨A', hA', hAc.trans (Nat.add_le_add_left hm₁ _), fun a ha => ?_⟩
    obtain ⟨B', hB', hBc, hBr⟩ := hAr a ha
    refine ⟨B', hB', hBc, fun b hb => Or.inr ?_⟩
    apply Relation.transGen_swap.mp
    exact Relation.TransGen.mono
      (fun _ _ h => ⟨neg_lt_neg_iff.mp h.1, h.2.symm⟩) _ _ (hBr b hb)

end OMA.P_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2

theorem OMA.solution : OMA.R_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1.H1 :=
  OMA.R_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1.main
    OMA.P_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1.result
    OMA.P_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2.result
