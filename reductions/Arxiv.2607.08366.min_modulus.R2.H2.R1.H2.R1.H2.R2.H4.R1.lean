import OMAReductions.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-
# Structural and algebraic reduction for modulus 462

For N = 462 = 2 * 3 * 7 * 11, any counterexample A to the projected subset-sum
capacity property is a 9-element generating subset of ZMod 462 containing 0 with
no unit pairwise differences and injective centered subset sums at every anchor.

This reduction establishes:
1. Unified sub-class zero-block overflow bounds (giving both global residue-class
   capacities mod d | 462 and sharper capacities inside the mod-3 zero fiber).
2. Affine invariance of bad sets, minority-even normalization (at most 4 evens),
   and global minimum opposite-parity gcd normalization g in {3, 7, 11, 21, 33, 77, 231}.
3. Pure algebraic elimination of g = 231 and g = 77 via the mod-77 capacity bound (<= 3).
4. Pure algebraic elimination of g = 33 via exact saturation of the mod-33 (<= 4)
   and mod-77 (<= 3) zero classes against a nonzero even element.
5. Pure algebraic elimination of g = 3 with a single even mod-3 outsider, via the
   sharper ZMod 154 sub-capacity bounds mod 42 (<= 2) and mod 66 (<= 2) inside
   the 8-element mod-3 zero fiber.
6. Canonical affine-minimal reduction to four strictly simpler subproblems:
   - H1: g in {7, 11, 21}
   - H2: g = 3 with a unique odd mod-3 outsider
   - H3: g = 3 with exactly two mod-3 outsiders (child affine-minimal)
   - H4: g = 3 with at least three mod-3 outsiders (full affine-minimal)
-/

open Finset

namespace OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H4_R1

private abbrev V := ZMod 462

private def centeredSum (a : V) (S : Finset V) : V :=
  ∑ x ∈ S, (x - a)

private def CapacityViolation (A : Finset V) : Prop :=
  ∃ a ∈ A, ∃ d : ℕ, 0 < d ∧ d ∣ 462 ∧ ∃ r < d,
    462 / d < ((A.erase a).powerset.filter (fun S => (centeredSum a S).val % d = r)).card

private def Collision (A : Finset V) : Prop :=
  ∃ a ∈ A, ∃ S T : Finset V,
    S ⊆ A.erase a ∧ T ⊆ A.erase a ∧ S ≠ T ∧ centeredSum a S = centeredSum a T

private def Bad (A : Finset V) : Prop :=
  A.card = 9 ∧ (0 : V) ∈ A ∧ AddSubgroup.closure (A : Set V) = ⊤ ∧
    (∀ a ∈ A, ∀ b ∈ A, ¬ IsUnit (b - a)) ∧ ¬ Collision A

private def CrossGcdMin (A : Finset V) (g : ℕ) : Prop :=
  ∀ x ∈ A, x.val % 2 = 0 → ∀ y ∈ A, y.val % 2 = 1 → g ≤ (y - x).val.gcd 462

/- Section 1: Basic ZMod 462 modular arithmetic and Collision <-> CapacityViolation -/

private theorem collision_violation {A : Finset V} (h : Collision A) : CapacityViolation A := by
  obtain ⟨a, ha, S, T, hS, hT, hne, heq⟩ := h
  refine ⟨a, ha, 462, by decide, dvd_refl 462, (centeredSum a S).val, (centeredSum a S).val_lt, ?_⟩
  have hsub : ({S, T} : Finset (Finset V)) ⊆
      (A.erase a).powerset.filter (fun U => (centeredSum a U).val % 462 = (centeredSum a S).val) := by
    intro U hU
    simp only [mem_insert, mem_singleton] at hU
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_, ?_⟩
    · rcases hU with hU | hU
      · rw [hU]; exact hS
      · rw [hU]; exact hT
    · rcases hU with hU | hU
      · rw [hU]; exact Nat.mod_eq_of_lt (centeredSum a S).val_lt
      · rw [hU, ← heq]; exact Nat.mod_eq_of_lt (centeredSum a S).val_lt
  have hcard : ({S, T} : Finset (Finset V)).card = 2 := card_pair hne
  have hle := card_le_card hsub
  rw [hcard] at hle
  omega

private theorem card_residue_class {d : ℕ} (hd : d ∣ 462) (hpos : 0 < d) {r : ℕ} (hr : r < d) :
    (Finset.univ.filter (fun y : V => y.val % d = r)).card = 462 / d := by
  have hq : d * (462 / d) = 462 := Nat.mul_div_cancel' hd
  have hbi :
      Finset.univ.filter (fun y : V => y.val % d = r) =
      (Finset.range (462 / d)).image (fun k => ((r + d * k : ℕ) : V)) := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_range]
    constructor
    · intro hy
      refine ⟨y.val / d, ?_, ?_⟩
      · have hlt : y.val < d * (462 / d) := hq.symm ▸ y.val_lt
        exact (Nat.div_lt_iff_lt_mul hpos).mpr (by rw [mul_comm]; exact hlt)
      · have hdiv : y.val % d + d * (y.val / d) = y.val := Nat.mod_add_div y.val d
        rw [hy] at hdiv
        rw [hdiv, ZMod.natCast_zmod_val]
    · rintro ⟨k, hk, rfl⟩
      have hlt : r + d * k < 462 := by
        have hk1 : k + 1 ≤ 462 / d := hk
        calc r + d * k < d + d * k := by omega
          _ = d * (k + 1) := by ring
          _ ≤ d * (462 / d) := Nat.mul_le_mul_left d hk1
          _ = 462 := hq
      rw [ZMod.val_natCast_of_lt hlt, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  rw [hbi, card_image_of_injOn, card_range]
  intro k₁ hk₁ k₂ hk₂ heq
  rw [mem_coe, mem_range] at hk₁ hk₂
  have h1 : r + d * k₁ < 462 := by
    calc r + d * k₁ < d + d * k₁ := by omega
      _ = d * (k₁ + 1) := by ring
      _ ≤ d * (462 / d) := Nat.mul_le_mul_left d hk₁
      _ = 462 := hq
  have h2 : r + d * k₂ < 462 := by
    calc r + d * k₂ < d + d * k₂ := by omega
      _ = d * (k₂ + 1) := by ring
      _ ≤ d * (462 / d) := Nat.mul_le_mul_left d hk₂
      _ = 462 := hq
  have hv := congrArg ZMod.val heq
  rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
  have hmul : d * k₁ = d * k₂ := by omega
  exact Nat.eq_of_mul_eq_mul_left hpos hmul

private theorem val_add_mod {d : ℕ} (hd : d ∣ 462) (x y : V) :
    (x + y).val % d = (x.val + y.val) % d := by
  rw [ZMod.val_add]
  exact Nat.mod_mod_of_dvd _ hd

private theorem val_sub_eq_mod {d : ℕ} (hd : d ∣ 462) (x y : V) :
    (x - y).val % d = 0 ↔ x.val % d = y.val % d := by
  have h : (x - y) + y = x := sub_add_cancel x y
  have hmod := congrArg (fun z : V => z.val % d) h
  rw [val_add_mod hd] at hmod
  constructor
  · intro h0
    rw [← hmod, Nat.add_mod, h0, zero_add, Nat.mod_mod]
  · intro hxy
    have h1 : ((x - y).val % d + y.val % d) % d = y.val % d := by
      rw [← Nat.add_mod, hmod, hxy]
    by_cases hd0 : d = 0
    · subst hd0; omega
    · have hpos : 0 < d := Nat.pos_of_ne_zero hd0
      have ha : (x - y).val % d < d := Nat.mod_lt _ hpos
      have hb : y.val % d < d := Nat.mod_lt _ hpos
      by_cases hlt : (x - y).val % d + y.val % d < d
      · rw [Nat.mod_eq_of_lt hlt] at h1; omega
      · have hge : d ≤ (x - y).val % d + y.val % d := by omega
        have hsub : (x - y).val % d + y.val % d - d < d := by omega
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub] at h1
        omega

private theorem val_sum_mod_zero {d : ℕ} (hd : d ∣ 462) {ι : Type*} (S : Finset ι) (f : ι → V)
    (hf : ∀ i ∈ S, (f i).val % d = 0) :
    (∑ i ∈ S, f i).val % d = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi, val_add_mod hd, Nat.add_mod]
    rw [hf i (mem_insert_self i s), ih (fun j hj => hf j (mem_insert_of_mem hj))]
    simp

/- Section 2: Unified sub-class zero-block overflow lemma -/

private theorem sub_class_overflow {A B : Finset V} (hA : ¬ Collision A) (hBA : B ⊆ A)
    {a : V} (ha : a ∈ B) {d m : ℕ} (hd : d ∣ 462) (hpos : 0 < d)
    (hmd : m ∣ d) (hmpos : 0 < m)
    (hBmod : ∀ x ∈ B, x.val % m = a.val % m)
    {T : Finset V} (hTB : T ⊆ B.erase a)
    (hTmod : ∀ x ∈ T, (x - a).val % d = 0)
    (hover : (d / m) * ((462 / d) / 2 ^ T.card) < 2 ^ (B.card - 1 - T.card)) : False := by
  classical
  let R := (B.erase a) \ T
  have hdisj : Disjoint T R := disjoint_sdiff
  have hTR : T ∪ R = B.erase a := Finset.union_sdiff_of_subset hTB
  have hRcard : R.card = B.card - 1 - T.card := by
    rw [card_sdiff, Finset.inter_eq_left.mpr hTB, card_erase_of_mem ha]
  have hinj_sum : ∀ S₁ S₂ : Finset V, S₁ ⊆ B.erase a → S₂ ⊆ B.erase a →
      centeredSum a S₁ = centeredSum a S₂ → S₁ = S₂ := by
    intro S₁ S₂ h1 h2 heq
    by_contra hne
    exact hA ⟨a, hBA ha, S₁, S₂, h1.trans (erase_subset_erase a hBA),
      h2.trans (erase_subset_erase a hBA), hne, heq⟩
  have hfiber_bound : ∀ c < d,
      (R.powerset.filter (fun S₂ => (centeredSum a S₂).val % d = c)).card ≤
        (462 / d) / 2 ^ T.card := by
    intro c hc
    let Fc := R.powerset.filter (fun S₂ => (centeredSum a S₂).val % d = c)
    have hmul : Fc.card * 2 ^ T.card ≤ 462 / d := by
      have hcard_prod : (Fc ×ˢ T.powerset).card = Fc.card * 2 ^ T.card := by
        rw [card_product, card_powerset]
      rw [← hcard_prod, ← card_residue_class hd hpos hc]
      refine Finset.card_le_card_of_injOn (fun p => centeredSum a (p.1 ∪ p.2)) ?_ ?_
      · intro p hp
        rcases mem_product.mp hp with ⟨h1, h2⟩
        rcases mem_filter.mp h1 with ⟨_, hmod2⟩
        have hS1 : p.2 ⊆ T := mem_powerset.mp h2
        have hdisj12 : Disjoint p.1 p.2 :=
          (disjoint_of_subset_left (mem_powerset.mp (mem_filter.mp h1).1) hdisj.symm).mono_right hS1
        have hsum_u : centeredSum a (p.1 ∪ p.2) = centeredSum a p.1 + centeredSum a p.2 := by
          unfold centeredSum
          exact sum_union hdisj12
        have hzero : (centeredSum a p.2).val % d = 0 :=
          val_sum_mod_zero hd p.2 (fun x => x - a) (fun x hx => hTmod x (hS1 hx))
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        dsimp only
        rw [hsum_u, val_add_mod hd, Nat.add_mod, hmod2, hzero, add_zero,
          Nat.mod_eq_of_lt hc]
      · intro p hp q hq heq
        rcases mem_product.mp hp with ⟨hp1, hp2⟩
        rcases mem_product.mp hq with ⟨hq1, hq2⟩
        have hp1R : p.1 ⊆ R := mem_powerset.mp (mem_filter.mp hp1).1
        have hp2T : p.2 ⊆ T := mem_powerset.mp hp2
        have hq1R : q.1 ⊆ R := mem_powerset.mp (mem_filter.mp hq1).1
        have hq2T : q.2 ⊆ T := mem_powerset.mp hq2
        have hpU : p.1 ∪ p.2 ⊆ B.erase a := by
          rw [← hTR]; exact union_subset (hp1R.trans subset_union_right) (hp2T.trans subset_union_left)
        have hqU : q.1 ∪ q.2 ⊆ B.erase a := by
          rw [← hTR]; exact union_subset (hq1R.trans subset_union_right) (hq2T.trans subset_union_left)
        have hu : p.1 ∪ p.2 = q.1 ∪ q.2 := hinj_sum _ _ hpU hqU heq
        have h1eq : p.1 = q.1 := by
          ext x
          have hmem := Finset.ext_iff.mp hu x
          constructor
          · intro hx
            have hxR : x ∈ R := hp1R hx
            have hxnotT : x ∉ T := disjoint_right.mp hdisj hxR
            rcases mem_union.mp (hmem.mp (mem_union_left _ hx)) with h | h
            · exact h
            · exact (hxnotT (hq2T h)).elim
          · intro hx
            have hxR : x ∈ R := hq1R hx
            have hxnotT : x ∉ T := disjoint_right.mp hdisj hxR
            rcases mem_union.mp (hmem.mpr (mem_union_left _ hx)) with h | h
            · exact h
            · exact (hxnotT (hp2T h)).elim
        have h2eq : p.2 = q.2 := by
          ext x
          have hmem := Finset.ext_iff.mp hu x
          constructor
          · intro hx
            have hxT : x ∈ T := hp2T hx
            have hxnotR : x ∉ R := disjoint_left.mp hdisj hxT
            rcases mem_union.mp (hmem.mp (mem_union_right _ hx)) with h | h
            · exact (hxnotR (hq1R h)).elim
            · exact h
          · intro hx
            have hxT : x ∈ T := hq2T hx
            have hxnotR : x ∉ R := disjoint_left.mp hdisj hxT
            rcases mem_union.mp (hmem.mpr (mem_union_right _ hx)) with h | h
            · exact (hxnotR (hp1R h)).elim
            · exact h
        exact Prod.ext h1eq h2eq
    exact (Nat.le_div_iff_mul_le (by positivity)).mpr hmul
  let C := (Finset.range d).filter (fun c => c % m = 0)
  have hCcard : C.card = d / m := by
    have hq : m * (d / m) = d := Nat.mul_div_cancel' hmd
    have hbi : C = (Finset.range (d / m)).image (fun k => m * k) := by
      ext c
      simp only [C, mem_filter, mem_range, mem_image]
      constructor
      · rintro ⟨hc, hcm⟩
        refine ⟨c / m, ?_, ?_⟩
        · have hlt : c < m * (d / m) := hq.symm ▸ hc
          exact (Nat.div_lt_iff_lt_mul hmpos).mpr (by rw [mul_comm]; exact hlt)
        · have hdiv := Nat.mod_add_div c m
          rw [hcm, zero_add] at hdiv
          exact hdiv
      · rintro ⟨k, hk, rfl⟩
        refine ⟨?_, Nat.mul_mod_right m k⟩
        calc m * k < m * (d / m) := Nat.mul_lt_mul_of_pos_left hk hmpos
          _ = d := hq
    rw [hbi, card_image_of_injOn, card_range]
    intro k₁ _ k₂ _ heq
    exact Nat.eq_of_mul_eq_mul_left hmpos heq
  have hm462 : m ∣ 462 := dvd_trans hmd hd
  have hpart : R.powerset = C.biUnion (fun c =>
      R.powerset.filter (fun S₂ => (centeredSum a S₂).val % d = c)) := by
    ext S₂
    simp only [mem_biUnion, mem_filter, C, mem_range]
    constructor
    · intro hS₂
      have hS₂B : S₂ ⊆ B := (mem_powerset.mp hS₂).trans (sdiff_subset.trans (erase_subset a B))
      have hmodm : (centeredSum a S₂).val % m = 0 := by
        refine val_sum_mod_zero hm462 S₂ (fun x => x - a) ?_
        intro x hx
        exact (val_sub_eq_mod hm462 x a).mpr (hBmod x (hS₂B hx))
      refine ⟨(centeredSum a S₂).val % d, ⟨Nat.mod_lt _ hpos, ?_⟩, hS₂, rfl⟩
      rw [Nat.mod_mod_of_dvd _ hmd, hmodm]
    · rintro ⟨_, _, hS₂, _⟩
      exact hS₂
  have hle : R.powerset.card ≤ C.card * ((462 / d) / 2 ^ T.card) := by
    calc R.powerset.card
        = (C.biUnion (fun c =>
            R.powerset.filter (fun S₂ => (centeredSum a S₂).val % d = c))).card := by
              conv_lhs => rw [hpart]
      _ ≤ ∑ c ∈ C, (R.powerset.filter (fun S₂ => (centeredSum a S₂).val % d = c)).card :=
            card_biUnion_le
      _ ≤ ∑ _c ∈ C, ((462 / d) / 2 ^ T.card) := by
            refine sum_le_sum ?_
            intro c hc
            exact hfiber_bound c (mem_range.mp (mem_filter.mp hc).1)
      _ = C.card * ((462 / d) / 2 ^ T.card) := by rw [sum_const, smul_eq_mul]
  rw [card_powerset, hRcard, hCcard] at hle
  omega

private theorem bad_residue_bound {A : Finset V} (hA : Bad A) {d lim : ℕ}
    (hd : d ∣ 462) (hpos : 0 < d)
    (hover : d * ((462 / d) / 2 ^ lim) < 2 ^ (8 - lim)) (r : ℕ) :
    (A.filter (fun x => x.val % d = r)).card ≤ lim := by
  by_contra! hgt
  have hne : (A.filter (fun x => x.val % d = r)).Nonempty :=
    Finset.card_pos.mp (by omega)
  obtain ⟨a, haF⟩ := hne
  obtain ⟨haA, har⟩ := mem_filter.mp haF
  let T := (A.filter (fun x => x.val % d = r)).erase a
  have hTcard : lim ≤ T.card := by
    rw [card_erase_of_mem haF]; omega
  obtain ⟨T', hT'sub, hT'card⟩ := exists_subset_card_eq hTcard
  have hT'A : T' ⊆ A.erase a := by
    intro x hx
    have hmem := hT'sub hx
    rw [mem_erase] at hmem ⊢
    exact ⟨hmem.1, (mem_filter.mp hmem.2).1⟩
  have hT'mod : ∀ x ∈ T', (x - a).val % d = 0 := by
    intro x hx
    have hmem := hT'sub hx
    rw [val_sub_eq_mod hd]
    rw [(mem_filter.mp (mem_erase.mp hmem).2).2, har]
  exact sub_class_overflow hA.2.2.2.2 (Subset.refl A) haA hd hpos (one_dvd d) (by decide)
    (fun _ _ => by simp only [Nat.mod_one]) hT'A hT'mod (by rw [Nat.div_one, hA.1, hT'card]; exact hover)

private theorem fiber3_residue_bound {A : Finset V} (hA : Bad A)
    (hcard : (A.filter (fun x => x.val % 3 = 0)).card = 8)
    {d lim : ℕ} (hd : d ∣ 462) (hpos : 0 < d) (h3d : 3 ∣ d)
    (hover : (d / 3) * ((462 / d) / 2 ^ lim) < 2 ^ (7 - lim)) (r : ℕ) :
    ((A.filter (fun x => x.val % 3 = 0)).filter (fun x => x.val % d = r)).card ≤ lim := by
  let A₀ := A.filter (fun x => x.val % 3 = 0)
  change (A₀.filter (fun x => x.val % d = r)).card ≤ lim
  by_contra! hgt
  have hne : (A₀.filter (fun x => x.val % d = r)).Nonempty :=
    Finset.card_pos.mp (by omega)
  obtain ⟨a, haF⟩ := hne
  obtain ⟨ha0, har⟩ := mem_filter.mp haF
  let T := (A₀.filter (fun x => x.val % d = r)).erase a
  have hTcard : lim ≤ T.card := by
    rw [card_erase_of_mem haF]; omega
  obtain ⟨T', hT'sub, hT'card⟩ := exists_subset_card_eq hTcard
  have hT'A : T' ⊆ A₀.erase a := by
    intro x hx
    have hmem := hT'sub hx
    rw [mem_erase] at hmem ⊢
    exact ⟨hmem.1, (mem_filter.mp hmem.2).1⟩
  have hT'mod : ∀ x ∈ T', (x - a).val % d = 0 := by
    intro x hx
    have hmem := hT'sub hx
    rw [val_sub_eq_mod hd]
    rw [(mem_filter.mp (mem_erase.mp hmem).2).2, har]
  exact sub_class_overflow hA.2.2.2.2 (filter_subset _ A) ha0 hd hpos h3d (by decide)
    (fun x hx => by rw [(mem_filter.mp hx).2, (mem_filter.mp ha0).2]) hT'A hT'mod
    (by rw [hcard, hT'card]; exact hover)

/- Section 3: Affine invariance, parity normalization, and global minimum cross-gcd -/

private def affineMap (u : Vˣ) (t : V) (x : V) : V :=
  (u : V) * (x - t)

private theorem affineMap_injective (u : Vˣ) (t : V) : Function.Injective (affineMap u t) := by
  intro x y hxy
  unfold affineMap at hxy
  have h1 : x - t = y - t := by
    have h := congrArg (fun z : V => (↑u⁻¹ : V) * z) hxy
    simpa only [← mul_assoc, Units.inv_mul, one_mul] using h
  exact sub_left_inj.mp h1

private theorem bad_affine {A : Finset V} (hA : Bad A) {t : V} (ht : t ∈ A) (u : Vˣ) :
    Bad (A.image (affineMap u t)) := by
  classical
  let f := affineMap u t
  have hfinj : Function.Injective f := affineMap_injective u t
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [card_image_of_injective A hfinj, hA.1]
  · refine mem_image.mpr ⟨t, ht, ?_⟩
    simp [affineMap]
  · rw [eq_top_iff]
    intro y _
    have h1 : (↑u⁻¹ : V) * y ∈ AddSubgroup.closure (A : Set V) := by
      rw [hA.2.2.1]; trivial
    have htrans : ∀ z ∈ AddSubgroup.closure (A : Set V),
        (u : V) * z ∈ AddSubgroup.closure ((A.image f : Finset V) : Set V) := by
      intro z hz
      induction hz using AddSubgroup.closure_induction with
      | mem x hx =>
        have hfx : f x ∈ AddSubgroup.closure ((A.image f : Finset V) : Set V) :=
          AddSubgroup.subset_closure (by simp only [mem_coe]; exact mem_image_of_mem f hx)
        have hf0 : f 0 ∈ AddSubgroup.closure ((A.image f : Finset V) : Set V) :=
          AddSubgroup.subset_closure (by simp only [mem_coe]; exact mem_image_of_mem f hA.2.1)
        have hdiff : f x - f 0 = (u : V) * x := by
          simp only [f, affineMap]; ring
        rw [← hdiff]
        exact AddSubgroup.sub_mem _ hfx hf0
      | zero =>
        rw [mul_zero]
        exact AddSubgroup.zero_mem _
      | add x₁ x₂ _ _ ih₁ ih₂ =>
        rw [mul_add]
        exact AddSubgroup.add_mem _ ih₁ ih₂
      | neg x _ ih =>
        rw [mul_neg]
        exact AddSubgroup.neg_mem _ ih
    have hy := htrans _ h1
    have hcancel : (u : V) * ((↑u⁻¹ : V) * y) = y := by
      rw [← mul_assoc, Units.mul_inv, one_mul]
    rwa [hcancel] at hy
  · intro a' ha' b' hb'
    obtain ⟨a, ha, rfl⟩ := mem_image.mp ha'
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hb'
    have hsub : f b - f a = (u : V) * (b - a) := by simp only [f, affineMap]; ring
    rw [hsub]
    intro hu
    have hba : IsUnit (b - a) := by
      have hmul : IsUnit ((↑u⁻¹ : V) * ((u : V) * (b - a))) := (u⁻¹).isUnit.mul hu
      rwa [← mul_assoc, Units.inv_mul, one_mul] at hmul
    exact hA.2.2.2.1 a ha b hb hba
  · rintro ⟨a', ha', S', T', hS', hT', hne, heq⟩
    obtain ⟨a, ha, rfl⟩ := mem_image.mp ha'
    have hpre : ∀ U' : Finset V, U' ⊆ (A.image f).erase (f a) →
        ∃ U : Finset V, U ⊆ A.erase a ∧ U.image f = U' := by
      intro U' hU'
      let U := (A.erase a).filter (fun x => f x ∈ U')
      refine ⟨U, filter_subset _ _, ?_⟩
      ext y
      simp only [U, mem_image, mem_filter, mem_erase]
      constructor
      · rintro ⟨x, ⟨_, hfx⟩, rfl⟩
        exact hfx
      · intro hy
        have hyE := hU' hy
        obtain ⟨hyne, hyimg⟩ := mem_erase.mp hyE
        obtain ⟨x, hxA, rfl⟩ := mem_image.mp hyimg
        refine ⟨x, ⟨⟨?_, hxA⟩, hy⟩, rfl⟩
        intro hxa; subst hxa; exact hyne rfl
    obtain ⟨S, hS, rfl⟩ := hpre S' hS'
    obtain ⟨T, hT, rfl⟩ := hpre T' hT'
    have hSTne : S ≠ T := fun h => hne (by rw [h])
    have hsum : ∀ U : Finset V, centeredSum (f a) (U.image f) = (u : V) * centeredSum a U := by
      intro U
      unfold centeredSum
      rw [sum_image (fun x _ y _ h => hfinj h), mul_sum]
      refine sum_congr rfl ?_
      intro x _
      simp only [f, affineMap]
      ring
    rw [hsum S, hsum T] at heq
    have hce : centeredSum a S = centeredSum a T := by
      have h := congrArg (fun z : V => (↑u⁻¹ : V) * z) heq
      simpa only [← mul_assoc, Units.inv_mul, one_mul] using h
    exact hA.2.2.2.2 ⟨a, ha, S, T, hS, hT, hSTne, hce⟩

private theorem exists_val_mod_ne_zero {A : Finset V} (hgen : AddSubgroup.closure (A : Set V) = ⊤)
    {d : ℕ} (hd : d ∣ 462) (hd1 : 1 < d) :
    ∃ x ∈ A, x.val % d ≠ 0 := by
  by_contra! hall
  let H : AddSubgroup V :=
    { carrier := {x : V | x.val % d = 0}
      zero_mem' := by simp
      add_mem' := fun {x y} hx hy => by
        show (x + y).val % d = 0
        rw [val_add_mod hd, Nat.add_mod, hx, hy]; simp
      neg_mem' := fun {x} hx => by
        show (-x).val % d = 0
        change x.val % d = 0 at hx
        have h := (val_sub_eq_mod hd 0 x).mpr (by rw [ZMod.val_zero, Nat.zero_mod, hx])
        simpa using h }
  have hsub : AddSubgroup.closure (A : Set V) ≤ H :=
    (AddSubgroup.closure_le H).mpr (fun x hx => hall x hx)
  rw [hgen] at hsub
  have h1 : (1 : V) ∈ H := hsub trivial
  have h1v : (1 : V).val = 1 := by decide
  change (1 : V).val % d = 0 at h1
  rw [h1v, Nat.mod_eq_of_lt hd1] at h1
  omega

private theorem val_affine_parity (u : Vˣ) (t x : V) :
    (affineMap u t x).val % 2 = (x.val + t.val) % 2 := by
  have hu : Nat.Coprime (u : V).val 462 := (ZMod.isUnit_iff_coprime (u : V).val 462).mp (by
    rw [ZMod.natCast_zmod_val]; exact u.isUnit)
  have hu2 : (u : V).val % 2 = 1 := by
    have hcop2 : Nat.Coprime (u : V).val 2 := hu.coprime_dvd_right (by decide : 2 ∣ 462)
    have hne : (u : V).val % 2 ≠ 0 := by
      intro h0
      have h2d : 2 ∣ (u : V).val := Nat.dvd_of_mod_eq_zero h0
      have := Nat.dvd_gcd h2d (dvd_refl 2)
      rw [hcop2.gcd_eq_one] at this
      omega
    omega
  have hmul : (affineMap u t x).val % 2 = ((u : V).val * (x - t).val) % 2 := by
    unfold affineMap
    rw [ZMod.val_mul]
    exact Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 462)
  rw [hmul, Nat.mul_mod, hu2, one_mul, Nat.mod_mod]
  have hsub : ((x - t).val + t.val) % 2 = x.val % 2 := by
    have h := congrArg (fun z : V => z.val % 2) (sub_add_cancel x t)
    rwa [val_add_mod (by decide : 2 ∣ 462)] at h
  omega

private theorem exists_even_le_four {A : Finset V} (hA : Bad A) :
    ∃ B : Finset V, Bad B ∧ (B.filter (fun x => x.val % 2 = 0)).card ≤ 4 := by
  by_cases he : (A.filter (fun x => x.val % 2 = 0)).card ≤ 4
  · exact ⟨A, hA, he⟩
  · obtain ⟨o, hoA, ho_odd⟩ := exists_val_mod_ne_zero hA.2.2.1 (by decide : 2 ∣ 462) (by decide)
    have ho1 : o.val % 2 = 1 := by omega
    let B := A.image (affineMap 1 o)
    refine ⟨B, bad_affine hA hoA 1, ?_⟩
    have hbi : B.filter (fun x => x.val % 2 = 0) =
        (A.filter (fun x => x.val % 2 ≠ 0)).image (affineMap 1 o) := by
      ext y
      simp only [B, mem_filter, mem_image]
      constructor
      · rintro ⟨⟨x, hxA, rfl⟩, hye⟩
        rw [val_affine_parity] at hye
        exact ⟨x, ⟨hxA, by omega⟩, rfl⟩
      · rintro ⟨x, ⟨hxA, hxne⟩, rfl⟩
        refine ⟨⟨x, hxA, rfl⟩, ?_⟩
        rw [val_affine_parity]
        omega
    rw [hbi, card_image_of_injective _ (affineMap_injective 1 o)]
    have hsum := A.card_filter_add_card_filter_not (fun x => x.val % 2 = 0)
    rw [hA.1] at hsum
    have heq : A.filter (fun x => ¬ x.val % 2 = 0) = A.filter (fun x => x.val % 2 ≠ 0) := by
      ext; simp
    rw [heq] at hsum
    omega

private theorem gcd_of_val_mod (k n : ℕ) : (k % n).gcd n = k.gcd n :=
  Nat.ModEq.gcd_eq (show k % n ≡ k [MOD n] by simp [Nat.ModEq])

private theorem unit_mul_gcd (u : Vˣ) (z : V) :
    ((u : V) * z).val.gcd 462 = z.val.gcd 462 := by
  rw [ZMod.val_mul, gcd_of_val_mod]
  exact Nat.Coprime.gcd_mul_left_cancel z.val (ZMod.val_coe_unit_coprime u)

private theorem exists_unit_mul_eq_gcd (z : V) :
    ∃ u : Vˣ, (u : V) * z = (z.val.gcd 462 : V) := by
  obtain ⟨d, hd, _, ⟨u, rfl⟩, hz⟩ := ZMod.eq_unit_mul_divisor z
  have hg : z.val.gcd 462 = d := by
    rw [hz, unit_mul_gcd, ZMod.val_natCast, gcd_of_val_mod, Nat.gcd_eq_left hd]
  refine ⟨u⁻¹, ?_⟩
  rw [hg, hz, ← mul_assoc]
  simp

private def oddNonunitGcds : Finset ℕ := {3, 7, 11, 21, 33, 77, 231}

private theorem odd_nonunit_gcd_mem_fin :
    ∀ k : Fin 462, k.val % 2 = 1 → k.val.gcd 462 ≠ 1 → k.val.gcd 462 ∈ oddNonunitGcds := by
  decide +kernel

private theorem odd_nonunit_gcd_mem {z : V} (ho : z.val % 2 = 1) (hnu : ¬ IsUnit z) :
    z.val.gcd 462 ∈ oddNonunitGcds := by
  have hne : z.val.gcd 462 ≠ 1 := by
    intro h1
    apply hnu
    have hz : IsUnit (z.val : V) := (ZMod.isUnit_iff_coprime z.val 462).mpr h1
    rwa [ZMod.natCast_zmod_val] at hz
  exact odd_nonunit_gcd_mem_fin ⟨z.val, z.val_lt⟩ ho hne

private theorem normalized_recenter_even {A : Finset V} (hA : Bad A)
    (he : (A.filter (fun x => x.val % 2 = 0)).card ≤ 4)
    {g : ℕ} (hm : CrossGcdMin A g)
    {t s : V} (ht : t ∈ A) (hte : t.val % 2 = 0) (hs : s ∈ A)
    {u : Vˣ} (hmap : (u : V) * (s - t) = (g : V)) :
    Bad (A.image (affineMap u t)) ∧
      ((A.image (affineMap u t)).filter (fun x => x.val % 2 = 0)).card ≤ 4 ∧
      (g : V) ∈ A.image (affineMap u t) ∧
      CrossGcdMin (A.image (affineMap u t)) g := by
  let f := affineMap u t
  have hfinj : Function.Injective f := affineMap_injective u t
  have hpar : ∀ x : V, (f x).val % 2 = x.val % 2 := by
    intro x; rw [val_affine_parity, Nat.add_mod, hte, add_zero, Nat.mod_mod]
  refine ⟨bad_affine hA ht u, ?_, mem_image.mpr ⟨s, hs, hmap⟩, ?_⟩
  · have hbi : (A.image f).filter (fun x => x.val % 2 = 0) =
        (A.filter (fun x => x.val % 2 = 0)).image f := by
      ext y
      simp only [mem_filter, mem_image]
      constructor
      · rintro ⟨⟨x, hxA, rfl⟩, hye⟩
        exact ⟨x, ⟨hxA, by rwa [hpar] at hye⟩, rfl⟩
      · rintro ⟨x, ⟨hxA, hxe⟩, rfl⟩
        exact ⟨⟨x, hxA, rfl⟩, by rwa [hpar]⟩
    rw [hbi, card_image_of_injective _ hfinj]
    exact he
  · intro x' hx' hx'e y' hy' hy'o
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hx'
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hy'
    rw [hpar] at hx'e hy'o
    have hdiff : f y - f x = (u : V) * (y - x) := by simp only [f, affineMap]; ring
    rw [hdiff, unit_mul_gcd]
    exact hm x hx hx'e y hy hy'o

private theorem exists_normalized_bad_global_min {A : Finset V} (hA : Bad A) :
    ∃ B : Finset V, Bad B ∧ (B.filter (fun x => x.val % 2 = 0)).card ≤ 4 ∧
      ∃ g ∈ oddNonunitGcds, (g : V) ∈ B ∧ CrossGcdMin B g := by
  classical
  obtain ⟨B₀, hB₀, he₀⟩ := exists_even_le_four hA
  let evens := B₀.filter (fun x => x.val % 2 = 0)
  let odds := B₀.filter (fun x => x.val % 2 = 1)
  have hev_ne : evens.Nonempty := ⟨0, mem_filter.mpr ⟨hB₀.2.1, by simp⟩⟩
  have hodd_card : 5 ≤ odds.card := by
    have hsum := B₀.card_filter_add_card_filter_not (fun x => x.val % 2 = 0)
    rw [hB₀.1] at hsum
    have heq : B₀.filter (fun x => ¬ x.val % 2 = 0) = odds := by
      ext x; simp only [odds, mem_filter]; exact and_congr_right fun _ => by omega
    rw [heq] at hsum
    omega
  have hodd_ne : odds.Nonempty := Finset.card_pos.mp (by omega)
  let pairs := evens ×ˢ odds
  have hpairs_ne : pairs.Nonempty := hev_ne.product hodd_ne
  obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image pairs (fun p => (p.2 - p.1).val.gcd 462) hpairs_ne
  obtain ⟨hp1, hp2⟩ := mem_product.mp hp
  obtain ⟨hx0, hx0e⟩ := mem_filter.mp hp1
  obtain ⟨hy0, hy0o⟩ := mem_filter.mp hp2
  let g := (p.2 - p.1).val.gcd 462
  have hd_odd : (p.2 - p.1).val % 2 = 1 := by
    have h := congrArg (fun z : V => z.val % 2) (sub_add_cancel p.2 p.1)
    rw [val_add_mod (by decide : 2 ∣ 462)] at h
    omega
  have hg_mem : g ∈ oddNonunitGcds :=
    odd_nonunit_gcd_mem hd_odd (hB₀.2.2.2.1 p.1 hx0 p.2 hy0)
  have hcross0 : CrossGcdMin B₀ g := by
    intro x hx hxe y hy hyo
    exact hmin (x, y) (mem_product.mpr ⟨mem_filter.mpr ⟨hx, hxe⟩, mem_filter.mpr ⟨hy, hyo⟩⟩)
  obtain ⟨u, hu⟩ := exists_unit_mul_eq_gcd (p.2 - p.1)
  obtain ⟨hB, heB, hgB, hmB⟩ := normalized_recenter_even hB₀ he₀ hcross0 hx0 hx0e hy0 hu
  exact ⟨B₀.image (affineMap u p.1), hB, heB, g, hg_mem, hgB, hmB⟩

/- Section 4: Pure algebraic elimination of g = 231, g = 77, and g = 33 -/

private theorem odd_gcd_arith_fin : ∀ k : Fin 462, k.val % 2 = 1 →
    (77 ≤ k.val.gcd 462 → k.val % 77 = 0) ∧
    (33 ≤ k.val.gcd 462 → k.val % 33 = 0 ∨ k.val % 77 = 0) ∧
    (k.val % 3 ≠ 0 → k.val.gcd 462 ≠ 1 → k.val % 7 = 0 ∨ k.val % 11 = 0) := by
  decide +kernel

private theorem exclude_large_gcd {B : Finset V} (hB : Bad B)
    (he : (B.filter (fun x => x.val % 2 = 0)).card ≤ 4)
    {g : ℕ} (hm : CrossGcdMin B g) (hg : 77 ≤ g) : False := by
  let odds := B.filter (fun x => x.val % 2 = 1)
  have hodd_card : 5 ≤ odds.card := by
    have hsum := B.card_filter_add_card_filter_not (fun x => x.val % 2 = 0)
    rw [hB.1] at hsum
    have heq : B.filter (fun x => ¬ x.val % 2 = 0) = odds := by
      ext x; simp only [odds, mem_filter]; exact and_congr_right fun _ => by omega
    rw [heq] at hsum
    omega
  have hsub : insert 0 odds ⊆ B.filter (fun x => x.val % 77 = 0) := by
    refine insert_subset (mem_filter.mpr ⟨hB.2.1, by simp⟩) ?_
    intro x hx
    obtain ⟨hxB, hxo⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨hxB, ?_⟩
    have hgcd := hm 0 hB.2.1 (by simp) x hxB hxo
    rw [sub_zero] at hgcd
    exact (odd_gcd_arith_fin ⟨x.val, x.val_lt⟩ hxo).1 (hg.trans hgcd)
  have h0not : (0 : V) ∉ odds := by simp [odds]
  have hle := card_le_card hsub
  rw [card_insert_of_notMem h0not] at hle
  have hcap := bad_residue_bound hB (d := 77) (lim := 3) (by decide) (by decide) (by decide) 0
  omega

private theorem exclude_gcd_33 {B : Finset V} (hB : Bad B)
    (he : (B.filter (fun x => x.val % 2 = 0)).card ≤ 4)
    (hm : CrossGcdMin B 33) : False := by
  let evens := B.filter (fun x => x.val % 2 = 0)
  let odds := B.filter (fun x => x.val % 2 = 1)
  let O33 := B.filter (fun x => x.val % 2 = 1 ∧ x.val % 33 = 0)
  let O77 := B.filter (fun x => x.val % 2 = 1 ∧ x.val % 77 = 0)
  have hsum : evens.card + odds.card = 9 := by
    have h := B.card_filter_add_card_filter_not (fun x => x.val % 2 = 0)
    rw [hB.1] at h
    have heq : B.filter (fun x => ¬ x.val % 2 = 0) = odds := by
      ext x; simp only [odds, mem_filter]; exact and_congr_right fun _ => by omega
    rwa [heq] at h
  have hcov : O33 ∪ O77 = odds := by
    ext x
    simp only [O33, O77, odds, mem_union, mem_filter]
    constructor
    · rintro (⟨hx, ho, _⟩ | ⟨hx, ho, _⟩) <;> exact ⟨hx, ho⟩
    · rintro ⟨hx, ho⟩
      have hgcd := hm 0 hB.2.1 (by simp) x hx ho
      rw [sub_zero] at hgcd
      rcases (odd_gcd_arith_fin ⟨x.val, x.val_lt⟩ ho).2.1 hgcd with h33 | h77
      · exact Or.inl ⟨hx, ho, h33⟩
      · exact Or.inr ⟨hx, ho, h77⟩
  have hsub33 : insert 0 O33 ⊆ B.filter (fun x => x.val % 33 = 0) := by
    refine insert_subset (mem_filter.mpr ⟨hB.2.1, by simp⟩) ?_
    intro x hx; exact mem_filter.mpr ⟨(mem_filter.mp hx).1, (mem_filter.mp hx).2.2⟩
  have hsub77 : insert 0 O77 ⊆ B.filter (fun x => x.val % 77 = 0) := by
    refine insert_subset (mem_filter.mpr ⟨hB.2.1, by simp⟩) ?_
    intro x hx; exact mem_filter.mpr ⟨(mem_filter.mp hx).1, (mem_filter.mp hx).2.2⟩
  have hcap33 := bad_residue_bound hB (d := 33) (lim := 4) (by decide) (by decide) (by decide) 0
  have hcap77 := bad_residue_bound hB (d := 77) (lim := 3) (by decide) (by decide) (by decide) 0
  have h033 : (0 : V) ∉ O33 := by simp [O33]
  have h077 : (0 : V) ∉ O77 := by simp [O77]
  have hle33 := card_le_card hsub33
  have hle77 := card_le_card hsub77
  rw [card_insert_of_notMem h033] at hle33
  rw [card_insert_of_notMem h077] at hle77
  have hunion := card_union_add_card_inter O33 O77
  rw [hcov] at hunion
  change evens.card ≤ 4 at he
  have hO33 : O33.card = 3 := by omega
  have hO77 : O77.card = 2 := by omega
  have hev4 : evens.card = 4 := by omega
  have hsat33 : B.filter (fun x => x.val % 33 = 0) = insert 0 O33 :=
    (Finset.eq_of_subset_of_card_le hsub33 (by rw [card_insert_of_notMem h033, hO33]; exact hcap33)).symm
  have hev_nz : (evens.erase 0).Nonempty := by
    refine Finset.card_pos.mp ?_
    rw [card_erase_of_mem (mem_filter.mpr ⟨hB.2.1, by simp⟩), hev4]
    decide
  obtain ⟨t, htE⟩ := hev_nz
  obtain ⟨ht0, htEv⟩ := mem_erase.mp htE
  obtain ⟨htB, hte⟩ := mem_filter.mp htEv
  have ht33 : t.val % 33 ≠ 0 := by
    intro h0
    have hmem : t ∈ insert 0 O33 := hsat33 ▸ mem_filter.mpr ⟨htB, h0⟩
    rcases mem_insert.mp hmem with rfl | ho
    · exact ht0 rfl
    · have := (mem_filter.mp ho).2.1; omega
  have hsub_t : insert t O33 ⊆ B.filter (fun x => x.val % 77 = t.val % 77) := by
    refine insert_subset (mem_filter.mpr ⟨htB, rfl⟩) ?_
    intro x hx
    obtain ⟨hxB, hxo, hx33⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨hxB, ?_⟩
    have hd_odd : (x - t).val % 2 = 1 := by
      have h := congrArg (fun z : V => z.val % 2) (sub_add_cancel x t)
      rw [val_add_mod (by decide : 2 ∣ 462)] at h
      omega
    have hgcd := hm t htB hte x hxB hxo
    rcases (odd_gcd_arith_fin ⟨(x - t).val, (x - t).val_lt⟩ hd_odd).2.1 hgcd with h33 | h77
    · have heq33 := (val_sub_eq_mod (by decide : 33 ∣ 462) x t).mp h33
      exact (ht33 (heq33.symm.trans hx33)).elim
    · exact (val_sub_eq_mod (by decide : 77 ∣ 462) x t).mp h77
  have htnot : t ∉ O33 := by
    intro h; have := (mem_filter.mp h).2.1; omega
  have hlower := card_le_card hsub_t
  rw [card_insert_of_notMem htnot, hO33] at hlower
  have hupper := bad_residue_bound hB (d := 77) (lim := 3) (by decide) (by decide) (by decide) (t.val % 77)
  omega

/- Section 5: Pure algebraic elimination of g = 3 with a unique even mod-3 outsider -/

private theorem exclude_unique_even_outsider {B : Finset V} (hB : Bad B)
    (he : (B.filter (fun x => x.val % 2 = 0)).card ≤ 4)
    (houts : (B.filter (fun x => x.val % 3 ≠ 0)).card = 1)
    {b : V} (hbB : b ∈ B) (hbo : b.val % 3 ≠ 0) (hbe : b.val % 2 = 0) : False := by
  let A₀ := B.filter (fun x => x.val % 3 = 0)
  let odds := B.filter (fun x => x.val % 2 = 1)
  have hA0_card : A₀.card = 8 := by
    have hsum := B.card_filter_add_card_filter_not (fun x => x.val % 3 = 0)
    rw [hB.1] at hsum
    have heq : B.filter (fun x => ¬ x.val % 3 = 0) = B.filter (fun x => x.val % 3 ≠ 0) := by
      ext; simp
    rw [heq, houts] at hsum
    change A₀.card + 1 = 9 at hsum
    omega
  have hodd_card : 5 ≤ odds.card := by
    have hsum := B.card_filter_add_card_filter_not (fun x => x.val % 2 = 0)
    rw [hB.1] at hsum
    have heq : B.filter (fun x => ¬ x.val % 2 = 0) = odds := by
      ext x; simp only [odds, mem_filter]; exact and_congr_right fun _ => by omega
    rw [heq] at hsum
    omega
  have houts_eq : B.filter (fun x => x.val % 3 ≠ 0) = {b} :=
    (Finset.eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_filter.mpr ⟨hbB, hbo⟩))
      (by rw [card_singleton, houts])).symm
  let S7 := A₀.filter (fun x => x.val % 2 = 1 ∧ (x - b).val % 7 = 0)
  let S11 := A₀.filter (fun x => x.val % 2 = 1 ∧ (x - b).val % 11 = 0)
  have hcov : odds ⊆ S7 ∪ S11 := by
    intro x hx
    obtain ⟨hxB, hxo⟩ := mem_filter.mp hx
    have hx3 : x.val % 3 = 0 := by
      by_contra hne3
      have hxb : x ∈ ({b} : Finset V) := houts_eq ▸ mem_filter.mpr ⟨hxB, hne3⟩
      rw [mem_singleton.mp hxb] at hxo
      omega
    have hxA0 : x ∈ A₀ := mem_filter.mpr ⟨hxB, hx3⟩
    have hd_odd : (x - b).val % 2 = 1 := by
      have h := congrArg (fun z : V => z.val % 2) (sub_add_cancel x b)
      rw [val_add_mod (by decide : 2 ∣ 462)] at h
      omega
    have hd_3 : (x - b).val % 3 ≠ 0 := by
      intro h0
      have heq3 := (val_sub_eq_mod (by decide : 3 ∣ 462) x b).mp h0
      exact hbo (heq3.symm.trans hx3)
    have hd_gcd : (x - b).val.gcd 462 ≠ 1 := by
      intro h1
      apply hB.2.2.2.1 b hbB x hxB
      have hu : IsUnit ((x - b).val : V) := (ZMod.isUnit_iff_coprime _ 462).mpr h1
      rwa [ZMod.natCast_zmod_val] at hu
    rcases (odd_gcd_arith_fin ⟨(x - b).val, (x - b).val_lt⟩ hd_odd).2.2 hd_3 hd_gcd with h7 | h11
    · exact mem_union_left _ (mem_filter.mpr ⟨hxA0, hxo, h7⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hxA0, hxo, h11⟩)
  have hS7_le : S7.card ≤ 2 := by
    by_cases hne : S7.Nonempty
    · obtain ⟨x₀, hx₀⟩ := hne
      obtain ⟨hx0A, hx0o, hx07⟩ := mem_filter.mp hx₀
      have hsub : S7 ⊆ A₀.filter (fun x => x.val % 42 = x₀.val % 42) := by
        intro x hx
        obtain ⟨hxA, hxo, hx7⟩ := mem_filter.mp hx
        refine mem_filter.mpr ⟨hxA, ?_⟩
        have h3 : x.val % 3 = x₀.val % 3 := by
          rw [(mem_filter.mp hxA).2, (mem_filter.mp hx0A).2]
        have h7 : x.val % 7 = x₀.val % 7 := by
          rw [(val_sub_eq_mod (by decide : 7 ∣ 462) x b).mp hx7,
            (val_sub_eq_mod (by decide : 7 ∣ 462) x₀ b).mp hx07]
        have h2 : x.val % 2 = x₀.val % 2 := by omega
        omega
      exact (card_le_card hsub).trans
        (fiber3_residue_bound hB hA0_card (d := 42) (lim := 2)
          (by decide) (by decide) (by decide) (by decide) (x₀.val % 42))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, card_empty]; decide
  have hS11_le : S11.card ≤ 2 := by
    by_cases hne : S11.Nonempty
    · obtain ⟨x₀, hx₀⟩ := hne
      obtain ⟨hx0A, hx0o, hx011⟩ := mem_filter.mp hx₀
      have hsub : S11 ⊆ A₀.filter (fun x => x.val % 66 = x₀.val % 66) := by
        intro x hx
        obtain ⟨hxA, hxo, hx11⟩ := mem_filter.mp hx
        refine mem_filter.mpr ⟨hxA, ?_⟩
        have h3 : x.val % 3 = x₀.val % 3 := by
          rw [(mem_filter.mp hxA).2, (mem_filter.mp hx0A).2]
        have h11 : x.val % 11 = x₀.val % 11 := by
          rw [(val_sub_eq_mod (by decide : 11 ∣ 462) x b).mp hx11,
            (val_sub_eq_mod (by decide : 11 ∣ 462) x₀ b).mp hx011]
        have h2 : x.val % 2 = x₀.val % 2 := by omega
        omega
      exact (card_le_card hsub).trans
        (fiber3_residue_bound hB hA0_card (d := 66) (lim := 2)
          (by decide) (by decide) (by decide) (by decide) (x₀.val % 66))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, card_empty]; decide
  have hle := (card_le_card hcov).trans (card_union_le S7 S11)
  omega

/- Section 6: Child-preserving affine recentering (preserving mod-3 outsider count) -/

private theorem outs3_preserved_recenter {B : Finset V} {t : V} (ht3 : t.val % 3 = 0) (u : Vˣ) :
    ((B.image (affineMap u t)).filter (fun x => x.val % 3 ≠ 0)).card =
      (B.filter (fun x => x.val % 3 ≠ 0)).card := by
  let f := affineMap u t
  have hfinj : Function.Injective f := affineMap_injective u t
  have hu : Nat.Coprime (u : V).val 462 := (ZMod.isUnit_iff_coprime (u : V).val 462).mp (by
    rw [ZMod.natCast_zmod_val]; exact u.isUnit)
  have hu3 : Nat.Coprime (u : V).val 3 := hu.coprime_dvd_right (by decide : 3 ∣ 462)
  have hmod3 : ∀ x : V, (f x).val % 3 = 0 ↔ x.val % 3 = 0 := by
    intro x
    have hmul : (f x).val % 3 = ((u : V).val * (x - t).val) % 3 := by
      unfold f affineMap
      rw [ZMod.val_mul]
      exact Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 462)
    rw [hmul]
    have hxt : (x - t).val % 3 = 0 ↔ x.val % 3 = 0 := by
      rw [val_sub_eq_mod (by decide : 3 ∣ 462) x t, ht3]
    rw [← hxt]
    constructor
    · intro h0
      have hdvd : 3 ∣ (u : V).val * (x - t).val := Nat.dvd_of_mod_eq_zero h0
      have h3x : 3 ∣ (x - t).val := hu3.symm.dvd_of_dvd_mul_left hdvd
      exact Nat.mod_eq_zero_of_dvd h3x
    · intro h0
      rw [Nat.mul_mod, h0, mul_zero, Nat.zero_mod]
  have hbi : (B.image f).filter (fun x => x.val % 3 ≠ 0) =
      (B.filter (fun x => x.val % 3 ≠ 0)).image f := by
    ext y
    simp only [mem_filter, mem_image]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hne⟩
      exact ⟨x, ⟨hx, fun h => hne ((hmod3 x).mpr h)⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hne⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, fun h => hne ((hmod3 x).mp h)⟩
  rw [hbi, card_image_of_injective _ hfinj]

/- Section 7: The four reduced subproblems and main theorem -/

def H1 : Prop :=
  ∀ B : Finset (ZMod 462),
    B.card = 9 → (0 : ZMod 462) ∈ B → AddSubgroup.closure (B : Set (ZMod 462)) = ⊤ →
    (∀ a ∈ B, ∀ b ∈ B, ¬ IsUnit (b - a)) →
    (∀ a ∈ B, ∀ S T : Finset (ZMod 462),
      S ⊆ B.erase a → T ⊆ B.erase a → S ≠ T → (∑ x ∈ S, (x - a)) ≠ ∑ x ∈ T, (x - a)) →
    (B.filter (fun x => x.val % 2 = 0)).card ≤ 4 →
    ∀ g ∈ ({7, 11, 21} : Finset ℕ), (g : ZMod 462) ∈ B →
    (∀ x ∈ B, x.val % 2 = 0 → ∀ y ∈ B, y.val % 2 = 1 → g ≤ (y - x).val.gcd 462) →
    False

def H2 : Prop :=
  ∀ B : Finset (ZMod 462),
    B.card = 9 → (0 : ZMod 462) ∈ B → AddSubgroup.closure (B : Set (ZMod 462)) = ⊤ →
    (∀ a ∈ B, ∀ b ∈ B, ¬ IsUnit (b - a)) →
    (∀ a ∈ B, ∀ S T : Finset (ZMod 462),
      S ⊆ B.erase a → T ⊆ B.erase a → S ≠ T → (∑ x ∈ S, (x - a)) ≠ ∑ x ∈ T, (x - a)) →
    (B.filter (fun x => x.val % 2 = 0)).card ≤ 4 →
    (3 : ZMod 462) ∈ B →
    (∀ x ∈ B, x.val % 2 = 0 → ∀ y ∈ B, y.val % 2 = 1 → 3 ≤ (y - x).val.gcd 462) →
    (B.filter (fun x => x.val % 3 ≠ 0)).card = 1 →
    ∀ b ∈ B, b.val % 3 ≠ 0 → b.val % 2 = 1 → False

def H3 : Prop :=
  ∀ B : Finset (ZMod 462), ∀ b : ZMod 462,
    B.card = 9 → (0 : ZMod 462) ∈ B → AddSubgroup.closure (B : Set (ZMod 462)) = ⊤ →
    (∀ a ∈ B, ∀ b' ∈ B, ¬ IsUnit (b' - a)) →
    (∀ a ∈ B, ∀ S T : Finset (ZMod 462),
      S ⊆ B.erase a → T ⊆ B.erase a → S ≠ T → (∑ x ∈ S, (x - a)) ≠ ∑ x ∈ T, (x - a)) →
    (B.filter (fun x => x.val % 2 = 0)).card ≤ 4 →
    (3 : ZMod 462) ∈ B →
    (∀ x ∈ B, x.val % 2 = 0 → ∀ y ∈ B, y.val % 2 = 1 → 3 ≤ (y - x).val.gcd 462) →
    (B.filter (fun x => x.val % 3 ≠ 0)).card = 2 →
    b ∈ B → b.val % 3 ≠ 0 →
    (∀ x ∈ B, x.val % 3 ≠ 0 → b.val ≤ x.val) →
    (∀ (t s y : ZMod 462) (u : (ZMod 462)ˣ), t ∈ B → t.val % 2 = 0 → t.val % 3 = 0 → s ∈ B →
      (u : ZMod 462) * (s - t) = 3 → y ∈ B → ((u : ZMod 462) * (y - t)).val % 3 ≠ 0 →
      b.val ≤ ((u : ZMod 462) * (y - t)).val) →
    False

def H4 : Prop :=
  ∀ B : Finset (ZMod 462), ∀ b : ZMod 462,
    B.card = 9 → (0 : ZMod 462) ∈ B → AddSubgroup.closure (B : Set (ZMod 462)) = ⊤ →
    (∀ a ∈ B, ∀ b' ∈ B, ¬ IsUnit (b' - a)) →
    (∀ a ∈ B, ∀ S T : Finset (ZMod 462),
      S ⊆ B.erase a → T ⊆ B.erase a → S ≠ T → (∑ x ∈ S, (x - a)) ≠ ∑ x ∈ T, (x - a)) →
    (B.filter (fun x => x.val % 2 = 0)).card ≤ 4 →
    (3 : ZMod 462) ∈ B →
    (∀ x ∈ B, x.val % 2 = 0 → ∀ y ∈ B, y.val % 2 = 1 → 3 ≤ (y - x).val.gcd 462) →
    3 ≤ (B.filter (fun x => x.val % 3 ≠ 0)).card →
    b ∈ B → b.val % 3 ≠ 0 →
    (∀ x ∈ B, x.val % 3 ≠ 0 → b.val ≤ x.val) →
    (∀ (t s y : ZMod 462) (u : (ZMod 462)ˣ), t ∈ B → t.val % 2 = 0 → s ∈ B →
      (u : ZMod 462) * (s - t) = 3 → y ∈ B → ((u : ZMod 462) * (y - t)).val % 3 ≠ 0 →
      b.val ≤ ((u : ZMod 462) * (y - t)).val) →
    False

private theorem bad_no_collision {B : Finset V} (hB : Bad B) :
    ∀ a ∈ B, ∀ S T : Finset V,
      S ⊆ B.erase a → T ⊆ B.erase a → S ≠ T → (∑ x ∈ S, (x - a)) ≠ ∑ x ∈ T, (x - a) := by
  intro a ha S T hS hT hne heq
  exact hB.2.2.2.2 ⟨a, ha, S, T, hS, hT, hne, heq⟩

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2.H4 := by
  classical
  intro h₁ h₂ h₃ h₄ A hcard hzero hgen hunit
  by_contra hn
  have hBadA : Bad A := ⟨hcard, hzero, hgen, hunit, fun col => hn (collision_violation col)⟩
  have hAllThree : ∀ C : Finset V, Bad C →
      ∃ B : Finset V, Bad B ∧ (B.filter (fun x => x.val % 2 = 0)).card ≤ 4 ∧
        (3 : V) ∈ B ∧ CrossGcdMin B 3 := by
    intro C hC
    obtain ⟨B, hB, he, g, hg, hgB, hm⟩ := exists_normalized_bad_global_min hC
    simp only [oddNonunitGcds, mem_insert, mem_singleton] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨B, hB, he, hgB, hm⟩
    · exact (h₁ B hB.1 hB.2.1 hB.2.2.1 hB.2.2.2.1 (bad_no_collision hB) he 7 (by decide) hgB hm).elim
    · exact (h₁ B hB.1 hB.2.1 hB.2.2.1 hB.2.2.2.1 (bad_no_collision hB) he 11 (by decide) hgB hm).elim
    · exact (h₁ B hB.1 hB.2.1 hB.2.2.1 hB.2.2.2.1 (bad_no_collision hB) he 21 (by decide) hgB hm).elim
    · exact (exclude_gcd_33 hB he hm).elim
    · exact (exclude_large_gcd hB he hm (by decide)).elim
    · exact (exclude_large_gcd hB he hm (by decide)).elim
  have hOutsGe2 : ∀ B : Finset V, Bad B → (B.filter (fun x => x.val % 2 = 0)).card ≤ 4 →
      (3 : V) ∈ B → CrossGcdMin B 3 → 2 ≤ (B.filter (fun x => x.val % 3 ≠ 0)).card := by
    intro B hB he h3 hm
    obtain ⟨x₀, hx0B, hx0o⟩ := exists_val_mod_ne_zero hB.2.2.1 (by decide : 3 ∣ 462) (by decide)
    have hpos : 1 ≤ (B.filter (fun x => x.val % 3 ≠ 0)).card :=
      Finset.card_pos.mpr ⟨x₀, mem_filter.mpr ⟨hx0B, hx0o⟩⟩
    by_contra! hlt
    have h1 : (B.filter (fun x => x.val % 3 ≠ 0)).card = 1 := by omega
    by_cases hpar : x₀.val % 2 = 0
    · exact exclude_unique_even_outsider hB he h1 hx0B hx0o hpar
    · exact h₂ B hB.1 hB.2.1 hB.2.2.1 hB.2.2.2.1 (bad_no_collision hB) he h3 hm h1 x₀ hx0B hx0o (by omega)
  have hOutsGe3 : ∀ B : Finset V, Bad B → (B.filter (fun x => x.val % 2 = 0)).card ≤ 4 →
      (3 : V) ∈ B → CrossGcdMin B 3 → 3 ≤ (B.filter (fun x => x.val % 3 ≠ 0)).card := by
    intro B₀ hB₀ he₀ h3₀ hm₀
    have hge2 := hOutsGe2 B₀ hB₀ he₀ h3₀ hm₀
    by_contra! hlt
    have h2 : (B₀.filter (fun x => x.val % 3 ≠ 0)).card = 2 := by omega
    let P2 (n : ℕ) : Prop :=
      ∃ (B : Finset V) (b : V), Bad B ∧ (B.filter (fun x => x.val % 2 = 0)).card ≤ 4 ∧
        (3 : V) ∈ B ∧ CrossGcdMin B 3 ∧ (B.filter (fun x => x.val % 3 ≠ 0)).card = 2 ∧
        b ∈ B ∧ b.val % 3 ≠ 0 ∧ b.val = n
    obtain ⟨c, hc⟩ := Finset.card_pos.mp (show 0 < (B₀.filter (fun x => x.val % 3 ≠ 0)).card by omega)
    obtain ⟨hcB, hco⟩ := mem_filter.mp hc
    have hEx : ∃ n, P2 n := ⟨c.val, B₀, c, hB₀, he₀, h3₀, hm₀, h2, hcB, hco, rfl⟩
    obtain ⟨B, b, hB, he, h3, hm, houts2, hbB, hbo, hval⟩ := Nat.find_spec hEx
    refine h₃ B b hB.1 hB.2.1 hB.2.2.1 hB.2.2.2.1 (bad_no_collision hB) he h3 hm houts2 hbB hbo ?_ ?_
    · intro x hx hxo
      rw [hval]
      exact Nat.find_min' hEx ⟨B, x, hB, he, h3, hm, houts2, hx, hxo, rfl⟩
    · intro t s y u ht hte ht3 hs hmap hy hyo
      obtain ⟨hB', he', h3', hm'⟩ := normalized_recenter_even hB he hm ht hte hs hmap
      have houts' : ((B.image (affineMap u t)).filter (fun x => x.val % 3 ≠ 0)).card = 2 := by
        rw [outs3_preserved_recenter ht3 u, houts2]
      rw [hval]
      exact Nat.find_min' hEx ⟨B.image (affineMap u t), (u : V) * (y - t), hB', he', h3', hm',
        houts', mem_image.mpr ⟨y, hy, rfl⟩, hyo, rfl⟩
  let P3 (n : ℕ) : Prop :=
    ∃ (B : Finset V) (b : V), Bad B ∧ (B.filter (fun x => x.val % 2 = 0)).card ≤ 4 ∧
      (3 : V) ∈ B ∧ CrossGcdMin B 3 ∧ 3 ≤ (B.filter (fun x => x.val % 3 ≠ 0)).card ∧
      b ∈ B ∧ b.val % 3 ≠ 0 ∧ b.val = n
  obtain ⟨B₀, hB₀, he₀, h3₀, hm₀⟩ := hAllThree A hBadA
  have hge3₀ := hOutsGe3 B₀ hB₀ he₀ h3₀ hm₀
  obtain ⟨c, hc⟩ := Finset.card_pos.mp (show 0 < (B₀.filter (fun x => x.val % 3 ≠ 0)).card by omega)
  obtain ⟨hcB, hco⟩ := mem_filter.mp hc
  have hEx : ∃ n, P3 n := ⟨c.val, B₀, c, hB₀, he₀, h3₀, hm₀, hge3₀, hcB, hco, rfl⟩
  obtain ⟨B, b, hB, he, h3, hm, houts3, hbB, hbo, hval⟩ := Nat.find_spec hEx
  refine h₄ B b hB.1 hB.2.1 hB.2.2.1 hB.2.2.2.1 (bad_no_collision hB) he h3 hm houts3 hbB hbo ?_ ?_
  · intro x hx hxo
    rw [hval]
    exact Nat.find_min' hEx ⟨B, x, hB, he, h3, hm, houts3, hx, hxo, rfl⟩
  · intro t s y u ht hte hs hmap hy hyo
    obtain ⟨hB', he', h3', hm'⟩ := normalized_recenter_even hB he hm ht hte hs hmap
    have houts' := hOutsGe3 _ hB' he' h3' hm'
    rw [hval]
    exact Nat.find_min' hEx ⟨B.image (affineMap u t), (u : V) * (y - t), hB', he', h3', hm',
      houts', mem_image.mpr ⟨y, hy, rfl⟩, hyo, rfl⟩

end OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H4_R1
