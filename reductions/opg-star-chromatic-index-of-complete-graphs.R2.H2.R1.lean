import OMAReductions.R_opg_star_chromatic_index_of_complete_graphs_R2

/-!
# Refinement from sparse alternating paths and extremal squares

Count ordered alternating configurations entirely supported on a set of edges.
An average bound on every such set allows arbitrarily large loads on individual
edges. Remove a light edge, label the remainder, then avoid the labels of its
opposite edges in the configurations restored by reinsertion. This costs at
most four times the density plus one labels, independently of the order.

Use this first for open paths. With the enlarged palette fixed, minimize the
number of alternating squares among proper colorings with no alternating open
path. Only these minimizers need a square density bound. Refining their colors
a second time cannot restore an alternating path.
-/

namespace OMA.R_opg_star_chromatic_index_of_complete_graphs_R2_H2_R1

open Finset
open scoped Classical

variable {n m : ℕ}

/-- Only open paths count here. Squares are unrestricted. -/
def H1 : Prop :=
  ∃ A d : ℕ, 1 ≤ A ∧ ∀ n : ℕ, 17 ≤ n →
    ∃ c : Sym2 (Fin n) → Fin (A * n),
      (∀ v : Fin 3 → Fin n, Function.Injective v → c s(v 0,v 1) ≠ c s(v 1,v 2)) ∧
      ∀ F : Finset (Sym2 (Fin n)),
        Nat.card {v : Fin 5 → Fin n //
          (Function.Injective v ∧ c s(v 0,v 1) = c s(v 2,v 3) ∧ c s(v 1,v 2) = c s(v 3,v 4)) ∧
          ∀ i : Fin 4, ![s(v 0,v 1), s(v 1,v 2), s(v 2,v 3), s(v 3,v 4)] i ∈ F} ≤ d * F.card

/-- A hereditary square bound for minimum-square colorings in a fixed palette.
No existence of a coloring with the path restriction is assumed globally. -/
def H2 : Prop :=
  ∃ B d : ℕ, ∀ n m : ℕ, 17 ≤ n → B * n ≤ m →
    let good (c : Sym2 (Fin n) → Fin m) :=
      (∀ v : Fin 3 → Fin n, Function.Injective v → c s(v 0,v 1) ≠ c s(v 1,v 2)) ∧
      ∀ v : Fin 5 → Fin n, Function.Injective v →
        ¬ (c s(v 0,v 1) = c s(v 2,v 3) ∧ c s(v 1,v 2) = c s(v 3,v 4))
    let bad (c : Sym2 (Fin n) → Fin m) (v : Fin 4 → Fin n) :=
      Function.Injective v ∧ c s(v 0,v 1) = c s(v 2,v 3) ∧ c s(v 1,v 2) = c s(v 3,v 0)
    let count (c : Sym2 (Fin n) → Fin m) := (univ.filter (bad c)).card
    ∀ c, good c → (∀ b, good b → count c ≤ count b) →
      ∀ F : Finset (Sym2 (Fin n)),
        Nat.card {v : Fin 4 → Fin n // bad c v ∧
          ∀ i : Fin 4, ![s(v 0,v 1), s(v 1,v 2), s(v 2,v 3), s(v 3,v 0)] i ∈ F} ≤ d * F.card

theorem light {E I : Type} [DecidableEq E] (S : Finset I) (f : I → E)
    (F : Finset E) (hne : F.Nonempty) (k : ℕ) (h : S.card ≤ k * F.card) :
    ∃ x ∈ F, (S.filter fun i => f i = x).card ≤ k := by
  by_contra! high
  have lt := sum_lt_sum_of_nonempty hne (f := fun _ => k)
    (g := fun x => (S.filter fun i => f i = x).card) high
  rw [sum_const, smul_eq_mul, Nat.mul_comm, sum_card_fiberwise_eq_card_filter] at lt
  exact (not_lt_of_ge ((card_filter_le _ _).trans h)) lt

private theorem opposite {E : Type} {c : E → Fin m} {w : Fin 4 → E}
    (h : c (w 0) = c (w 2) ∧ c (w 1) = c (w 3)) (i : Fin 4) : c (w i) = c (w (i + 2)) := by
  fin_cases i
  · exact h.1
  · exact h.2
  · exact h.1.symm
  · exact h.2.symm

private theorem label {E I : Type} [Fintype I] {w : I → Fin 4 → E} {bad : I → Prop}
    {d : ℕ} (hs : ∀ F : Finset E, Nat.card {v : I // bad v ∧ ∀ i, w v i ∈ F} ≤ d * F.card)
    (hd : ∀ v, bad v → ∀ i, w v i ≠ w v (i + 2))
    (F : Finset E) :
    ∃ t : E → Fin (4 * d + 1), ∀ v, bad v → (∀ i, w v i ∈ F) →
      ¬ (t (w v 0) = t (w v 2) ∧ t (w v 1) = t (w v 3)) := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    by_cases hn : F.Nonempty
    · let active := univ.filter fun v => bad v ∧ ∀ i, w v i ∈ F
      let slots := active ×ˢ (univ : Finset (Fin 4))
      let edge := fun p : I × Fin 4 => w p.1 p.2
      have size : slots.card ≤ 4 * d * F.card := by
        unfold slots
        rw [card_product, card_univ, Fintype.card_fin,
          Nat.mul_comm, Nat.mul_assoc]
        apply Nat.mul_le_mul_left
        have bound := hs F
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at bound
        exact bound
      obtain ⟨x,hx,hk⟩ := light slots edge F hn (4*d) size
      obtain ⟨t,ht⟩ := ih (F.erase x) (erase_ssubset hx)
      let banned := (slots.filter fun p => edge p = x).image
        (fun p => t (w p.1 (p.2 + 2)))
      have small : banned.card < (univ : Finset (Fin (4*d+1))).card := by
        rw [card_univ, Fintype.card_fin]
        exact Nat.lt_succ_of_le (card_image_le.trans hk)
      obtain ⟨a,_,ha⟩ := exists_mem_notMem_of_card_lt_card small
      let u := fun y => if y = x then a else t y
      refine ⟨u, fun v hv hF hu => ?_⟩
      by_cases hit : ∃ i, w v i = x
      · obtain ⟨i,hi⟩ := hit
        have diff : w v (i + 2) ≠ x := (hd v hv i).symm.trans_eq hi
        have eq := opposite (w := w v) (c := u) hu i
        simp only [u, if_pos hi, if_neg diff] at eq
        apply ha
        exact mem_image.mpr ⟨(v,i), mem_filter.mpr
          ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,hv,hF⟩,mem_univ _⟩,hi⟩,eq.symm⟩
      · push Not at hit
        apply ht v hv (fun i => mem_erase.mpr ⟨hit i,hF i⟩)
        simpa only [u, if_neg (hit _)] using hu
    · exact ⟨fun _ => 0, fun _ _ hF => (hn ⟨_,hF 0⟩).elim⟩

private theorem refineColors {E I : Type} [Fintype E] [Fintype I]
    {w : I → Fin 4 → E} {valid : I → Prop} (c : E → Fin m)
    {d : ℕ} (hs : ∀ F : Finset E, Nat.card {v : I //
      (valid v ∧ c (w v 0) = c (w v 2) ∧ c (w v 1) = c (w v 3)) ∧
      ∀ i, w v i ∈ F} ≤ d * F.card)
    (hd : ∀ v, valid v → ∀ i, w v i ≠ w v (i + 2)) :
    ∃ b : E → Fin ((4*d+1) * m), (∀ x y, b x = b y → c x = c y) ∧
      ∀ v, valid v → ¬ (b (w v 0) = b (w v 2) ∧ b (w v 1) = b (w v 3)) := by
  obtain ⟨t,ht⟩ := label (w := w)
    (bad := fun v => valid v ∧ c (w v 0) = c (w v 2) ∧ c (w v 1) = c (w v 3))
    hs (fun v h => hd v h.1) univ
  let enc : (Fin (4*d+1) × Fin m) ≃ Fin ((4*d+1) * m) :=
    Fintype.equivFinOfCardEq (by simp)
  refine ⟨fun x => enc (t x,c x), fun _ _ h => congrArg Prod.snd (enc.injective h), ?_⟩
  intro v hv h
  have a := enc.injective h.1
  have b := enc.injective h.2
  exact ht v ⟨hv,congrArg Prod.snd a,congrArg Prod.snd b⟩ (fun _ => mem_univ _)
    ⟨congrArg Prod.fst a,congrArg Prod.fst b⟩

private theorem path_ne (v : Fin 5 → Fin n) (hv : Function.Injective v) (i : Fin 4) :
    ![s(v 0,v 1), s(v 1,v 2), s(v 2,v 3), s(v 3,v 4)] i ≠
      ![s(v 0,v 1), s(v 1,v 2), s(v 2,v 3), s(v 3,v 4)] (i + 2) := by
  fin_cases i <;> intro h <;> rcases Sym2.eq_iff.mp h with h | h <;>
    exact absurd (hv h.1) (by decide)

private theorem square_ne (v : Fin 4 → Fin n) (hv : Function.Injective v) (i : Fin 4) :
    ![s(v 0,v 1), s(v 1,v 2), s(v 2,v 3), s(v 3,v 0)] i ≠
      ![s(v 0,v 1), s(v 1,v 2), s(v 2,v 3), s(v 3,v 0)] (i + 2) := by
  fin_cases i <;> intro h <;> rcases Sym2.eq_iff.mp h with h | h <;>
    exact absurd (hv h.1) (by decide)

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_opg_star_chromatic_index_of_complete_graphs_R2.H2 := by
  rintro ⟨A,d,hA,paths⟩ ⟨B,k,squares⟩
  let C := max ((4*d+1) * A) B
  have hc : 1 ≤ C := le_trans (Nat.mul_pos (Nat.succ_pos _) hA) (le_max_left _ _)
  refine ⟨(4*k+1) * C, Nat.mul_pos (Nat.succ_pos _) hc, ?_⟩
  intro n hn
  obtain ⟨c,hc₀,hs⟩ := paths n hn
  obtain ⟨p,hp,hnp⟩ := refineColors
    (w := fun v : Fin 5 → Fin n => ![s(v 0,v 1), s(v 1,v 2), s(v 2,v 3), s(v 3,v 4)])
    (valid := Function.Injective) c hs path_ne
  have le : (4*d+1) * (A*n) ≤ C*n := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right n (le_max_left _ _)
  let q := fun x => Fin.castLE le (p x)
  have back (x y : Sym2 (Fin n)) (h : q x = q y) : p x = p y :=
    Fin.ext (congrArg (fun z : Fin (C*n) => z.val) h)
  let good (c : Sym2 (Fin n) → Fin (C*n)) :=
    (∀ v : Fin 3 → Fin n, Function.Injective v → c s(v 0,v 1) ≠ c s(v 1,v 2)) ∧
    ∀ v : Fin 5 → Fin n, Function.Injective v →
      ¬ (c s(v 0,v 1) = c s(v 2,v 3) ∧ c s(v 1,v 2) = c s(v 3,v 4))
  let bad (c : Sym2 (Fin n) → Fin (C*n)) (v : Fin 4 → Fin n) :=
    Function.Injective v ∧ c s(v 0,v 1) = c s(v 2,v 3) ∧ c s(v 1,v 2) = c s(v 3,v 0)
  let count (c : Sym2 (Fin n) → Fin (C*n)) := (univ.filter (bad c)).card
  have hq : good q := by
    refine ⟨fun v hv h => hc₀ v hv (hp _ _ (back _ _ h)), ?_⟩
    exact fun v hv h => hnp v hv ⟨back _ _ h.1,back _ _ h.2⟩
  let choices := univ.filter fun b : Sym2 (Fin n) → Fin (C*n) => good b
  obtain ⟨b,hb,hmin⟩ := exists_min_image choices count
    ⟨q,mem_filter.mpr ⟨mem_univ _,hq⟩⟩
  have hgood : good b := (mem_filter.mp hb).2
  have sparse := squares n (C*n) hn (Nat.mul_le_mul_right n (le_max_right _ _)) b hgood
    (fun a ha => hmin a (mem_filter.mpr ⟨mem_univ _,ha⟩))
  obtain ⟨r,hr,hnr⟩ := refineColors
    (w := fun v : Fin 4 → Fin n => ![s(v 0,v 1), s(v 1,v 2), s(v 2,v 3), s(v 3,v 0)])
    (valid := Function.Injective) b sparse square_ne
  rw [Nat.mul_assoc]
  refine ⟨r,fun v hv h => hgood.1 v hv (hr _ _ h),?_,hnr⟩
  exact fun v hv h => hgood.2 v hv ⟨hr _ _ h.1,hr _ _ h.2⟩

end OMA.R_opg_star_chromatic_index_of_complete_graphs_R2_H2_R1
