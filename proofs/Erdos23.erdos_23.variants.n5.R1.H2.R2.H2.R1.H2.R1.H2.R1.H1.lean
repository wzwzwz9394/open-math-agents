import OMAReductions.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H2_R1_H2_R1

-- Credit: @AvPrince26

open Finset

namespace NineColumns

lemma count_inc (U X : Finset (Fin 25)) (S : Fin 25 → Finset (Fin 25)) :
    (∑ a ∈ U, (X.filter fun x => a ∈ S x).card) = ∑ x ∈ X, (S x ∩ U).card := by
  simp_rw [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [inter_comm, ← filter_mem_eq_inter, card_filter]

lemma score_cut (A C : Finset (Fin 25)) (S D : Fin 25 → Finset (Fin 25)) (m w : ℕ)
    (rows : ∀ x ∈ C, S x ⊆ A ∧ D x ⊆ C ∧ (S x).card + (D x).card ≤ 8)
    (sumS : (∑ x ∈ C, (S x).card) = w)
    (U T : Finset (Fin 25)) (ua : U ⊆ A) (sub : T ⊆ C)
    (ind : ∀ x ∈ T, ∀ y ∈ T, y ∉ D x)
    (ok : m ≤ 25 + ∑ x ∈ C, (if x ∈ T then (S x ∩ U).card + (D x).card
      else (S x \ U).card)) :
    m + (∑ a ∈ A, min ((C.filter fun x => a ∈ S x) ∩ T).card
      ((C.filter fun x => a ∈ S x) \ T).card) ≤
      25 + w + (∑ x ∈ T, (D x \ T).card) := by
  have left : (∑ a ∈ A \ U, ((C.filter fun x => a ∈ S x) ∩ T).card) =
      ∑ x ∈ T, (S x \ U).card := by
    have eq (a : Fin 25) : (C.filter fun x => a ∈ S x) ∩ T =
        T.filter fun x => a ∈ S x := by
      ext x
      simp only [mem_inter, mem_filter]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨sub h.1, h.2⟩, h.1⟩⟩
    simp_rw [eq]
    rw [count_inc]
    refine sum_congr rfl fun x hx => congrArg Finset.card ?_
    ext a
    simp only [mem_inter, mem_sdiff]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, (rows x (sub hx)).1 h.1, h.2⟩⟩
  have right : (∑ a ∈ U, ((C.filter fun x => a ∈ S x) \ T).card) =
      ∑ x ∈ C \ T, (S x ∩ U).card := by
    have eq (a : Fin 25) : (C.filter fun x => a ∈ S x) \ T =
        (C \ T).filter fun x => a ∈ S x := by
      ext x
      simp only [mem_sdiff, mem_filter]
      exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩
    simp_rw [eq]
    exact count_inc U (C \ T) S
  have loss : (∑ a ∈ A, min ((C.filter fun x => a ∈ S x) ∩ T).card
        ((C.filter fun x => a ∈ S x) \ T).card) ≤
      (∑ x ∈ T, (S x \ U).card) + ∑ x ∈ C \ T, (S x ∩ U).card := by
    rw [← sum_sdiff ua, ← left, ← right]
    exact Nat.add_le_add (sum_le_sum fun _ _ => min_le_left _ _)
      (sum_le_sum fun _ _ => min_le_right _ _)
  let score (x : Fin 25) := if x ∈ T then (S x ∩ U).card + (D x).card else (S x \ U).card
  change m ≤ 25 + ∑ x ∈ C, score x at ok
  have inside : (∑ x ∈ T, score x) + (∑ x ∈ T, (S x \ U).card) =
      (∑ x ∈ T, (S x).card) + ∑ x ∈ T, (D x \ T).card := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    have dis : Disjoint (D x) T := disjoint_left.mpr fun y hy ht => ind x hx y ht hy
    simp only [score, if_pos hx, sdiff_eq_self_of_disjoint dis]
    have := card_inter_add_card_sdiff (S x) U
    omega
  have outside : (∑ x ∈ C \ T, score x) + (∑ x ∈ C \ T, (S x ∩ U).card) =
      ∑ x ∈ C \ T, (S x).card := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    simpa only [score, if_neg (mem_sdiff.mp hx).2] using card_sdiff_add_card_inter (S x) U
  rw [← sum_sdiff sub] at ok sumS
  omega

lemma reverse_cut (A C : Finset (Fin 25)) (S D : Fin 25 → Finset (Fin 25)) (m w : ℕ)
    (nc : C.card = 16)
    (rows : ∀ x ∈ C, S x ⊆ A ∧ D x ⊆ C ∧ (S x).card + (D x).card ≤ 8)
    (adj : ∀ x ∈ C, ∀ y ∈ C, y ∈ D x ↔ Disjoint (S x) (S y))
    (T : Finset (Fin 25)) (sub : T ⊆ C)
    (ok : m + (∑ a ∈ A, min ((C.filter fun x => a ∈ S x) ∩ T).card
      ((C.filter fun x => a ∈ S x) \ T).card) ≤
      25 + w + (∑ x ∈ T, (D x \ T).card)) :
    ∃ U : Finset (Fin 25), U ⊆ C ∧ U.card ≤ 8 ∧
      m + (∑ a ∈ A, min ((C.filter fun x => a ∈ S x) ∩ U).card
        ((C.filter fun x => a ∈ S x) \ U).card) ≤
        25 + w + (∑ x ∈ U, (D x \ U).card) := by
  by_cases small : T.card ≤ 8
  · exact ⟨T, sub, small, ok⟩
  let U := C \ T
  have usub : U ⊆ C := sdiff_subset
  have size : U.card ≤ 8 := by
    change (C \ T).card ≤ 8
    rw [card_sdiff_of_subset sub, nc]
    omega
  have swap (X : Finset (Fin 25)) (hx : X ⊆ C) :
      X ∩ U = X \ T ∧ X \ U = X ∩ T := by
    constructor <;> ext x <;> by_cases h : x ∈ X
    · simp [U, h, hx h]
    · simp [h]
    · simp [U, h, hx h]
    · simp [h]
  have loss : (∑ a ∈ A, min ((C.filter fun x => a ∈ S x) ∩ U).card
      ((C.filter fun x => a ∈ S x) \ U).card) =
      ∑ a ∈ A, min ((C.filter fun x => a ∈ S x) ∩ T).card
        ((C.filter fun x => a ∈ S x) \ T).card := by
    refine sum_congr rfl fun a _ => ?_
    obtain ⟨left, right⟩ := swap (C.filter fun x => a ∈ S x) (filter_subset _ _)
    rw [left, right, min_comm]
  have edges : (∑ x ∈ U, (D x \ U).card) = ∑ y ∈ T, (D y \ T).card := by
    calc
      _ = ∑ x ∈ U, (T ∩ D x).card := by
        refine sum_congr rfl fun x hx => ?_
        rw [(swap (D x) (rows x (usub hx)).2.1).2, inter_comm]
      _ = ∑ y ∈ T, (U ∩ D y).card := by
        simp_rw [← filter_mem_eq_inter, card_filter]
        rw [sum_comm]
        refine sum_congr rfl fun y hy => sum_congr rfl fun x hx => ?_
        have xy : y ∈ D x ↔ x ∈ D y :=
          (adj x (usub hx) y (sub hy)).trans
            (disjoint_comm.trans (adj y (sub hy) x (usub hx)).symm)
        simp only [xy]
      _ = _ := by
        refine sum_congr rfl fun y hy => ?_
        rw [inter_comm, (swap (D y) (rows y (sub hy)).2.1).1]
  refine ⟨U, usub, size, ?_⟩
  rw [loss, edges]
  exact ok

lemma many_full (C : Finset (Fin 25)) (S D : Fin 25 → Finset (Fin 25)) (m w : ℕ)
    (nc : C.card = 16) (lo : 97 ≤ m) (gap : w + 26 ≤ m)
    (deg : ∀ x ∈ C, (S x).card + (D x).card ≤ 8)
    (upper : ∀ x ∈ C, (S x).card ≤ 5)
    (sumS : (∑ x ∈ C, (S x).card) = w)
    (total : w + (∑ x ∈ C, ((S x).card + (D x).card)) = 2 * m) :
    (∑ x ∈ C, (8 - ((S x).card + (D x).card))) ≤ 5 ∧
    2 ≤ (C.filter (fun x => (S x).card = 5 ∧ (D x).card = 3)).card := by
  have bal : (∑ x ∈ C, (8 - ((S x).card + (D x).card))) +
      (∑ x ∈ C, ((S x).card + (D x).card)) = 16 * 8 := by
    rw [← sum_add_distrib, ← nc, ← smul_eq_mul, ← sum_const]
    exact sum_congr rfl fun x hx => Nat.sub_add_cancel (deg x hx)
  have pay : (∑ x ∈ C, (S x).card) ≤ ∑ x ∈ C,
      (4 + (8 - ((S x).card + (D x).card)) +
       (if (S x).card = 5 ∧ (D x).card = 3 then 1 else 0)) := by
    refine sum_le_sum fun x hx => ?_
    have h := deg x hx
    have u := upper x hx
    split_ifs <;> omega
  rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, nc] at pay
  rw [card_filter]
  constructor <;> omega

lemma choose_full (A C : Finset (Fin 25)) (S D : Fin 25 → Finset (Fin 25))
    (na : A.card = 9)
    (rows : ∀ x ∈ C, S x ⊆ A ∧ D x ⊆ C ∧ (S x).card + (D x).card ≤ 8)
    (rangeS : ∀ x ∈ C, 4 ≤ (S x).card ∧ (S x).card ≤ 5)
    (adj : ∀ x ∈ C, ∀ y ∈ C, y ∈ D x ↔ Disjoint (S x) (S y))
    (deficit : (∑ x ∈ C, (8 - ((S x).card + (D x).card))) ≤ 5)
    (many : 2 ≤ (C.filter (fun x => (S x).card = 5 ∧ (D x).card = 3)).card) :
    ∃ x ∈ C, (S x).card = 5 ∧ (D x).card = 3 ∧
      ∃ y ∈ D x, 8 ≤ 2 * (D y).card + (C.filter (fun z => S z = S x)).card := by
  let H := C.filter fun x => (S x).card = 5 ∧ (D x).card = 3
  change 2 ≤ H.card at many
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < H.card by omega)
  have pos : 0 < (H.erase x).card := by rw [card_erase_of_mem hx]; omega
  obtain ⟨z, hz⟩ := card_pos.mp pos
  obtain ⟨hzx, hz⟩ := mem_erase.mp hz
  obtain ⟨xc, _, dx⟩ := mem_filter.mp hx
  obtain ⟨zc, _, dz⟩ := mem_filter.mp hz
  have comp (u) (hu : u ∈ H) (v) (hv : v ∈ D u) :
      (S v).card = 4 ∧ S u = A \ S v := by
    obtain ⟨uc, su, _⟩ := mem_filter.mp hu
    have vc := (rows u uc).2.1 hv
    have dis := (adj u uc v vc).mp hv
    have sub : S u ∪ S v ⊆ A := union_subset (rows u uc).1 (rows v vc).1
    have lim := card_le_card sub
    rw [card_union_of_disjoint dis] at lim
    have lo := (rangeS v vc).1
    have eq : S u ∪ S v = A := eq_of_subset_of_card_le sub (by
      rw [card_union_of_disjoint dis]
      omega)
    refine ⟨by omega, ?_⟩
    ext a
    refine ⟨fun h => mem_sdiff.mpr ⟨(rows u uc).1 h, disjoint_left.mp dis h⟩, ?_⟩
    intro h
    have ha : a ∈ S u ∪ S v := by rw [eq]; exact (mem_sdiff.mp h).1
    exact (mem_union.mp ha).resolve_right (mem_sdiff.mp h).2
  have cap (T : Finset (Fin 25)) (sub : T ⊆ C) (k : ℕ)
      (low : ∀ v ∈ T, k ≤ 8 - ((S v).card + (D v).card)) : T.card * k ≤ 5 := by
    calc
      T.card * k = ∑ _v ∈ T, k := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ v ∈ T, (8 - ((S v).card + (D v).card)) := sum_le_sum low
      _ ≤ ∑ v ∈ C, (8 - ((S v).card + (D v).card)) := sum_le_sum_of_subset sub
      _ ≤ 5 := deficit
  by_contra fail
  have small (u) (hu : u ∈ H) (v) (hv : v ∈ D u) :
      2 * (D v).card + (C.filter (fun t => S t = S u)).card < 8 := by
    obtain ⟨uc, su, du⟩ := mem_filter.mp hu
    exact lt_of_not_ge fun h => fail ⟨u, uc, su, du, v, hv, h⟩
  by_cases same : S z = S x
  · have pair : ({z, x} : Finset (Fin 25)) ⊆ C.filter (fun t => S t = S x) := by
      intro t ht
      rcases mem_insert.mp ht with h | h
      · subst t
        exact mem_filter.mpr ⟨zc, same⟩
      · have htx := mem_singleton.mp h
        subst t
        exact mem_filter.mpr ⟨xc, rfl⟩
    have copies := card_le_card pair
    rw [card_pair hzx] at copies
    have lim := cap (D x) (rows x xc).2.1 2 (by
      intro v hv
      have s := (comp x hx v hv).1
      have d := small x hx v hv
      omega)
    omega
  · have dis : Disjoint (D x) (D z) := disjoint_left.mpr fun v hv hv' =>
      same ((comp z hz v hv').2.trans (comp x hx v hv).2.symm)
    have low (u) (hu : u ∈ H) (v) (hv : v ∈ D u) :
        1 ≤ 8 - ((S v).card + (D v).card) := by
      have s := (comp u hu v hv).1
      have d := small u hu v hv
      omega
    have lim := cap (D x ∪ D z) (union_subset (rows x xc).2.1 (rows z zc).2.1) 1 (by
      intro v hv
      exact (mem_union.mp hv).elim (low x hx v) (low z hz v))
    rw [card_union_of_disjoint dis] at lim
    omega

/- For each a in U the tie among two points of U is decided by
   membership of a. Two selected supports must intersect. -/
abbrev pick (X U : Finset (Fin 25)) (a : Fin 25) :=
  3 ≤ (X ∩ U).card ∨ ((X ∩ U).card = 2 ∧ a ∈ X)

def value (X U : Finset (Fin 25)) (d : ℕ) (a : Fin 25) : ℕ :=
  if pick X U a then (X ∩ U).card + d else X.card - (X ∩ U).card

lemma meet (X Y U : Finset (Fin 25)) (a : Fin 25) (hu : U.card = 4)
    (hx : pick X U a) (hy : pick Y U a) : ¬ Disjoint X Y := by
  intro dis
  have sub : X ∩ U ∪ Y ∩ U ⊆ U := union_subset inter_subset_right inter_subset_right
  have lim := card_le_card sub
  have d : Disjoint (X ∩ U) (Y ∩ U) :=
    disjoint_left.mpr fun _ h h' => disjoint_left.mp dis (mem_inter.mp h).1 (mem_inter.mp h').1
  rw [card_union_of_disjoint d, hu] at lim
  rcases hx with hx | ⟨hx, ax⟩ <;> rcases hy with hy | ⟨hy, ay⟩
  · omega
  · omega
  · omega
  · exact disjoint_left.mp dis ax ay

-- Extra contributions for copies of U and for sets disjoint from U.
def extra (X U : Finset (Fin 25)) : ℕ :=
  if (X ∩ U).card = 0 then X.card - 2 else if (X ∩ U).card = 4 ∧ X.card = 4 then 2 else 0

lemma row_value (X U : Finset (Fin 25)) (d : ℕ)
    (hu : U.card = 4) (lo : 4 ≤ X.card) (hi : X.card ≤ 5) (deg : X.card + d ≤ 8) :
    4 * ((X ∩ U).card + (X.card + d) + extra X U) ≤
      (∑ a ∈ U, value X U d a) + 24 := by
  have split := card_inter_add_card_sdiff X U
  have lim := card_le_card (show X ∩ U ⊆ U from inter_subset_right)
  by_cases high : 3 ≤ (X ∩ U).card
  · simp only [value, pick, high, true_or, if_true, sum_const, smul_eq_mul, hu]
    unfold extra
    split_ifs <;> omega
  by_cases tie : (X ∩ U).card = 2
  · have eq : (∑ a ∈ U, value X U d a) =
        (U ∩ X).card * (2+d) + (U \ X).card * (X \ U).card := by
      have decomp : U \ (U ∩ X) = U \ X := by
        ext a
        by_cases ha : a ∈ U <;> simp [ha]
      rw [← sum_sdiff (show U ∩ X ⊆ U from inter_subset_left), decomp, add_comm]
      rw [← smul_eq_mul, ← smul_eq_mul, ← sum_const, ← sum_const]
      refine congrArg₂ (· + ·) (sum_congr rfl fun a ha => ?_) (sum_congr rfl fun a ha => ?_)
      · simp [value, pick, tie, (mem_inter.mp ha).2]
      · simp only [value, pick, (mem_sdiff.mp ha).2, and_false, or_false, if_neg high]
        omega
    have h := card_inter_add_card_sdiff U X
    rw [inter_comm, tie] at h eq
    rw [eq, show (U \ X).card = 2 by omega]
    unfold extra
    split_ifs <;> omega
  · have none (a : Fin 25) : ¬pick X U a :=
      fun h => h.elim high (fun h => tie h.1)
    simp only [value, none, if_false, sum_const, smul_eq_mul, hu]
    unfold extra
    split_ifs <;> omega

lemma gain (A C : Finset (Fin 25)) (S D : Fin 25 → Finset (Fin 25))
    (rows : ∀ x ∈ C, S x ⊆ A ∧ D x ⊆ C ∧ (S x).card + (D x).card ≤ 8)
    (rangeS : ∀ x ∈ C, 4 ≤ (S x).card ∧ (S x).card ≤ 5)
    (adj : ∀ x ∈ C, ∀ y ∈ C, y ∈ D x ↔ Disjoint (S x) (S y))
    (x y : Fin 25) (xc : x ∈ C) (sx : (S x).card = 5) (dx : (D x).card = 3)
    (yx : y ∈ D x) (many : 8 ≤ 2 * (D y).card + (C.filter (fun z => S z = S x)).card)
    (U : Finset (Fin 25)) (eq : U = A \ S x) (hu : U.card = 4) :
    14 ≤ ∑ z ∈ C, extra (S z) U := by
  have yC := (rows x xc).2.1 yx
  have left (z) (hz : z ∈ D x) : S z = U := by
    have zC := (rows x xc).2.1 hz
    have dis := (adj x xc z zC).mp hz
    refine eq_of_subset_of_card_le ?_ (by rw [hu]; exact (rangeS z zC).1)
    rw [eq]
    exact fun a ha => mem_sdiff.mpr ⟨(rows z zC).1 ha, disjoint_left.mp dis.symm ha⟩
  have right (z) (hz : z ∈ D y) : (S z ∩ U).card = 0 := by
    have dis := (adj y yC z ((rows y yC).2.1 hz)).mp hz
    rw [← left y yx, disjoint_iff_inter_eq_empty.mp dis.symm, card_empty]
  have copies (z) (hz : S z = S x) : (S z ∩ U).card = 0 := by
    rw [hz, eq]
    have dis : Disjoint (S x) (A \ S x) :=
      disjoint_left.mpr fun a ha ha' => (mem_sdiff.mp ha').2 ha
    rw [disjoint_iff_inter_eq_empty.mp dis, card_empty]
  have total : (∑ z ∈ C, (2 * (if z ∈ D x then 1 else 0) +
      2 * (if z ∈ D y then 1 else 0) + (if S z = S x then 1 else 0))) ≤
      ∑ z ∈ C, extra (S z) U := by
    refine sum_le_sum fun z hz => ?_
    have lo := (rangeS z hz).1
    unfold extra
    by_cases h : z ∈ D x
    · have h₁ : (S z ∩ U).card = 4 := by rw [left z h, inter_self, hu]
      have h₂ : (S z).card = 4 := by rw [left z h, hu]
      have h₃ : z ∉ D y := fun hz => by have := right z hz; omega
      have h₄ : S z ≠ S x := fun hz => by have := copies z hz; omega
      simp [h, h₁, h₂, h₃, h₄]
    · by_cases c : S z = S x
      · have sc : (S z).card = 5 := by rw [c, sx]
        rw [if_neg h, if_pos c, if_pos (copies z c)]
        split_ifs <;> omega
      · rw [if_neg h, if_neg c]
        by_cases f : z ∈ D y
        · rw [if_pos f, if_pos (right z f)]
          omega
        · simp [f]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← card_filter,
    ← card_filter, ← card_filter, filter_mem_eq_inter, filter_mem_eq_inter,
    inter_eq_right.mpr (rows x xc).2.1, inter_eq_right.mpr (rows y yC).2.1] at total
  omega

lemma average (A C : Finset (Fin 25)) (S D : Fin 25 → Finset (Fin 25)) (m w : ℕ)
    (na : A.card = 9) (nc : C.card = 16) (lo : 97 ≤ m)
    (rows : ∀ x ∈ C, S x ⊆ A ∧ D x ⊆ C ∧ (S x).card + (D x).card ≤ 8)
    (cols : ∀ a ∈ A, (C.filter fun x => a ∈ S x).card ≤ 8)
    (wt : w = ∑ a ∈ A, (C.filter fun x => a ∈ S x).card)
    (total : w + (∑ x ∈ C, ((S x).card + (D x).card)) = 2 * m)
    (rangeS : ∀ x ∈ C, 4 ≤ (S x).card ∧ (S x).card ≤ 5)
    (U : Finset (Fin 25)) (ua : U ⊆ A) (hu : U.card = 4)
    (bonus : 14 ≤ ∑ z ∈ C, extra (S z) U) :
    ∃ a ∈ U, m ≤ 25 + ∑ x ∈ C, value (S x) U (D x).card a := by
  have rest : (∑ a ∈ A \ U, (C.filter fun x => a ∈ S x).card) ≤
      ∑ _a ∈ A \ U, 8 := sum_le_sum fun a ha => cols a (mem_sdiff.mp ha).1
  rw [sum_const, smul_eq_mul, card_sdiff_of_subset ua, na, hu] at rest
  rw [← sum_sdiff ua, count_inc U C S] at wt
  have agg : (∑ x ∈ C, 4 * ((S x ∩ U).card + ((S x).card + (D x).card) +
        extra (S x) U)) ≤ ∑ x ∈ C, ((∑ a ∈ U, value (S x) U (D x).card a) + 24) :=
    sum_le_sum fun x hx => row_value _ _ _ hu (rangeS x hx).1 (rangeS x hx).2 (rows x hx).2.2
  rw [← mul_sum, sum_add_distrib, sum_add_distrib] at agg
  conv_rhs at agg => rw [sum_add_distrib, sum_const, smul_eq_mul, nc, sum_comm]
  by_contra fail
  have low : (∑ a ∈ U, (26 + ∑ x ∈ C, value (S x) U (D x).card a)) ≤ ∑ _a ∈ U, m := by
    refine sum_le_sum fun a ha => ?_
    have h : ¬ m ≤ 25 + ∑ x ∈ C, value (S x) U (D x).card a := fun h => fail ⟨a, ha, h⟩
    omega
  rw [sum_add_distrib, sum_const, sum_const, smul_eq_mul, smul_eq_mul, hu] at low
  omega

end NineColumns

open NineColumns

theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro A C S D m w na nc _ac lo _hi gap _lower rows cols wt total rangeS adj
  have sumS : (∑ z ∈ C, (S z).card) = w := by
    rw [wt, count_inc]
    refine sum_congr rfl fun z hz => ?_
    rw [inter_eq_left.mpr (rows z hz).1]
  obtain ⟨deficit, many⟩ := many_full C S D m w nc lo gap (fun x hx => (rows x hx).2.2)
    (fun x hx => (rangeS x hx).2) sumS total
  obtain ⟨x,xc,sx,dx,y,yx,good⟩ := choose_full A C S D na rows rangeS adj deficit many
  let U := A \ S x
  have ua : U ⊆ A := sdiff_subset
  have hu : U.card = 4 := by
    unfold U
    rw [card_sdiff_of_subset (rows x xc).1, na, sx]
  have bonus := gain A C S D rows rangeS adj x y xc sx dx yx good U rfl hu
  obtain ⟨a,_ha,high⟩ := average A C S D m w na nc lo rows cols wt total rangeS U ua hu bonus
  let T := C.filter fun z => pick (S z) U a
  have sub : T ⊆ C := filter_subset _ _
  refine reverse_cut A C S D m w nc rows adj T sub
    (score_cut A C S D m w rows sumS U T ua sub ?_ ?_)
  · intro z hz t ht edge
    exact meet (S z) (S t) U a hu (mem_filter.mp hz).2 (mem_filter.mp ht).2
      ((adj z (sub hz) t (sub ht)).mp edge)
  · refine high.trans (Nat.add_le_add_left ?_ 25)
    refine sum_le_sum fun z hz => ?_
    have split := card_inter_add_card_sdiff (S z) U
    simp only [value, T, mem_filter, hz, true_and]
    split_ifs <;> omega
