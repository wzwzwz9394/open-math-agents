import OMAStatements.S_oeis_a206264

namespace OMA.S_oeis_a206264

open PowerSeries Finset



/-! ## Rows, the conditions on pairs and triples of rows -/

/-- A row. -/
abbrev Row := Fin 6 → Fin 2

/-- The conditions between two consecutive rows r (above) and s (below). -/
def Qpair (r s : Row) : Prop :=
  (∀ j j' j'' : Fin 6, j'.val = j.val + 1 → j''.val = j'.val + 1 → incr (r j) (r j') (s j) (s j') = incr (r j') (r j'') (s j') (s j''))

/-- The conditions on three consecutive rows r, s, t. -/
def Ttrip (r s t : Row) : Prop :=
  (∀ j j' : Fin 6, j'.val = j.val + 1 → incr (r j) (r j') (s j) (s j') = incr (s j) (s j') (t j) (t j'))

instance : DecidableRel Qpair := fun r s => by unfold Qpair; infer_instance

instance (r s t : Row) : Decidable (Ttrip r s t) := by unfold Ttrip; infer_instance

/-- Consecutive pairs and triples of rows satisfy the conditions. -/
def Valid {m : ℕ} (x : Fin m → Row) : Prop :=
  (∀ i i' : Fin m, i'.val = i.val + 1 → Qpair (x i) (x i')) ∧
    ∀ i i' i'' : Fin m, i'.val = i.val + 1 → i''.val = i'.val + 1 → Ttrip (x i) (x i') (x i'')

instance {m : ℕ} : DecidablePred (@Valid m) := fun x => by unfold Valid; infer_instance

/-- The number of valid arrays with n + 1 rows. -/
def cnt (n : ℕ) : ℕ := ((univ : Finset (Fin (n + 1) → Row)).filter Valid).card

lemma a_eq (n : ℕ) : a n = cnt n := by
  unfold a cnt
  exact congrArg Finset.card (Finset.filter_congr (fun x _ => Iff.rfl))

lemma valid_cons {m : ℕ} (r : Row) (g : Fin (m + 2) → Row) :
    Valid (Fin.cons r g : Fin (m + 3) → Row) ↔ Qpair r (g 0) ∧ Ttrip r (g 0) (g 1) ∧ Valid g := by
  simp [Valid, Fin.forall_fin_succ (n := m+2)]
  have h : (∀ i j : Fin (m+2), i = 0 → j.val = i.val + 1 → Ttrip r (g i) (g j)) ↔
      Ttrip r (g 0) (g 1) := by
    refine ⟨fun f => f 0 1 rfl rfl, ?_⟩
    rintro f _ j rfl hj
    rwa [show j = 1 from Fin.ext hj]
  rw [h]
  tauto

/-- W(n, r, s): valid arrays with n + 2 rows whose first two rows are r, s. -/
def W (n : ℕ) (r s : Row) : ℕ :=
  ((univ : Finset (Fin (n + 2) → Row)).filter (fun x => Valid x ∧ x 0 = r ∧ x 1 = s)).card

lemma W_zero (r s : Row) : W 0 r s = if Qpair r s then 1 else 0 := by
  unfold W
  split_ifs with hq
  · rw [Finset.card_eq_one]
    refine ⟨![r, s], ?_⟩
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    conv_rhs => rw [funext_iff]
    simp [Valid, Fin.forall_fin_succ]
    grind
  · rw [Finset.card_eq_zero]
    ext x
    simp [Valid, Fin.forall_fin_succ]
    grind

/-- Prepending the row r. -/
def consEmb (n : ℕ) (r : Row) : (Fin (n + 2) → Row) ↪ (Fin (n + 3) → Row) where
  toFun g := Fin.cons r g
  inj' g g' h := by
    funext i
    have := congrFun h i.succ
    simpa using this

lemma consEmb_apply (n : ℕ) (r : Row) (g : Fin (n + 2) → Row) :
    consEmb n r g = Fin.cons r g := rfl

lemma W_succ (n : ℕ) (r s : Row) :
    W (n + 1) r s = if Qpair r s then ∑ t : Row, (if Ttrip r s t then W n s t else 0) else 0 := by
  have e : ((univ : Finset (Fin (n + 3) → Row)).filter (fun x => Valid x ∧ x 0 = r ∧ x 1 = s)) =
      (((univ : Finset (Fin (n + 2) → Row)).filter
        (fun y => (Qpair r (y 0) ∧ Ttrip r (y 0) (y 1)) ∧ (Valid y ∧ y 0 = s))).map
          (consEmb n r)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, consEmb_apply]
    constructor
    · rintro ⟨hv, h0, h1⟩
      refine ⟨Fin.tail x, ?_, ?_⟩
      · have hx : x = Fin.cons r (Fin.tail x) := by
          rw [← h0]; exact (Fin.cons_self_tail x).symm
        rw [hx, valid_cons] at hv
        have hs : Fin.tail x 0 = s := by
          rw [← h1]; rfl
        exact ⟨⟨hv.1, hv.2.1⟩, hv.2.2, hs⟩
      · rw [← h0]; exact Fin.cons_self_tail x
    · rintro ⟨y, ⟨⟨hq, ht⟩, hv, hy0⟩, rfl⟩
      exact ⟨(valid_cons r y).2 ⟨hq, ht, hv⟩, by simp, by simpa using hy0⟩
  unfold W
  rw [e, Finset.card_map]
  split_ifs with hq
  · rw [Finset.card_eq_sum_card_fiberwise (f := fun y => y 1) (t := univ) (by simp)]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    split_ifs
    · congr 1
      ext y
      simp only [mem_filter, mem_univ, true_and]
      grind
    · rw [card_eq_zero]
      ext y
      simp only [mem_filter, mem_univ, true_and, notMem_empty]
      grind
  · rw [card_eq_zero]
    ext y
    simp only [mem_filter, mem_univ, true_and, notMem_empty]
    grind

lemma cnt_sum (n : ℕ) : cnt (n + 1) = ∑ r : Row, ∑ s : Row, W n r s := by
  unfold cnt W
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x => x 0) (t := univ) (by simp)]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x => x 1) (t := univ) (by simp)]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  congr 1
  ext x
  simp [and_assoc]

lemma sum_cons {m : ℕ} (f : (Fin (m + 1) → Fin 2) → ℕ) :
    ∑ s : Fin (m + 1) → Fin 2, f s = ∑ x : Fin 2, ∑ t : Fin m → Fin 2, f (Fin.cons x t) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Fin.consEquiv fun _ => Fin 2).symm _ _
    (fun s => by simp [Fin.consEquiv, Fin.cons_self_tail])

lemma sum_row (f : Row → ℕ) :
    ∑ s : Row, f s = ∑ x0 : Fin 2, ∑ x1 : Fin 2, ∑ x2 : Fin 2, ∑ x3 : Fin 2, ∑ x4 : Fin 2, ∑ x5 : Fin 2, f ![x0, x1, x2, x3, x4, x5] := by
  rw [sum_cons]
  refine Finset.sum_congr rfl (fun x0 _ => ?_)
  rw [sum_cons]
  refine Finset.sum_congr rfl (fun x1 _ => ?_)
  rw [sum_cons]
  refine Finset.sum_congr rfl (fun x2 _ => ?_)
  rw [sum_cons]
  refine Finset.sum_congr rfl (fun x3 _ => ?_)
  rw [sum_cons]
  refine Finset.sum_congr rfl (fun x4 _ => ?_)
  rw [sum_cons]
  refine Finset.sum_congr rfl (fun x5 _ => ?_)
  rw [Fintype.sum_unique]
  exact congrArg f (by funext j; fin_cases j <;> rfl)

/-! ## The kernel's numeric form -/

/-- The H3 condition on numbers, as a bit of a mask. -/
def gH3 (a b c d e f : ℕ) : Bool := Nat.beq (15085102003281517705 >>> (((((a * 2 + b) * 2 + c) * 2 + d) * 2 + e) * 2 + f) % 2) 1

lemma H3_iff : ∀ a b c d e f : Fin 2, (incr a b d e = incr b c e f) ↔ gH3 a.val b.val c.val d.val e.val f.val = true := by
  decide +kernel

/-- The V2 condition on numbers, as a bit of a mask. -/
def gV2 (a b c d e f : ℕ) : Bool := Nat.beq (15353094253029099745 >>> (((((a * 2 + b) * 2 + c) * 2 + d) * 2 + e) * 2 + f) % 2) 1

lemma V2_iff : ∀ a b c d e f : Fin 2, (incr a b c d = incr c d e f) ↔ gV2 a.val b.val c.val d.val e.val f.val = true := by
  decide +kernel

/-- Qpair on the entries of the two rows. -/
def QB (r0 r1 r2 r3 r4 r5 s0 s1 s2 s3 s4 s5 : ℕ) : Bool := gH3 r0 r1 r2 s0 s1 s2 && gH3 r1 r2 r3 s1 s2 s3 && gH3 r2 r3 r4 s2 s3 s4 && gH3 r3 r4 r5 s3 s4 s5

lemma Q_iff (r s : Row) : Qpair r s ↔ QB (r 0).val (r 1).val (r 2).val (r 3).val (r 4).val (r 5).val (s 0).val (s 1).val (s 2).val (s 3).val (s 4).val (s 5).val = true := by
  simp only [QB, Bool.and_eq_true, and_assoc, ← H3_iff]
  unfold Qpair
  constructor
  · intro h0
    exact ⟨h0 0 1 2 rfl rfl, h0 1 2 3 rfl rfl, h0 2 3 4 rfl rfl, h0 3 4 5 rfl rfl⟩
  · rintro ⟨k0, k1, k2, k3⟩
    intro j j' j'' hj hj'
    rcases j with ⟨j, hj0⟩; rcases j' with ⟨j', hj1⟩; rcases j'' with ⟨j'', hj2⟩
    simp only at hj hj'; subst hj; subst hj'
    have hjw : j < 4 := by omega
    interval_cases j
    · exact k0
    · exact k1
    · exact k2
    · exact k3

lemma Ttrip_explicit (r s t : Row) : Ttrip r s t ↔
    gV2 (r 0).val (r 1).val (s 0).val (s 1).val (t 0).val (t 1).val = true ∧
    gV2 (r 1).val (r 2).val (s 1).val (s 2).val (t 1).val (t 2).val = true ∧
    gV2 (r 2).val (r 3).val (s 2).val (s 3).val (t 2).val (t 3).val = true ∧
    gV2 (r 3).val (r 4).val (s 3).val (s 4).val (t 3).val (t 4).val = true ∧
    gV2 (r 4).val (r 5).val (s 4).val (s 5).val (t 4).val (t 5).val = true := by
  simp only [← V2_iff]
  unfold Ttrip
  constructor
  · intro h0
    exact ⟨h0 0 1 rfl, h0 1 2 rfl, h0 2 3 rfl, h0 3 4 rfl, h0 4 5 rfl⟩
  · rintro ⟨k0, k1, k2, k3, k4⟩
    intro j j' hj
    rcases j with ⟨j, hj0⟩; rcases j' with ⟨j', hj1⟩
    simp only at hj; subst hj
    have hjw : j < 5 := by omega
    interval_cases j
    · exact k0
    · exact k1
    · exact k2
    · exact k3
    · exact k4

/-- The sum of f over 0, ..., 1. -/
def sumK (f : ℕ → ℕ) : ℕ := f 0 + f 1

lemma sumK_fin (f : ℕ → ℕ) : ∑ x : Fin 2, f x.val = sumK f := by
  rw [Fin.sum_univ_eq_sum_range (fun x => f x) 2]
  simp [Finset.sum_range_succ, sumK]


/-- The code of a row: its entries as base-K digits, r 0 the most significant. -/
def code (r : Row) : ℕ := (((((r 0).val * 2 + (r 1).val) * 2 + (r 2).val) * 2 + (r 3).val) * 2 + (r 4).val) * 2 + (r 5).val

lemma code_lt (r : Row) : code r < 64 := by
  unfold code; omega

lemma dig0 (r : Row) : code r / 32 % 2 = (r 0).val := by
  unfold code; omega

lemma dig1 (r : Row) : code r / 16 % 2 = (r 1).val := by
  unfold code; omega

lemma dig2 (r : Row) : code r / 8 % 2 = (r 2).val := by
  unfold code; omega

lemma dig3 (r : Row) : code r / 4 % 2 = (r 3).val := by
  unfold code; omega

lemma dig4 (r : Row) : code r / 2 % 2 = (r 4).val := by
  unfold code; omega

lemma dig5 (r : Row) : code r % 2 = (r 5).val := by
  unfold code; omega

/-- The sum of g over all row codes. -/
def Ts (g : ℕ → ℕ) : ℕ := sumK (fun x0 => sumK (fun x1 => sumK (fun x2 => sumK (fun x3 => sumK (fun x4 => sumK (fun x5 => g (((((x0 * 2 + x1) * 2 + x2) * 2 + x3) * 2 + x4) * 2 + x5)))))))

lemma total (g : ℕ → ℕ) : (∑ s : Row, g (code s)) = Ts g := by
  rw [sum_row]
  simp only [code, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
  unfold Ts
  simp only [← sumK_fin]

def Tn (g : ℕ → ℕ) (r0 r1 r2 r3 r4 r5 s0 s1 s2 s3 s4 s5 : ℕ) : ℕ :=
  sumK (fun x0 =>
  sumK (fun x1 => bif gV2 r0 r1 s0 s1 x0 x1 then
    sumK (fun x2 => bif gV2 r1 r2 s1 s2 x1 x2 then
      sumK (fun x3 => bif gV2 r2 r3 s2 s3 x2 x3 then
        sumK (fun x4 => bif gV2 r3 r4 s3 s4 x3 x4 then
          sumK (fun x5 => bif gV2 r4 r5 s4 s5 x4 x5 then
            g (((((x0 * 2 + x1) * 2 + x2) * 2 + x3) * 2 + x4) * 2 + x5) else 0) else 0) else 0) else 0) else 0))

lemma bridge (g : ℕ → ℕ) (r s : Row) :
    (∑ t : Row, if Ttrip r s t then g (code t) else 0) = Tn g (r 0).val (r 1).val (r 2).val (r 3).val (r 4).val (r 5).val (s 0).val (s 1).val (s 2).val (s 3).val (s 4).val (s 5).val := by
  rw [sum_row]
  simp only [Ttrip_explicit, code, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
  simp only [ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero]
  unfold Tn
  simp only [Bool.cond_eq_ite, ← sumK_fin]

/-- The code of a pair of rows. -/
def pc (r s : Row) : ℕ := code r * 64 + code s

lemma pc_lt (r s : Row) : pc r s < 4096 := by
  unfold pc; have := code_lt r; have := code_lt s; nlinarith

lemma pc_div (r s : Row) : pc r s / 64 = code r := by
  unfold pc; have := code_lt s; omega

lemma pc_mod (r s : Row) : pc r s % 64 = code s := by
  unfold pc; have := code_lt s; omega

lemma total2 (g : ℕ → ℕ) :
    (∑ r : Row, ∑ s : Row, g (code r * 64 + code s)) = Ts (fun x => Ts (fun y => g (x * 64 + y))) := by
  have h : ∀ r : Row, (∑ s : Row, g (code r * 64 + code s)) = Ts (fun y => g (code r * 64 + y)) :=
    fun r => total (fun y => g (code r * 64 + y))
  simp only [h]
  exact total (fun x => Ts (fun y => g (x * 64 + y)))

-- Equal path-count vectors share an index. Each column stores its
-- entries in fixed-width fields, checked below for each pair of rows.
-- Split the matrix of indices into four-by-four tiles.
def slot (c : ℕ) : ℕ :=
  let r := c / 64
  let s := c % 64
  let tile := (0x8c00e0000c000000000a03c0d0000b0000000009000000000000000000000000d0000b0040000009000000000000000000000000000000000c00000000002000000100000000000000000b280000000900000000000000000000000000000000000180000000001c0000000000000000028000000000000000000001000000000000000a000000000c0000000100000000010000000028000000002800000009 >>> (5*(r / 4 * 16 + s / 4))) % 32
  (0xa90809080000000800070007000000070000000000000007000600060000000600000000000000060005000500000005000000000000000500020002000000020000000000000002000000000000020000000000130010000000004011001000000000101100100000000000110010000000000000020000000020000000000000200000000000000000000000000000 >>> (4*(tile * 16 + r % 4 * 4 + s % 4))) % 16

def getColumn (a b c : ℕ) : ℕ := (a >>> (b * slot c)) % 2 ^ b

def tab0 := getColumn 0x7fe 1
def t0 (r s : Row) := tab0 (pc r s)

def tab1 := getColumn 0x1f58d2240 3
def t1 (r s : Row) := tab1 (pc r s)

def tab2 := getColumn 0x72af5186110400 5
def t2 (r s : Row) := tab2 (pc r s)

def tab3 := getColumn 0x151c2328282020204000 7
def t3 (r s : Row) := tab3 (pc r s)

def tab4 := getColumn 0xd27e46230f050102010000 8
def t4 (r s : Row) := tab4 (pc r s)

def tab5 := getColumn 0x739f87e1c0540c02008040000 9
def t5 (r s : Row) := tab5 (pc r s)

def tab6 := getColumn 0x39c738d21501c01c010080100000 10
def t6 (r s : Row) := tab6 (pc r s)

def tab7 := getColumn 0x1ad18c14a0f00900400200200400000 11
def t7 (r s : Row) := tab7 (pc r s)

def tab8 := getColumn 0xbbb5071ef0a502d009001002001000000 12
def t8 (r s : Row) := tab8 (pc r s)


def allowed (c : ℕ) : Bool := QB (c / 64 / 32 % 2) (c / 64 / 16 % 2) (c / 64 / 8 % 2) (c / 64 / 4 % 2) (c / 64 / 2 % 2) (c / 64 % 2) (c % 64 / 32 % 2) (c % 64 / 16 % 2) (c % 64 / 8 % 2) (c % 64 / 4 % 2) (c % 64 / 2 % 2) (c % 64 % 2)

def transfer (g : ℕ → ℕ) (c : ℕ) : ℕ :=
  bif allowed c then Tn (fun t => g (c % 64 * 64 + t)) (c / 64 / 32 % 2) (c / 64 / 16 % 2) (c / 64 / 8 % 2) (c / 64 / 4 % 2) (c / 64 / 2 % 2) (c / 64 % 2) (c % 64 / 32 % 2) (c % 64 / 16 % 2) (c % 64 / 8 % 2) (c % 64 / 4 % 2) (c % 64 / 2 % 2) (c % 64 % 2) else 0

def step0 (c : ℕ) : Bool := tab0 c == (bif allowed c then 1 else 0)
def step1 (c : ℕ) : Bool := tab1 c == transfer tab0 c
def step2 (c : ℕ) : Bool := tab2 c == transfer tab1 c
def step3 (c : ℕ) : Bool := tab3 c == transfer tab2 c
def step4 (c : ℕ) : Bool := tab4 c == transfer tab3 c
def step5 (c : ℕ) : Bool := tab5 c == transfer tab4 c
def step6 (c : ℕ) : Bool := tab6 c == transfer tab5 c
def step7 (c : ℕ) : Bool := tab7 c == transfer tab6 c
def step8 (c : ℕ) : Bool := tab8 c == transfer tab7 c

def relB (c : ℕ) : Bool :=
  transfer tab8 c + 14 * tab7 c + 14 * tab4 c + 6 * tab2 c == 6 * tab8 c + 14 * tab6 c + 14 * tab3 c + tab1 c

def rowB (c : ℕ) : Bool := step0 c && step1 c && step2 c && step3 c && step4 c && step5 c && step6 c && step7 c && step8 c && relB c

set_option maxHeartbeats 1200000 in
lemma chunks (j : ℕ) (hj : j < 8) : (List.range' (512*j) 512).all rowB = true := by
  interval_cases j <;> decide +kernel

lemma row_ok (c : ℕ) (hc : c < 4096) : step0 c = true ∧ step1 c = true ∧ step2 c = true ∧ step3 c = true ∧ step4 c = true ∧ step5 c = true ∧ step6 c = true ∧ step7 c = true ∧ step8 c = true ∧ relB c = true := by
  have h := List.all_eq_true.mp (chunks (c / 512) (by omega)) c
    (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  simpa only [rowB, Bool.and_eq_true, and_assoc] using h

lemma W0f (r s : Row) : W 0 r s = t0 r s := by
  rw [W_zero]
  have h := (row_ok (pc r s) (pc_lt r s)).1
  unfold step0 allowed at h
  simp only [pc_div, pc_mod, dig0, dig1, dig2, dig3, dig4, dig5] at h
  rw [Bool.cond_eq_ite] at h
  simp only [Q_iff]
  exact (beq_iff_eq.mp h).symm

lemma transfer_eq {n : ℕ} {g : ℕ → ℕ} (ih : ∀ r s, W n r s = g (pc r s)) (r s : Row) :
    W (n+1) r s = transfer g (pc r s) := by
  rw [W_succ]
  conv_lhs => simp only [ih, pc]
  rw [bridge (fun t => g (code s * 64 + t)) r s]
  unfold transfer allowed
  simp only [Q_iff, pc_div, pc_mod, dig0, dig1, dig2, dig3, dig4, dig5, Bool.cond_eq_ite]

lemma W1f (r s : Row) : W 1 r s = t1 r s :=
  (transfer_eq (g := tab0) W0f r s).trans
    (beq_iff_eq.mp (row_ok (pc r s) (pc_lt r s)).2.1).symm

lemma W2f (r s : Row) : W 2 r s = t2 r s :=
  (transfer_eq (g := tab1) W1f r s).trans
    (beq_iff_eq.mp (row_ok (pc r s) (pc_lt r s)).2.2.1).symm

lemma W3f (r s : Row) : W 3 r s = t3 r s :=
  (transfer_eq (g := tab2) W2f r s).trans
    (beq_iff_eq.mp (row_ok (pc r s) (pc_lt r s)).2.2.2.1).symm

lemma W4f (r s : Row) : W 4 r s = t4 r s :=
  (transfer_eq (g := tab3) W3f r s).trans
    (beq_iff_eq.mp (row_ok (pc r s) (pc_lt r s)).2.2.2.2.1).symm

lemma W5f (r s : Row) : W 5 r s = t5 r s :=
  (transfer_eq (g := tab4) W4f r s).trans
    (beq_iff_eq.mp (row_ok (pc r s) (pc_lt r s)).2.2.2.2.2.1).symm

lemma W6f (r s : Row) : W 6 r s = t6 r s :=
  (transfer_eq (g := tab5) W5f r s).trans
    (beq_iff_eq.mp (row_ok (pc r s) (pc_lt r s)).2.2.2.2.2.2.1).symm

lemma W7f (r s : Row) : W 7 r s = t7 r s :=
  (transfer_eq (g := tab6) W6f r s).trans
    (beq_iff_eq.mp (row_ok (pc r s) (pc_lt r s)).2.2.2.2.2.2.2.1).symm

lemma W8f (r s : Row) : W 8 r s = t8 r s :=
  (transfer_eq (g := tab7) W7f r s).trans
    (beq_iff_eq.mp (row_ok (pc r s) (pc_lt r s)).2.2.2.2.2.2.2.2.1).symm

lemma W_rec (k : ℕ) : ∀ r s : Row, W (k + 9) r s + 14 * W (k + 7) r s + 14 * W (k + 4) r s + 6 * W (k + 2) r s = 6 * W (k + 8) r s + 14 * W (k + 6) r s + 14 * W (k + 3) r s + W (k + 1) r s := by
  induction k with
  | zero =>
    intro r s
    simp only [Nat.zero_add, W1f, W2f, W3f, W4f, W6f, W7f, W8f, t1, t2, t3, t4, t6, t7, t8]
    rw [transfer_eq (n := 8) (g := tab8) W8f]
    exact beq_iff_eq.mp (row_ok (pc r s) (pc_lt r s)).2.2.2.2.2.2.2.2.2
  | succ k ih =>
    intro r s
    rw [W_succ (k + 1), W_succ (k + 2), W_succ (k + 3), W_succ (k + 4), W_succ (k + 6), W_succ (k + 7), W_succ (k + 8), W_succ (k + 9)]
    split_ifs with hq
    · simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      split_ifs
      · exact ih s t
      · simp
    · simp

lemma cnt_rec (k : ℕ) : cnt (k + 10) + 14 * cnt (k + 8) + 14 * cnt (k + 5) + 6 * cnt (k + 3) = 6 * cnt (k + 9) + 14 * cnt (k + 7) + 14 * cnt (k + 4) + cnt (k + 2) := by
  rw [cnt_sum (k+1), cnt_sum (k+2), cnt_sum (k+3), cnt_sum (k+4), cnt_sum (k+6), cnt_sum (k+7), cnt_sum (k+8), cnt_sum (k+9)]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ => ?_))
  exact W_rec k r s

lemma cnt1 : cnt 1 = 72 := by
  rw [cnt_sum]
  simp only [W0f, t0, pc]
  rw [total2 tab0]
  decide +kernel

lemma cnt2 : cnt 2 = 93 := by
  rw [cnt_sum]
  simp only [W1f, t1, pc]
  rw [total2 tab1]
  decide +kernel

lemma cnt3 : cnt 3 = 218 := by
  rw [cnt_sum]
  simp only [W2f, t2, pc]
  rw [total2 tab2]
  decide +kernel

lemma cnt4 : cnt 4 = 471 := by
  rw [cnt_sum]
  simp only [W3f, t3, pc]
  rw [total2 tab3]
  decide +kernel

lemma cnt5 : cnt 5 = 932 := by
  rw [cnt_sum]
  simp only [W4f, t4, pc]
  rw [total2 tab4]
  decide +kernel

lemma cnt6 : cnt 6 = 1725 := by
  rw [cnt_sum]
  simp only [W5f, t5, pc]
  rw [total2 tab5]
  decide +kernel

lemma cnt7 : cnt 7 = 3011 := by
  rw [cnt_sum]
  simp only [W6f, t6, pc]
  rw [total2 tab6]
  decide +kernel

lemma cnt8 : cnt 8 = 5014 := by
  rw [cnt_sum]
  simp only [W7f, t7, pc]
  rw [total2 tab7]
  decide +kernel

lemma cnt9 : cnt 9 = 8016 := by
  rw [cnt_sum]
  simp only [W8f, t8, pc]
  rw [total2 tab8]
  decide +kernel

lemma cnt10 : cnt 10 = 12385 := by
  have h := cnt_rec 0
  simp only [Nat.zero_add] at h
  rw [cnt2, cnt3, cnt4, cnt5, cnt7, cnt8, cnt9] at h
  generalize cnt 10 = x at h ⊢
  omega

lemma a_cast (n : ℕ) : (a n : ℚ) = (cnt n : ℚ) := by
  rw [a_eq]

lemma a_rec (k : ℕ) : (a (k + 10) : ℚ) + 14 * (a (k + 8) : ℚ) + 14 * (a (k + 5) : ℚ) + 6 * (a (k + 3) : ℚ) = 6 * (a (k + 9) : ℚ) + 14 * (a (k + 7) : ℚ) + 14 * (a (k + 4) : ℚ) + (a (k + 2) : ℚ) := by
  simp only [a_cast]
  exact_mod_cast cnt_rec k

lemma a1 : (a 1 : ℚ) = 72 := by
  rw [a_cast, cnt1]
  norm_num

lemma a2 : (a 2 : ℚ) = 93 := by
  rw [a_cast, cnt2]
  norm_num

lemma a3 : (a 3 : ℚ) = 218 := by
  rw [a_cast, cnt3]
  norm_num

lemma a4 : (a 4 : ℚ) = 471 := by
  rw [a_cast, cnt4]
  norm_num

lemma a5 : (a 5 : ℚ) = 932 := by
  rw [a_cast, cnt5]
  norm_num

lemma a6 : (a 6 : ℚ) = 1725 := by
  rw [a_cast, cnt6]
  norm_num

lemma a7 : (a 7 : ℚ) = 3011 := by
  rw [a_cast, cnt7]
  norm_num

lemma a8 : (a 8 : ℚ) = 5014 := by
  rw [a_cast, cnt8]
  norm_num

lemma a9 : (a 9 : ℚ) = 8016 := by
  rw [a_cast, cnt9]
  norm_num

lemma a10 : (a 10 : ℚ) = 12385 := by
  rw [a_cast, cnt10]
  norm_num

/-- The g.f. as stated. -/
theorem gf : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
    ((1 - X) ^ 7 * (1 + X)) =
      X * (72 - 339 * X + 668 * X ^ 2 - 543 * X ^ 3 - 144 * X ^ 4 + 683 * X ^ 5 - 591 * X ^ 6 +
        232 * X ^ 7 - 36 * X ^ 8) := by
  set A := PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) with hA
  have e1 : A * ((1 - X) ^ 7 * (1 + X)) = A - C (6 : ℚ) * (A * X ^ 1) + C (14 : ℚ) * (A * X ^ 2) - C (14 : ℚ) * (A * X ^ 3) + C (14 : ℚ) * (A * X ^ 5) - C (14 : ℚ) * (A * X ^ 6) + C (6 : ℚ) * (A * X ^ 7) - (A * X ^ 8) := by
    simp only [map_ofNat]
    ring
  have e2 : (X * (72 - 339 * X + 668 * X ^ 2 - 543 * X ^ 3 - 144 * X ^ 4 + 683 * X ^ 5 - 591 * X ^ 6 +
        232 * X ^ 7 - 36 * X ^ 8) : ℚ⟦X⟧) = C (72 : ℚ) * X ^ 1 - C (339 : ℚ) * X ^ 2 + C (668 : ℚ) * X ^ 3 - C (543 : ℚ) * X ^ 4 - C (144 : ℚ) * X ^ 5 + C (683 : ℚ) * X ^ 6 - C (591 : ℚ) * X ^ 7 + C (232 : ℚ) * X ^ 8 - C (36 : ℚ) * X ^ 9 := by
    simp only [map_ofNat]
    ring
  rw [e1, e2]
  ext n
  simp only [map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', coeff_C, hA,
    coeff_mk]
  rcases Nat.lt_or_ge n 10 with hn | hn
  · interval_cases n <;> norm_num only [a1, a2, a3, a4, a5, a6, a7, a8, a9, if_true, if_false]
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 10 := ⟨n - 10, by omega⟩
    simp (disch := omega) only [if_pos, if_neg, Nat.add_sub_assoc, Nat.reduceSub]
    linear_combination a_rec k

def closed_Q (n : ℕ) : ℚ := if n % 2 = 0 then (11520 + 8028 * n + 5104 * n ^ 2 + 1665 * n ^ 3 + 295 * n ^ 4 + 27 * n ^ 5 + n ^ 6) / 720 else (10800 + 8028 * n + 5104 * n ^ 2 + 1665 * n ^ 3 + 295 * n ^ 4 + 27 * n ^ 5 + n ^ 6) / 720

lemma closed_Q_rec (m : ℕ) (hm : 1 ≤ m) : closed_Q (m + 8) - 6 * closed_Q (m + 7) + 14 * closed_Q (m + 6) - 14 * closed_Q (m + 5) + 14 * closed_Q (m + 3) - 14 * closed_Q (m + 2) + 6 * closed_Q (m + 1) - 1 * closed_Q (m + 0) = 0 := by
  obtain ⟨t, rfl | rfl⟩ : ∃ t, m = 2 * t + 1 ∨ m = 2 * t + 2 := ⟨(m - 1) / 2, by omega⟩
  all_goals
    simp (disch := omega) only [closed_Q, if_pos, if_neg]
    push_cast
    ring

lemma closed_key (n : ℕ) (hn : 2 ≤ n) : (a n : ℚ) = closed_Q n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 10 with h | h
    · interval_cases n <;> simp only [a2, a3, a4, a5, a6, a7, a8, a9,closed_Q] <;> norm_num
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 10 := ⟨n - 10, by omega⟩
      have h := a_rec m
      simp (disch := omega) only [ih] at h
      linear_combination h - closed_Q_rec (m + 2) (by omega)

theorem closed_even : ∀ n : ℕ, 1 < n → n % 2 = 0 → (a n : ℚ) = (11520 + 8028 * n + 5104 * n ^ 2 + 1665 * n ^ 3 + 295 * n ^ 4 + 27 * n ^ 5 + n ^ 6) / 720 := by
  intro n hn hp
  rw [closed_key n (by omega), closed_Q, if_pos (by omega)]

theorem closed_odd : ∀ n : ℕ, 1 < n → n % 2 = 1 → (a n : ℚ) = (10800 + 8028 * n + 5104 * n ^ 2 + 1665 * n ^ 3 + 295 * n ^ 4 + 27 * n ^ 5 + n ^ 6) / 720 := by
  intro n hn hp
  rw [closed_key n (by omega), closed_Q, if_neg (by omega)]

/-- Controls: the entry's data. -/
theorem controls : a 1 = 72 ∧ a 2 = 93 ∧ a 3 = 218 ∧ a 4 = 471 ∧ a 5 = 932 ∧ a 6 = 1725 ∧ a 7 = 3011 ∧ a 8 = 5014 ∧ a 9 = 8016 ∧ a 10 = 12385 ∧ a 11 = 18572 ∧ a 12 = 27141 ∧ a 13 = 38768 ∧ a 14 = 54273 ∧ a 15 = 74621 ∧ a 16 = 100956 := by
  have v11 : (a 11 : ℚ) = 18572 := by
    have h := a_rec 1
    simp only [Nat.reduceAdd] at h
    rw [a3, a4, a5, a6, a8, a9, a10] at h
    linarith
  have v12 : (a 12 : ℚ) = 27141 := by
    have h := a_rec 2
    simp only [Nat.reduceAdd] at h
    rw [a4, a5, a6, a7, a9, a10, v11] at h
    linarith
  have v13 : (a 13 : ℚ) = 38768 := by
    have h := a_rec 3
    simp only [Nat.reduceAdd] at h
    rw [a5, a6, a7, a8, a10, v11, v12] at h
    linarith
  have v14 : (a 14 : ℚ) = 54273 := by
    have h := a_rec 4
    simp only [Nat.reduceAdd] at h
    rw [a6, a7, a8, a9, v11, v12, v13] at h
    linarith
  have v15 : (a 15 : ℚ) = 74621 := by
    have h := a_rec 5
    simp only [Nat.reduceAdd] at h
    rw [a7, a8, a9, a10, v12, v13, v14] at h
    linarith
  have v16 : (a 16 : ℚ) = 100956 := by
    have h := a_rec 6
    simp only [Nat.reduceAdd] at h
    rw [a8, a9, a10, v11, v13, v14, v15] at h
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast a1
  · exact_mod_cast a2
  · exact_mod_cast a3
  · exact_mod_cast a4
  · exact_mod_cast a5
  · exact_mod_cast a6
  · exact_mod_cast a7
  · exact_mod_cast a8
  · exact_mod_cast a9
  · exact_mod_cast a10
  · exact_mod_cast v11
  · exact_mod_cast v12
  · exact_mod_cast v13
  · exact_mod_cast v14
  · exact_mod_cast v15
  · exact_mod_cast v16

end OMA.S_oeis_a206264

open OMA.S_oeis_a206264 in
theorem OMA.solution : type_of% @OMA.S_oeis_a206264.main :=
  ⟨gf, closed_even, closed_odd⟩
