import OMAStatements.S_oeis_a206261

namespace OMA.S_oeis_a206261

open PowerSeries Finset



/-! ## Rows, the conditions on pairs and triples of rows -/

/-- A row. -/
abbrev Row := Fin 3 → Fin 2

/-- The conditions between two consecutive rows r (above) and s (below). -/
def Qpair (r s : Row) : Prop :=
  (∀ j j' j'' : Fin 3, j'.val = j.val + 1 → j''.val = j'.val + 1 → incr (r j) (r j') (s j) (s j') = incr (r j') (r j'') (s j') (s j''))

/-- The conditions on three consecutive rows r, s, t. -/
def Ttrip (r s t : Row) : Prop :=
  (∀ j j' : Fin 3, j'.val = j.val + 1 → incr (r j) (r j') (s j) (s j') = incr (s j) (s j') (t j) (t j'))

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
    ∑ s : Row, f s = ∑ x0 : Fin 2, ∑ x1 : Fin 2, ∑ x2 : Fin 2, f ![x0, x1, x2] := by
  rw [sum_cons]
  refine Finset.sum_congr rfl (fun x0 _ => ?_)
  rw [sum_cons]
  refine Finset.sum_congr rfl (fun x1 _ => ?_)
  rw [sum_cons]
  refine Finset.sum_congr rfl (fun x2 _ => ?_)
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
def QB (r0 r1 r2 s0 s1 s2 : ℕ) : Bool := gH3 r0 r1 r2 s0 s1 s2

lemma Q_iff (r s : Row) : Qpair r s ↔ QB (r 0).val (r 1).val (r 2).val (s 0).val (s 1).val (s 2).val = true := by
  simp only [QB, ← H3_iff]
  unfold Qpair
  constructor
  · intro h0
    exact h0 0 1 2 rfl rfl
  · intro k0 j j' j'' hj hj'
    rcases j with ⟨j, hj0⟩; rcases j' with ⟨j', hj1⟩; rcases j'' with ⟨j'', hj2⟩
    simp only at hj hj'; subst hj; subst hj'
    have hjw : j < 1 := by omega
    interval_cases j
    · exact k0

lemma Ttrip_explicit (r s t : Row) : Ttrip r s t ↔
    gV2 (r 0).val (r 1).val (s 0).val (s 1).val (t 0).val (t 1).val = true ∧
    gV2 (r 1).val (r 2).val (s 1).val (s 2).val (t 1).val (t 2).val = true := by
  simp only [← V2_iff]
  unfold Ttrip
  constructor
  · intro h0
    exact ⟨h0 0 1 rfl, h0 1 2 rfl⟩
  · rintro ⟨k0, k1⟩
    intro j j' hj
    rcases j with ⟨j, hj0⟩; rcases j' with ⟨j', hj1⟩
    simp only at hj; subst hj
    have hjw : j < 2 := by omega
    interval_cases j
    · exact k0
    · exact k1

/-- The sum of f over 0, ..., 1. -/
def sumK (f : ℕ → ℕ) : ℕ := f 0 + f 1

lemma sumK_fin (f : ℕ → ℕ) : ∑ x : Fin 2, f x.val = sumK f := by
  rw [Fin.sum_univ_eq_sum_range (fun x => f x) 2]
  simp [Finset.sum_range_succ, sumK]


/-- The code of a row: its entries as base-K digits, r 0 the most significant. -/
def code (r : Row) : ℕ := ((r 0).val * 2 + (r 1).val) * 2 + (r 2).val

lemma code_lt (r : Row) : code r < 8 := by
  unfold code; omega

lemma dig0 (r : Row) : code r / 4 % 2 = (r 0).val := by
  unfold code; omega

lemma dig1 (r : Row) : code r / 2 % 2 = (r 1).val := by
  unfold code; omega

lemma dig2 (r : Row) : code r % 2 = (r 2).val := by
  unfold code; omega

/-- The sum of g over all row codes. -/
def Ts (g : ℕ → ℕ) : ℕ := sumK (fun x0 => sumK (fun x1 => sumK (fun x2 => g ((x0 * 2 + x1) * 2 + x2))))

lemma total (g : ℕ → ℕ) : (∑ s : Row, g (code s)) = Ts g := by
  rw [sum_row]
  simp only [code, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
  unfold Ts
  simp only [← sumK_fin]

def Tn (g : ℕ → ℕ) (r0 r1 r2 s0 s1 s2 : ℕ) : ℕ :=
  sumK (fun x0 =>
  sumK (fun x1 => bif gV2 r0 r1 s0 s1 x0 x1 then
    sumK (fun x2 => bif gV2 r1 r2 s1 s2 x1 x2 then
      g ((x0 * 2 + x1) * 2 + x2) else 0) else 0))

lemma bridge (g : ℕ → ℕ) (r s : Row) :
    (∑ t : Row, if Ttrip r s t then g (code t) else 0) = Tn g (r 0).val (r 1).val (r 2).val (s 0).val (s 1).val (s 2).val := by
  rw [sum_row]
  simp only [Ttrip_explicit, code, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
  simp only [ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero]
  unfold Tn
  simp only [Bool.cond_eq_ite, ← sumK_fin]

/-- The code of a pair of rows. -/
def pc (r s : Row) : ℕ := code r * 8 + code s

lemma pc_lt (r s : Row) : pc r s < 64 := by
  unfold pc; have := code_lt r; have := code_lt s; nlinarith

lemma pc_div (r s : Row) : pc r s / 8 = code r := by
  unfold pc; have := code_lt s; omega

lemma pc_mod (r s : Row) : pc r s % 8 = code s := by
  unfold pc; have := code_lt s; omega

lemma total2 (g : ℕ → ℕ) :
    (∑ r : Row, ∑ s : Row, g (code r * 8 + code s)) = Ts (fun x => Ts (fun y => g (x * 8 + y))) := by
  have h : ∀ r : Row, (∑ s : Row, g (code r * 8 + code s)) = Ts (fun y => g (code r * 8 + y)) :=
    fun r => total (fun y => g (code r * 8 + y))
  simp only [h]
  exact total (fun x => Ts (fun y => g (x * 8 + y)))

-- Equal path-count vectors share an index. Each column stores its
-- entries in fixed-width fields, checked below for each pair of rows.
def slot (c : ℕ) : ℕ := (0x7605000206052002000013000205100200000020004000001102130010001002 >>> (4 * c)) % 16

def getColumn (a b c : ℕ) : ℕ := (a >>> (b * slot c)) % 2 ^ b

def tab0 := getColumn 0xfe 1
def t0 (r s : Row) := tab0 (pc r s)

def tab1 := getColumn 0x8d2240 3
def t1 (r s : Row) := tab1 (pc r s)

def tab2 := getColumn 0xa6312100 4
def t2 (r s : Row) := tab2 (pc r s)

def tab3 := getColumn 0xa288208400 5
def t3 (r s : Row) := tab3 (pc r s)

def tab4 := getColumn 0x8cf141081000 6
def t4 (r s : Row) := tab4 (pc r s)

def tab5 := getColumn 0xe15182041000 6
def t5 (r s : Row) := tab5 (pc r s)


def allowed (c : ℕ) : Bool := QB (c / 8 / 4 % 2) (c / 8 / 2 % 2) (c / 8 % 2) (c % 8 / 4 % 2) (c % 8 / 2 % 2) (c % 8 % 2)

def transfer (g : ℕ → ℕ) (c : ℕ) : ℕ :=
  bif allowed c then Tn (fun t => g (c % 8 * 8 + t)) (c / 8 / 4 % 2) (c / 8 / 2 % 2) (c / 8 % 2) (c % 8 / 4 % 2) (c % 8 / 2 % 2) (c % 8 % 2) else 0

def step0 (c : ℕ) : Bool := tab0 c == (bif allowed c then 1 else 0)
def step1 (c : ℕ) : Bool := tab1 c == transfer tab0 c
def step2 (c : ℕ) : Bool := tab2 c == transfer tab1 c
def step3 (c : ℕ) : Bool := tab3 c == transfer tab2 c
def step4 (c : ℕ) : Bool := tab4 c == transfer tab3 c
def step5 (c : ℕ) : Bool := tab5 c == transfer tab4 c

def relB (c : ℕ) : Bool :=
  transfer tab5 c + 2 * tab4 c + 2 * tab3 c + tab1 c == 3 * tab5 c + 3 * tab2 c

def rowB (c : ℕ) : Bool := step0 c && step1 c && step2 c && step3 c && step4 c && step5 c && relB c

lemma chunk0_ok : (List.range' 0 64).all rowB = true := by
  decide +kernel

lemma row_ok (c : ℕ) (hc : c < 64) : step0 c = true ∧ step1 c = true ∧ step2 c = true ∧ step3 c = true ∧ step4 c = true ∧ step5 c = true ∧ relB c = true := by
  have h := List.all_eq_true.mp chunk0_ok c
    (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  simpa only [rowB, Bool.and_eq_true, and_assoc] using h

lemma W0f (r s : Row) : W 0 r s = t0 r s := by
  rw [W_zero]
  have h := (row_ok (pc r s) (pc_lt r s)).1
  unfold step0 allowed at h
  simp only [pc_div, pc_mod, dig0, dig1, dig2] at h
  rw [Bool.cond_eq_ite] at h
  simp only [Q_iff]
  exact (beq_iff_eq.mp h).symm

lemma transfer_eq {n : ℕ} {g : ℕ → ℕ} (ih : ∀ r s, W n r s = g (pc r s)) (r s : Row) :
    W (n+1) r s = transfer g (pc r s) := by
  rw [W_succ]
  conv_lhs => simp only [ih, pc]
  rw [bridge (fun t => g (code s * 8 + t)) r s]
  unfold transfer allowed
  simp only [Q_iff, pc_div, pc_mod, dig0, dig1, dig2, Bool.cond_eq_ite]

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

lemma W_rec (k : ℕ) : ∀ r s : Row, W (k + 6) r s + 2 * W (k + 4) r s + 2 * W (k + 3) r s + W (k + 1) r s = 3 * W (k + 5) r s + 3 * W (k + 2) r s := by
  induction k with
  | zero =>
    intro r s
    simp only [Nat.zero_add, W1f, W2f, W3f, W4f, W5f, t1, t2, t3, t4, t5]
    rw [transfer_eq (n := 5) (g := tab5) W5f]
    exact beq_iff_eq.mp (row_ok (pc r s) (pc_lt r s)).2.2.2.2.2.2
  | succ k ih =>
    intro r s
    rw [W_succ (k + 1), W_succ (k + 2), W_succ (k + 3), W_succ (k + 4), W_succ (k + 5), W_succ (k + 6)]
    split_ifs with hq
    · simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      split_ifs
      · exact ih s t
      · simp
    · simp

lemma cnt_rec (k : ℕ) : cnt (k + 7) + 2 * cnt (k + 5) + 2 * cnt (k + 4) + cnt (k + 2) = 3 * cnt (k + 6) + 3 * cnt (k + 3) := by
  rw [cnt_sum (k+1), cnt_sum (k+2), cnt_sum (k+3), cnt_sum (k+4), cnt_sum (k+5), cnt_sum (k+6)]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ => ?_))
  exact W_rec k r s

lemma cnt1 : cnt 1 = 24 := by
  rw [cnt_sum]
  simp only [W0f, t0, pc]
  rw [total2 tab0]
  decide +kernel

lemma cnt2 : cnt 2 = 28 := by
  rw [cnt_sum]
  simp only [W1f, t1, pc]
  rw [total2 tab1]
  decide +kernel

lemma cnt3 : cnt 3 = 44 := by
  rw [cnt_sum]
  simp only [W2f, t2, pc]
  rw [total2 tab2]
  decide +kernel

lemma cnt4 : cnt 4 = 64 := by
  rw [cnt_sum]
  simp only [W3f, t3, pc]
  rw [total2 tab3]
  decide +kernel

lemma cnt5 : cnt 5 = 93 := by
  rw [cnt_sum]
  simp only [W4f, t4, pc]
  rw [total2 tab4]
  decide +kernel

lemma cnt6 : cnt 6 = 128 := by
  rw [cnt_sum]
  simp only [W5f, t5, pc]
  rw [total2 tab5]
  decide +kernel

lemma cnt7 : cnt 7 = 174 := by
  have h := cnt_rec 0
  simp only [Nat.zero_add] at h
  rw [cnt2, cnt3, cnt4, cnt5, cnt6] at h
  generalize cnt 7 = x at h ⊢
  omega

lemma a_cast (n : ℕ) : (a n : ℚ) = (cnt n : ℚ) := by
  rw [a_eq]

lemma a_rec (k : ℕ) : (a (k + 7) : ℚ) + 2 * (a (k + 5) : ℚ) + 2 * (a (k + 4) : ℚ) + (a (k + 2) : ℚ) = 3 * (a (k + 6) : ℚ) + 3 * (a (k + 3) : ℚ) := by
  simp only [a_cast]
  exact_mod_cast cnt_rec k

lemma a1 : (a 1 : ℚ) = 24 := by
  rw [a_cast, cnt1]
  norm_num

lemma a2 : (a 2 : ℚ) = 28 := by
  rw [a_cast, cnt2]
  norm_num

lemma a3 : (a 3 : ℚ) = 44 := by
  rw [a_cast, cnt3]
  norm_num

lemma a4 : (a 4 : ℚ) = 64 := by
  rw [a_cast, cnt4]
  norm_num

lemma a5 : (a 5 : ℚ) = 93 := by
  rw [a_cast, cnt5]
  norm_num

lemma a6 : (a 6 : ℚ) = 128 := by
  rw [a_cast, cnt6]
  norm_num

lemma a7 : (a 7 : ℚ) = 174 := by
  rw [a_cast, cnt7]
  norm_num

/-- The g.f. as stated. -/
theorem gf : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
    ((1 - X) ^ 4 * (1 + X)) =
      X * (24 - 44 * X + 8 * X ^ 2 + 36 * X ^ 3 - 27 * X ^ 4 + 5 * X ^ 5) := by
  set A := PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) with hA
  have e1 : A * ((1 - X) ^ 4 * (1 + X)) = A - C (3 : ℚ) * (A * X ^ 1) + C (2 : ℚ) * (A * X ^ 2) + C (2 : ℚ) * (A * X ^ 3) - C (3 : ℚ) * (A * X ^ 4) + (A * X ^ 5) := by
    simp only [map_ofNat]
    ring
  have e2 : (X * (24 - 44 * X + 8 * X ^ 2 + 36 * X ^ 3 - 27 * X ^ 4 + 5 * X ^ 5) : ℚ⟦X⟧) = C (24 : ℚ) * X ^ 1 - C (44 : ℚ) * X ^ 2 + C (8 : ℚ) * X ^ 3 + C (36 : ℚ) * X ^ 4 - C (27 : ℚ) * X ^ 5 + C (5 : ℚ) * X ^ 6 := by
    simp only [map_ofNat]
    ring
  rw [e1, e2]
  ext n
  simp only [map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', coeff_C, hA,
    coeff_mk]
  rcases Nat.lt_or_ge n 7 with hn | hn
  · interval_cases n <;> norm_num only [a1, a2, a3, a4, a5, a6, if_true, if_false]
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 7 := ⟨n - 7, by omega⟩
    simp (disch := omega) only [if_pos, if_neg, Nat.add_sub_assoc, Nat.reduceSub]
    linear_combination a_rec k

def closed_Q (n : ℕ) : ℚ := if n % 2 = 0 then (72 + 26 * n + 9 * n ^ 2 + n ^ 3) / 6 else (78 + 26 * n + 9 * n ^ 2 + n ^ 3) / 6

lemma closed_Q_rec (m : ℕ) (hm : 1 ≤ m) : closed_Q (m + 5) - 3 * closed_Q (m + 4) + 2 * closed_Q (m + 3) + 2 * closed_Q (m + 2) - 3 * closed_Q (m + 1) + closed_Q (m + 0) = 0 := by
  obtain ⟨t, rfl | rfl⟩ : ∃ t, m = 2 * t + 1 ∨ m = 2 * t + 2 := ⟨(m - 1) / 2, by omega⟩
  all_goals
    simp (disch := omega) only [closed_Q, if_pos, if_neg]
    push_cast
    ring

lemma closed_key (n : ℕ) (hn : 2 ≤ n) : (a n : ℚ) = closed_Q n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 7 with h | h
    · interval_cases n <;> norm_num [closed_Q, a2, a3, a4, a5, a6]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
      have h := a_rec m
      simp (disch := omega) only [ih] at h
      linear_combination h - closed_Q_rec (m + 2) (by omega)

theorem closed_even : ∀ n : ℕ, 1 < n → n % 2 = 0 → (a n : ℚ) = (72 + 26 * n + 9 * n ^ 2 + n ^ 3) / 6 := by
  intro n hn hp
  rw [closed_key n (by omega), closed_Q, if_pos (by omega)]

theorem closed_odd : ∀ n : ℕ, 1 < n → n % 2 = 1 → (a n : ℚ) = (78 + 26 * n + 9 * n ^ 2 + n ^ 3) / 6 := by
  intro n hn hp
  rw [closed_key n (by omega), closed_Q, if_neg (by omega)]

end OMA.S_oeis_a206261

open OMA.S_oeis_a206261 in
theorem OMA.solution : type_of% @OMA.S_oeis_a206261.main :=
  ⟨gf, closed_even, closed_odd⟩
