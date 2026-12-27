import OMAStatements.S_oeis_a206336

namespace OMA.S_oeis_a206336

open PowerSeries Finset

/-! ## Rows, the conditions on pairs and triples of rows -/

/-- A row. -/
abbrev Row := Fin 2 → Fin 4

/-- The conditions between two consecutive rows r (above) and s (below). -/
def Qpair (r s : Row) : Prop :=
  (∀ j j' : Fin 2, j'.val = j.val + 1 → (((r j).val : ℤ) * ((s j').val : ℤ) - ((r j').val : ℤ) * ((s j).val : ℤ) ≠ 0))

/-- The conditions on three consecutive rows r, s, t. -/
def Ttrip (r s t : Row) : Prop :=
  (∀ j j' : Fin 2, j'.val = j.val + 1 → (!![((r j).val : ℤ), ((r j').val : ℤ); ((s j).val : ℤ), ((s j').val : ℤ)] * !![((s j).val : ℤ), ((s j').val : ℤ); ((t j).val : ℤ), ((t j').val : ℤ)] =
          !![((s j).val : ℤ), ((s j').val : ℤ); ((t j).val : ℤ), ((t j').val : ℤ)] * !![((r j).val : ℤ), ((r j').val : ℤ); ((s j).val : ℤ), ((s j').val : ℤ)]))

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

lemma sum_cons {m : ℕ} (f : (Fin (m + 1) → Fin 4) → ℕ) :
    ∑ s : Fin (m + 1) → Fin 4, f s = ∑ x : Fin 4, ∑ t : Fin m → Fin 4, f (Fin.cons x t) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Fin.consEquiv fun _ => Fin 4).symm _ _
    (fun s => by simp [Fin.consEquiv, Fin.cons_self_tail])

lemma sum_row (f : Row → ℕ) :
    ∑ s : Row, f s = ∑ x0 : Fin 4, ∑ x1 : Fin 4, f ![x0, x1] := by
  rw [sum_cons]
  refine Finset.sum_congr rfl (fun x0 _ => ?_)
  rw [sum_cons]
  refine Finset.sum_congr rfl (fun x1 _ => ?_)
  rw [Fintype.sum_unique]
  exact congrArg f (by funext j; fin_cases j <;> rfl)

/-! ## The kernel's numeric form -/

/-- Two 2 X 2 integer matrices sharing a row commute iff four entry equations hold. -/
lemma comm_iff (a b c d e f : ℤ) :
    !![a, b; c, d] * !![c, d; e, f] = !![c, d; e, f] * !![a, b; c, d] ↔
      a * c + b * e = c * a + d * c ∧ a * d + b * f = c * b + d * d ∧
        c * c + d * e = e * a + f * c ∧ c * d + d * f = e * b + f * d := by
  rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
  constructor
  · intro h
    have h11 := congrFun (congrFun h 0) 0
    have h12 := congrFun (congrFun h 0) 1
    have h21 := congrFun (congrFun h 1) 0
    have h22 := congrFun (congrFun h 1) 1
    simp at h11 h12 h21 h22
    exact ⟨h11, h12, h21, h22⟩
  · rintro ⟨h11, h12, h21, h22⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h11, h12, h21, h22]

/-- The H2 condition on numbers, as a bit of a mask. -/
def gH2 (a b c d : ℕ) : Bool := Nat.beq (56028045529090772077795964601257853033323769988544797420047835138797599719424 >>> (((a * 4 + b) * 4 + c) * 4 + d) % 2) 1

lemma H2_iff : ∀ a b c d : Fin 4, (((a.val : ℤ) * (d.val : ℤ) - (b.val : ℤ) * (c.val : ℤ) ≠ 0)) ↔ gH2 a.val b.val c.val d.val = true := by
  decide +kernel

/-- The V2 condition on numbers, as a bit of a mask. -/
def gV2 (a b c d e f : ℕ) : Bool := Nat.beq (522194440706576253799692464809753519791871328201338565155470429349869677151929189852091932081322952995741560936475761351691441617451562053741550767023354620283432097681608984933822535408406489510355616629526471134087999051980290973359767949977074588642660143438896823361292765047659414738833296189169629016544823628895999833443075811858743806819556971199659537309354691548439155914064862696420386621394807494231713497289208176978193043833074440767628730396962400327039672092803849001679195736653196240995973255734834733661109362682475741212040344366265439424470765271900894788816359302163573290505291492187440850380702274883438845648024845149520361667280197139790385543506529741308373153109561362709359257907330146991772114624325090156754060730617153401885422914723334006184487367028693527350683055181832436854156765744855993672980056150042145805120935336489726897593871091076270842732069853110523451273222668795772826410050371436175610431062988158917505431792549232089207423179913197639242820191123432120474251198388000700015690472591305635028533886155377210033429806899274924472041086758982219193424755024836459369755502600759993737836011292572976446919395032449986875682551879246512550278431189568425454570814660137175252805419007 >>> (((((a * 4 + b) * 4 + c) * 4 + d) * 4 + e) * 4 + f) % 2) 1

lemma V2_iff : ∀ a b c d e f : Fin 4, ((!![(a.val : ℤ), (b.val : ℤ); (c.val : ℤ), (d.val : ℤ)] * !![(c.val : ℤ), (d.val : ℤ); (e.val : ℤ), (f.val : ℤ)] =
          !![(c.val : ℤ), (d.val : ℤ); (e.val : ℤ), (f.val : ℤ)] * !![(a.val : ℤ), (b.val : ℤ); (c.val : ℤ), (d.val : ℤ)])) ↔ gV2 a.val b.val c.val d.val e.val f.val = true := by
  intro a b c d e f
  rw [comm_iff]
  revert a b c d e f
  decide +kernel

/-- Qpair on the entries of the two rows. -/
def QB (r0 r1 s0 s1 : ℕ) : Bool := gH2 r0 r1 s0 s1

lemma Q_iff (r s : Row) : Qpair r s ↔ QB (r 0).val (r 1).val (s 0).val (s 1).val = true := by
  simp only [QB, ← H2_iff]
  unfold Qpair
  constructor
  · intro h0
    exact h0 0 1 rfl
  · intro k0 j j' hj
    rwa [show j = 0 by omega, show j' = 1 by omega]

lemma Ttrip_explicit (r s t : Row) : Ttrip r s t ↔
    gV2 (r 0).val (r 1).val (s 0).val (s 1).val (t 0).val (t 1).val = true := by
  simp only [← V2_iff]
  unfold Ttrip
  constructor
  · intro h0
    exact h0 0 1 rfl
  · intro k0 j j' hj
    rwa [show j = 0 by omega, show j' = 1 by omega]

/-- The sum of f over 0, ..., 3. -/
def sumK (f : ℕ → ℕ) : ℕ := f 0 + f 1 + f 2 + f 3

lemma sumK_fin (f : ℕ → ℕ) : ∑ x : Fin 4, f x.val = sumK f := by
  rw [Fin.sum_univ_eq_sum_range (fun x => f x) 4]
  simp [Finset.sum_range_succ, sumK]


/-- The code of a row: its entries as base-K digits, r 0 the most significant. -/
def code (r : Row) : ℕ := (r 0).val * 4 + (r 1).val

lemma code_lt (r : Row) : code r < 16 := by
  unfold code; omega

lemma dig0 (r : Row) : code r / 4 % 4 = (r 0).val := by
  unfold code; omega

lemma dig1 (r : Row) : code r % 4 = (r 1).val := by
  unfold code; omega

/-- The sum of g over all row codes. -/
def Ts (g : ℕ → ℕ) : ℕ := sumK (fun x0 => sumK (fun x1 => g (x0 * 4 + x1)))

lemma total (g : ℕ → ℕ) : (∑ s : Row, g (code s)) = Ts g := by
  rw [sum_row]
  simp only [code, Matrix.cons_val_zero, Matrix.cons_val_one]
  unfold Ts
  simp only [← sumK_fin]

def Tn (g : ℕ → ℕ) (r0 r1 s0 s1 : ℕ) : ℕ :=
  sumK (fun x0 =>
  sumK (fun x1 => bif gV2 r0 r1 s0 s1 x0 x1 then
    g (x0 * 4 + x1) else 0))

lemma bridge (g : ℕ → ℕ) (r s : Row) :
    (∑ t : Row, if Ttrip r s t then g (code t) else 0) = Tn g (r 0).val (r 1).val (s 0).val (s 1).val := by
  rw [sum_row]
  simp only [Ttrip_explicit, code, Matrix.cons_val_zero, Matrix.cons_val_one]
  try simp only [ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero]
  unfold Tn
  simp only [Bool.cond_eq_ite, ← sumK_fin]

/-- The code of a pair of rows. -/
def pc (r s : Row) : ℕ := code r * 16 + code s

lemma pc_lt (r s : Row) : pc r s < 256 := by
  unfold pc; have := code_lt r; have := code_lt s; nlinarith

lemma pc_div (r s : Row) : pc r s / 16 = code r := by
  unfold pc; have := code_lt s; omega

lemma pc_mod (r s : Row) : pc r s % 16 = code s := by
  unfold pc; have := code_lt s; omega

lemma total2 (g : ℕ → ℕ) :
    (∑ r : Row, ∑ s : Row, g (code r * 16 + code s)) = Ts (fun x => Ts (fun y => g (x * 16 + y))) := by
  have h : ∀ r : Row, (∑ s : Row, g (code r * 16 + code s)) = Ts (fun y => g (code r * 16 + y)) :=
    fun r => total (fun y => g (code r * 16 + y))
  simp only [h]
  exact total (fun x => Ts (fun y => g (x * 16 + y)))

-- Equal path-count vectors share an index. Each column stores its
-- entries in fixed-width fields, checked below for each pair of rows.
def slot (c : ℕ) : ℕ := (0x1182019210a111010184259171a111011081169411a1110111011101110b11014180119211a111002181019120a111011281109147a11101110111011101c1011481119011a111011181249101a111001281029120a111011101110111011d011181119111a000011181119121a000011181129113a00000000000000000000 >>> (4 * c)) % 16

def getColumn (a b c : ℕ) : ℕ := (a >>> (b * slot c)) % 2 ^ b

def tab0 := getColumn 0x3ffe 1
def t0 (r s : Row) := tab0 (pc r s)

def tab1 := getColumn 0xccc11111111100 4
def t1 (r s : Row) := tab1 (pc r s)

def tab2 := getColumn 0x543ccc11111000 4
def t2 (r s : Row) := tab2 (pc r s)

def tab3 := getColumn 0x96490510330c041000000 6
def t3 (r s : Row) := tab3 (pc r s)

def tab4 := getColumn 0x30c325924144301000000 6
def t4 (r s : Row) := tab4 (pc r s)

def tab5 := getColumn 0x36edda3060c4a902810000000 7
def t5 (r s : Row) := tab5 (pc r s)

def tab6 := getColumn 0x122449b76ed18312810000000 7
def t6 (r s : Row) := tab6 (pc r s)

def tab7 := getColumn 0x28f47a38904824369b41801000000000 9
def t7 (r s : Row) := tab7 (pc r s)

def tab8 := getColumn 0xd86c3651e8f4712090da01000000000 9
def t8 (r s : Row) := tab8 (pc r s)

def tab9 := getColumn 0xf57d5f546c1b06c51d47090010000000000 10
def t9 (r s : Row) := tab9 (pc r s)


def allowed (c : ℕ) : Bool := QB (c / 16 / 4 % 4) (c / 16 % 4) (c % 16 / 4 % 4) (c % 16 % 4)

def transfer (g : ℕ → ℕ) (c : ℕ) : ℕ :=
  bif allowed c then Tn (fun t => g (c % 16 * 16 + t)) (c / 16 / 4 % 4) (c / 16 % 4) (c % 16 / 4 % 4) (c % 16 % 4) else 0

def step0 (c : ℕ) : Bool := tab0 c == (bif allowed c then 1 else 0)
def step1 (c : ℕ) : Bool := tab1 c == transfer tab0 c
def step2 (c : ℕ) : Bool := tab2 c == transfer tab1 c
def step3 (c : ℕ) : Bool := tab3 c == transfer tab2 c
def step4 (c : ℕ) : Bool := tab4 c == transfer tab3 c
def step5 (c : ℕ) : Bool := tab5 c == transfer tab4 c
def step6 (c : ℕ) : Bool := tab6 c == transfer tab5 c
def step7 (c : ℕ) : Bool := tab7 c == transfer tab6 c
def step8 (c : ℕ) : Bool := tab8 c == transfer tab7 c
def step9 (c : ℕ) : Bool := tab9 c == transfer tab8 c

def relB (c : ℕ) : Bool :=
  transfer tab9 c + 3 * tab7 c == tab9 c + 3 * tab8 c

def rowB (c : ℕ) : Bool := step0 c && step1 c && step2 c && step3 c && step4 c && step5 c && step6 c && step7 c && step8 c && step9 c && relB c

lemma chunk0_ok : (List.range' 0 256).all rowB = true := by
  decide +kernel

lemma row_ok (c : ℕ) (hc : c < 256) : step0 c = true ∧ step1 c = true ∧ step2 c = true ∧ step3 c = true ∧ step4 c = true ∧ step5 c = true ∧ step6 c = true ∧ step7 c = true ∧ step8 c = true ∧ step9 c = true ∧ relB c = true := by
  have h := List.all_eq_true.mp chunk0_ok c
    (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  simpa only [rowB, Bool.and_eq_true, and_assoc] using h

lemma W0f (r s : Row) : W 0 r s = t0 r s := by
  rw [W_zero]
  have h := (row_ok (pc r s) (pc_lt r s)).1
  unfold step0 allowed at h
  simp only [pc_div, pc_mod, dig0, dig1] at h
  rw [Bool.cond_eq_ite] at h
  simp only [Q_iff]
  exact (beq_iff_eq.mp h).symm

lemma transfer_eq {n : ℕ} {g : ℕ → ℕ} (ih : ∀ r s, W n r s = g (pc r s)) (r s : Row) :
    W (n+1) r s = transfer g (pc r s) := by
  rw [W_succ]
  conv_lhs => simp only [ih, pc]
  rw [bridge (fun t => g (code s * 16 + t)) r s]
  unfold transfer allowed
  simp only [Q_iff, pc_div, pc_mod, dig0, dig1, Bool.cond_eq_ite]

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

lemma W9f (r s : Row) : W 9 r s = t9 r s :=
  (transfer_eq (g := tab8) W8f r s).trans
    (beq_iff_eq.mp (row_ok (pc r s) (pc_lt r s)).2.2.2.2.2.2.2.2.2.1).symm

lemma W_rec (k : ℕ) : ∀ r s : Row, W (k + 10) r s + 3 * W (k + 7) r s = W (k + 9) r s + 3 * W (k + 8) r s := by
  induction k with
  | zero =>
    intro r s
    simp only [Nat.zero_add, W7f, W8f, W9f, t7, t8, t9]
    rw [transfer_eq (n := 9) (g := tab9) W9f]
    exact beq_iff_eq.mp (row_ok (pc r s) (pc_lt r s)).2.2.2.2.2.2.2.2.2.2
  | succ k ih =>
    intro r s
    rw [W_succ (k + 7), W_succ (k + 8), W_succ (k + 9), W_succ (k + 10)]
    split_ifs with hq
    · simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      split_ifs
      · exact ih s t
      · simp
    · simp

lemma cnt_rec (k : ℕ) : cnt (k + 11) + 3 * cnt (k + 8) = cnt (k + 10) + 3 * cnt (k + 9) := by
  rw [cnt_sum (k+7), cnt_sum (k+8), cnt_sum (k+9), cnt_sum (k+10)]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ => ?_))
  exact W_rec k r s

lemma cnt1 : cnt 1 = 192 := by
  rw [cnt_sum]
  simp only [W0f, t0, pc]
  rw [total2 tab0]
  decide +kernel

lemma cnt2 : cnt 2 = 96 := by
  rw [cnt_sum]
  simp only [W1f, t1, pc]
  rw [total2 tab1]
  decide +kernel

lemma cnt3 : cnt 3 = 455 := by
  rw [cnt_sum]
  simp only [W2f, t2, pc]
  rw [total2 tab2]
  decide +kernel

lemma cnt4 : cnt 4 = 296 := by
  rw [cnt_sum]
  simp only [W3f, t3, pc]
  rw [total2 tab3]
  decide +kernel

lemma cnt5 : cnt 5 = 1376 := by
  rw [cnt_sum]
  simp only [W4f, t4, pc]
  rw [total2 tab4]
  decide +kernel

lemma cnt6 : cnt 6 = 880 := by
  rw [cnt_sum]
  simp only [W5f, t5, pc]
  rw [total2 tab5]
  decide +kernel

lemma cnt7 : cnt 7 = 4111 := by
  rw [cnt_sum]
  simp only [W6f, t6, pc]
  rw [total2 tab6]
  decide +kernel

lemma cnt8 : cnt 8 = 2622 := by
  rw [cnt_sum]
  simp only [W7f, t7, pc]
  rw [total2 tab7]
  decide +kernel

lemma cnt9 : cnt 9 = 12319 := by
  rw [cnt_sum]
  simp only [W8f, t8, pc]
  rw [total2 tab8]
  decide +kernel

lemma cnt10 : cnt 10 = 7854 := by
  rw [cnt_sum]
  simp only [W9f, t9, pc]
  rw [total2 tab9]
  decide +kernel

lemma a_cast (n : ℕ) : (a n : ℚ) = (cnt n : ℚ) := by
  rw [a_eq]

lemma a_rec (k : ℕ) : (a (k + 11) : ℚ) + 3 * (a (k + 8) : ℚ) = (a (k + 10) : ℚ) + 3 * (a (k + 9) : ℚ) := by
  simp only [a_cast]
  exact_mod_cast cnt_rec k

lemma a1 : (a 1 : ℚ) = 192 := by
  rw [a_cast, cnt1]
  norm_num

lemma a2 : (a 2 : ℚ) = 96 := by
  rw [a_cast, cnt2]
  norm_num

lemma a3 : (a 3 : ℚ) = 455 := by
  rw [a_cast, cnt3]
  norm_num

lemma a4 : (a 4 : ℚ) = 296 := by
  rw [a_cast, cnt4]
  norm_num

lemma a5 : (a 5 : ℚ) = 1376 := by
  rw [a_cast, cnt5]
  norm_num

lemma a6 : (a 6 : ℚ) = 880 := by
  rw [a_cast, cnt6]
  norm_num

lemma a7 : (a 7 : ℚ) = 4111 := by
  rw [a_cast, cnt7]
  norm_num

lemma a8 : (a 8 : ℚ) = 2622 := by
  rw [a_cast, cnt8]
  norm_num

lemma a9 : (a 9 : ℚ) = 12319 := by
  rw [a_cast, cnt9]
  norm_num

lemma a10 : (a 10 : ℚ) = 7854 := by
  rw [a_cast, cnt10]
  norm_num

/-- The g.f. as stated. -/
theorem gf : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
    ((1 - X) * (1 - 3 * X ^ 2)) =
      X * (192 - 96 * X - 217 * X ^ 2 + 129 * X ^ 3 + 3 * X ^ 4 - 19 * X ^ 5 - 9 * X ^ 6 - X ^ 7 +
        4 * X ^ 8 + 2 * X ^ 9) := by
  set A := PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) with hA
  have e1 : A * ((1 - X) * (1 - 3 * X ^ 2)) = A - (A * X ^ 1) - C (3 : ℚ) * (A * X ^ 2) + C (3 : ℚ) * (A * X ^ 3) := by
    simp only [map_ofNat]
    ring
  have e2 : (X * (192 - 96 * X - 217 * X ^ 2 + 129 * X ^ 3 + 3 * X ^ 4 - 19 * X ^ 5 - 9 * X ^ 6 - X ^ 7 +
        4 * X ^ 8 + 2 * X ^ 9) : ℚ⟦X⟧) = C (192 : ℚ) * X ^ 1 - C (96 : ℚ) * X ^ 2 - C (217 : ℚ) * X ^ 3 + C (129 : ℚ) * X ^ 4 + C (3 : ℚ) * X ^ 5 - C (19 : ℚ) * X ^ 6 - C (9 : ℚ) * X ^ 7 - X ^ 8 + C (4 : ℚ) * X ^ 9 + C (2 : ℚ) * X ^ 10 := by
    simp only [map_ofNat]
    ring
  rw [e1, e2]
  ext n
  simp only [map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', coeff_X_pow, coeff_C, hA,
    coeff_mk]
  rcases Nat.lt_or_ge n 11 with hn | hn
  · interval_cases n <;> norm_num only [a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, if_true, if_false]
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 11 := ⟨n - 11, by omega⟩
    simp (disch := omega) only [if_pos, if_neg, Nat.add_sub_assoc, Nat.reduceSub]
    linear_combination a_rec k

noncomputable def closed_Q (n : ℕ) : ℝ := if n % 2 = 0 then 872 * 3 ^ ((n - 6) / 2) + 6 else 12313 * 3 ^ ((n - 9) / 2) + 6

lemma closed_Q_rec (m : ℕ) (hm : 8 ≤ m) : closed_Q (m + 3) - 1 * closed_Q (m + 2) - 3 * closed_Q (m + 1) + 3 * closed_Q (m + 0) = 0 := by
  obtain ⟨t, rfl | rfl⟩ : ∃ t, m = 2 * t + 8 ∨ m = 2 * t + 9 := ⟨(m - 8) / 2, by omega⟩
  · simp (disch := omega) only [closed_Q, if_pos, if_neg]
    rw [show (2 * t + 8 + 3 - 9) / 2 = t + 1 by omega, show (2 * t + 8 + 2 - 6) / 2 = t + 2 by omega, show (2 * t + 8 + 1 - 9) / 2 = t + 0 by omega, show (2 * t + 8 + 0 - 6) / 2 = t + 1 by omega]

    ring
  · simp (disch := omega) only [closed_Q, if_pos, if_neg]
    rw [show (2 * t + 9 + 3 - 6) / 2 = t + 3 by omega, show (2 * t + 9 + 2 - 9) / 2 = t + 1 by omega, show (2 * t + 9 + 1 - 6) / 2 = t + 2 by omega, show (2 * t + 9 + 0 - 9) / 2 = t + 0 by omega]

    ring

lemma closed_key (n : ℕ) (hn : 8 ≤ n) : (a n : ℝ) = closed_Q n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 11 with h | h
    · interval_cases n
      · have hk : (a 8 : ℝ) = 2622 := by exact_mod_cast a8
        rw [hk]
        unfold closed_Q
        norm_num
      · have hk : (a 9 : ℝ) = 12319 := by exact_mod_cast a9
        rw [hk]
        unfold closed_Q
        norm_num
      · have hk : (a 10 : ℝ) = 7854 := by exact_mod_cast a10
        rw [hk]
        unfold closed_Q
        norm_num
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 11 := ⟨n - 11, by omega⟩
      have h := a_rec m
      rify at h
      simp (disch := omega) only [ih] at h
      linear_combination h - closed_Q_rec (m + 8) (by omega)

theorem closed_even : ∀ n : ℕ, 7 < n → n % 2 = 0 → (a n : ℝ) =
      872 * (3 : ℝ) ^ (((n : ℝ) - 9) / 2 + 3 / 2) + 6 := by
  intro n hn hp
  rw [closed_key n (by omega), closed_Q, if_pos (by omega)]
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
  rw [show (2 * m - 6) / 2 = m - 3 by omega,
    show (((2 * m : ℕ) : ℝ) - 9) / 2 + 3 / 2 = ((m - 3 : ℕ) : ℝ) by
      rw [Nat.cast_sub (by omega)]; push_cast; ring,
    Real.rpow_natCast]

theorem closed_odd : ∀ n : ℕ, 7 < n → n % 2 = 1 → (a n : ℝ) = 12313 * (3 : ℝ) ^ (((n : ℝ) - 9) / 2) + 6 := by
  intro n hn hp
  rw [closed_key n (by omega), closed_Q, if_neg (by omega)]
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 9 := ⟨(n - 9) / 2, by omega⟩
  rw [show (2 * m + 9 - 9) / 2 = m by omega,
    show (((2 * m + 9 : ℕ) : ℝ) - 9) / 2 = ((m : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast]

end OMA.S_oeis_a206336

open OMA.S_oeis_a206336 in
theorem OMA.solution : type_of% @OMA.S_oeis_a206336.main :=
  ⟨gf, closed_even, closed_odd⟩
