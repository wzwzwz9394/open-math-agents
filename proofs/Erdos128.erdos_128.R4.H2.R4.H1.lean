-- Credit: @longvvy
import OMAReductions.R_Erdos128_erdos_128_R4_H2_R4
/-!
# Internal edges of a cut with a heavy bipartite shore

We extend the matching calculation in Ivan Reznikov,
*Sparse Halves of Graphs Homomorphic to the Clebsch Graph*, Lemma 3.1,
to a bipartite heavy shore A and an arbitrary opposite shore R.

The two-coordinate rounding argument follows @bigdegenenergy (#260573) and
@damred (#344721). R4 supplies the degree sum identity and the independence
bound. Swapping weights 1 and |R| / |A| between the two colour classes gives
the first edge bound. When 5|R| > 2n, one colour class contains enough vertices
with at most |R| / 2 neighbours in R to complete R to a fractional half.
-/

open Finset OMA.R_Erdos128_erdos_128_R4

namespace OMA.HeavyShore

noncomputable section

variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

private def row (u : V) (x : V → ℝ) : ℝ :=
  ∑ v, if G.Adj u v then x v else 0

-- On the diagonal this counts every edge twice.
private def form (x y : V → ℝ) : ℝ :=
  ∑ u, x u * row G u y

private lemma form_symm (x y : V → ℝ) : form G x y = form G y x := by
  simp only [form, row, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => sum_congr rfl fun u _ => ?_
  simp only [G.adj_comm u v, mul_comm (x u)]

private lemma form_add (x y z : V → ℝ) :
    form G (x + y) z = form G x z + form G y z := by
  simp only [form, Pi.add_apply, add_mul, sum_add_distrib]

private lemma expand (x y : V → ℝ) :
    form G (x + y) (x + y) = form G x x + 2 * form G y x + form G y y := by
  rw [form_add, form_symm G x (x + y), form_symm G y (x + y), form_add, form_add,
    form_symm G x y]
  ring

private def partials (x : V → ℝ) : Finset V :=
  univ.filter fun v => 0 < x v ∧ x v < 1

variable [DecidableEq V]

-- Transfer as much mass as possible to the endpoint of smaller weighted degree.
private lemma transfer (x : V → ℝ) (box : ∀ v, 0 ≤ x v ∧ x v ≤ 1)
    {a b : V} (ha : a ∈ partials x) (hb : b ∈ partials x) (hne : a ≠ b)
    (hrow : row G a x ≤ row G b x) :
    ∃ y : V → ℝ, (∀ v, 0 ≤ y v ∧ y v ≤ 1) ∧ (∑ v, y v) = (∑ v, x v) ∧
      form G y y ≤ form G x x ∧ #(partials y) < #(partials x) := by
  let d := min (1 - x a) (x b)
  have hd : 0 ≤ d := le_min (sub_nonneg.mpr (box a).2) (box b).1
  let p : V → ℝ := fun v => (if v = a then d else 0) - (if v = b then d else 0)
  have hpa : (x + p) a = x a + d := by simp [p, hne]
  have hpb : (x + p) b = x b - d := by simp [p, hne.symm, sub_eq_add_neg]
  have hother (v : V) (hva : v ≠ a) (hvb : v ≠ b) : (x + p) v = x v := by
    simp [p, hva, hvb]
  have hlin (z : V → ℝ) : form G p z = d * (row G a z - row G b z) := by
    simp only [form, p, sub_mul, ite_mul, zero_mul, sum_sub_distrib, sum_ite_eq',
      mem_univ, if_true, mul_sub]
  refine ⟨x + p, ?_, ?_, ?_, ?_⟩
  · intro v
    by_cases hva : v = a
    · rw [hva, hpa]
      exact ⟨add_nonneg (box a).1 hd, by linarith [show d ≤ 1 - x a from min_le_left _ _]⟩
    by_cases hvb : v = b
    · rw [hvb, hpb]
      exact ⟨sub_nonneg.mpr (min_le_right _ _), (sub_le_self _ hd).trans (box b).2⟩
    rw [hother v hva hvb]
    exact box v
  · simp [p, sum_add_distrib, sum_sub_distrib]
  · have hneg : row G a p ≤ row G b p := by
      apply sum_le_sum
      intro v _
      apply le_trans (b := (0 : ℝ))
      · split
        · next h =>
          simp [p, h.ne.symm]
          exact ite_nonneg hd le_rfl
        · exact le_rfl
      · split
        · next h =>
          simp [p, h.ne.symm]
          exact ite_nonneg hd le_rfl
        · exact le_rfl
    rw [expand, hlin, hlin]
    linarith only [mul_nonpos_of_nonneg_of_nonpos hd (sub_nonpos.mpr hrow),
      mul_nonpos_of_nonneg_of_nonpos hd (sub_nonpos.mpr hneg)]
  · apply card_lt_card
    have hsub : partials (x + p) ⊆ partials x := by
      intro v hv
      by_cases hva : v = a
      · exact hva.symm ▸ ha
      by_cases hvb : v = b
      · exact hvb.symm ▸ hb
      simpa only [partials, mem_filter, hother v hva hvb] using hv
    refine ⟨hsub, fun h => ?_⟩
    have h1 := (mem_filter.mp (h ha)).2.2
    have h2 := (mem_filter.mp (h hb)).2.1
    rw [hpa] at h1
    rw [hpb] at h2
    rcases (show d = 1 - x a ∨ d = x b from min_choice _ _) with h' | h' <;> linarith

private def block (S : Finset V) (c : ℝ) (v : V) := if v ∈ S then c else 0

private lemma form_block (S T : Finset V) (s t : ℝ) :
    form G (block S s) (block T t) =
      s * t * ((∑ u ∈ S, #(T.filter (G.Adj u)) : ℕ) : ℝ) := by
  have hr (u : V) : row G u (block T t) = (#(T.filter (G.Adj u)) : ℝ) * t := by
    calc
      _ = ∑ v ∈ T, if G.Adj u v then t else 0 := by
        rw [row, ← univ_inter T, ← filter_mem_eq_inter, sum_filter]
        apply sum_congr rfl
        intro v _
        by_cases hv : v ∈ T <;> simp [block, hv]
      _ = _ := by rw [← sum_filter, sum_const, nsmul_eq_mul]
  simp only [form, hr, block, ite_mul, zero_mul, ← sum_filter, filter_mem_eq_inter,
    univ_inter, ← mul_sum, ← sum_mul, Nat.cast_sum]
  ring

private lemma form_one (S : Finset V) :
    form G (block S 1) (block S 1) = 2 * ((G.induce (S : Set V)).edgeSet.ncard : ℝ) := by
  rw [form_block, ← two_mul_induce_edgeSet_ncard G S]
  push_cast
  ring

private def DenseHalves : Prop :=
  ∀ T : Set V, 2 * T.ncard + 1 ≥ Fintype.card V →
    Fintype.card V ^ 2 < 50 * (G.induce T).edgeSet.ncard

-- Once only one coordinate can be fractional, discarding it loses less than one unit.
private lemma drop_last (bad : DenseHalves G) (x : V → ℝ)
    (box : ∀ v, 0 ≤ x v ∧ x v ≤ 1)
    (mass : ((Fintype.card V / 2 : ℕ) : ℝ) ≤ ∑ v, x v) (few : #(partials x) ≤ 1) :
    (Fintype.card V : ℝ) ^ 2 < 25 * form G x x := by
  let S := univ.filter fun v => x v = 1
  have hsum : (∑ v, x v) = (#S : ℝ) + ∑ v ∈ partials x, x v := by
    calc
      _ = ∑ v, ((if x v = 1 then (1 : ℝ) else 0) +
          if 0 < x v ∧ x v < 1 then x v else 0) := by
        refine sum_congr rfl fun v _ => ?_
        rcases (box v).1.eq_or_lt with hz | hp
        · simp [← hz]
        rcases (box v).2.eq_or_lt with ho | hl
        · simp [ho]
        simp [hp, hl, hl.ne]
      _ = _ := by
        rw [sum_add_distrib, ← sum_filter, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
        rfl
  have hrest : ∑ v ∈ partials x, x v < 1 := by
    rcases Nat.eq_zero_or_pos #(partials x) with h | h
    · rw [card_eq_zero.mp h, sum_empty]
      exact zero_lt_one
    obtain ⟨v, hv⟩ := card_eq_one.mp (le_antisymm few h)
    have hv' : v ∈ partials x := by simp [hv]
    rw [hv, sum_singleton]
    exact (mem_filter.mp hv').2.2
  have hcard : Fintype.card V / 2 < #S + 1 := by
    have : ((Fintype.card V / 2 : ℕ) : ℝ) < (#S : ℝ) + 1 := by
      linarith only [hsum, mass, hrest]
    exact_mod_cast this
  have he : (Fintype.card V : ℝ) ^ 2 < 50 * ((G.induce (S : Set V)).edgeSet.ncard : ℝ) := by
    exact_mod_cast bad (S : Set V) (by rw [Set.ncard_coe_finset]; omega)
  have hle (v : V) : 0 ≤ block S 1 v ∧ block S 1 v ≤ x v := by
    by_cases hv : x v = 1
    · simp [block, S, hv]
    simp [block, S, hv, (box v).1]
  have hmono : form G (block S 1) (block S 1) ≤ form G x x := by
    refine sum_le_sum fun u _ => mul_le_mul (hle u).2 ?_ ?_ (box u).1
    · refine sum_le_sum fun v _ => ?_
      split
      · exact (hle v).2
      · exact le_rfl
    · refine sum_nonneg fun v _ => ?_
      split
      · exact (hle v).1
      · exact le_rfl
  rw [form_one] at hmono
  linarith only [he, hmono]

-- The integer threshold suffices even for weights of nonintegral total mass.
private lemma weighted (bad : DenseHalves G) (x : V → ℝ)
    (box : ∀ v, 0 ≤ x v ∧ x v ≤ 1)
    (mass : ((Fintype.card V / 2 : ℕ) : ℝ) ≤ ∑ v, x v) :
    (Fintype.card V : ℝ) ^ 2 < 25 * form G x x := by
  generalize hcount : #(partials x) = m
  induction m using Nat.strong_induction_on generalizing x with
  | h m ih =>
    by_cases few : #(partials x) ≤ 1
    · exact drop_last G bad x box mass few
    obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp (lt_of_not_ge few)
    have step : ∃ y : V → ℝ, (∀ w, 0 ≤ y w ∧ y w ≤ 1) ∧ (∑ w, y w) = (∑ w, x w) ∧
        form G y y ≤ form G x x ∧ #(partials y) < #(partials x) := by
      rcases le_total (row G u x) (row G v x) with h | h
      · exact transfer G x box hu hv huv h
      · exact transfer G x box hv hu huv.symm h
    obtain ⟨y, hy, hsum, hcost, hlt⟩ := step
    have h := ih _ (hlt.trans_eq hcount) y hy (by rwa [hsum]) rfl
    linarith only [h, hcost]

omit [Fintype V] [DecidableEq V] in
private lemma indep_sum {S : Finset V} (hs : G.IsIndepSet (S : Set V)) :
    ∑ u ∈ S, #(S.filter (G.Adj u)) = 0 := by
  apply sum_eq_zero
  intro u hu
  rw [card_eq_zero, filter_eq_empty_iff]
  exact fun v hv h => hs hu hv h.ne h

-- Use all of I and a constant fraction of the independent class J.
private lemma extend (bad : DenseHalves G) {I J : Finset V} (hd : Disjoint I J)
    (hj : G.IsIndepSet (J : Set V)) {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hm : (Fintype.card V : ℝ) / 2 ≤ (#I : ℝ) + c * #J) :
    (Fintype.card V : ℝ) ^ 2 < 50 * (((G.induce (I : Set V)).edgeSet.ncard : ℝ) +
      c * ((∑ u ∈ J, #(I.filter (G.Adj u)) : ℕ) : ℝ)) := by
  have hbox (v : V) : 0 ≤ (block I 1 + block J c) v ∧ (block I 1 + block J c) v ≤ 1 := by
    by_cases hi : v ∈ I
    · simp [block, hi, disjoint_left.mp hd hi]
    by_cases h : v ∈ J <;> simp [block, hi, h, hc, hc']
  have total (S : Finset V) (t : ℝ) : (∑ v, block S t v) = (#S : ℝ) * t := by
    simp [block]
  have mass : ((Fintype.card V / 2 : ℕ) : ℝ) ≤ ∑ v, (block I 1 + block J c) v := by
    have hfloor : 2 * ((Fintype.card V / 2 : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast Nat.mul_div_le (Fintype.card V) 2
    simp only [Pi.add_apply, sum_add_distrib, total, mul_one, mul_comm (#J : ℝ) c]
    linarith only [hfloor, hm]
  have h := weighted G bad _ hbox mass
  rw [expand, form_one, form_block, form_block, indep_sum G hj, Nat.cast_zero] at h
  linarith only [h]

private lemma bipartite_test (bad : DenseHalves G) {I J : Finset V} (hd : Disjoint I J)
    (hi : G.IsIndepSet (I : Set V)) (hj : G.IsIndepSet (J : Set V))
    {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hm : (Fintype.card V : ℝ) / 2 ≤ (#I : ℝ) + c * #J) :
    (Fintype.card V : ℝ) ^ 2 <
      50 * (c * ((G.induce ((I ∪ J : Finset V) : Set V)).edgeSet.ncard : ℝ)) := by
  have hI := two_mul_induce_edgeSet_ncard G I
  rw [indep_sum G hi] at hI
  have hA := two_mul_induce_edgeSet_ncard G (I ∪ J)
  rw [sum_adj_union_indep G hd (fun _ hu _ hv h => hi hu hv h.ne h), indep_sum G hj] at hA
  have hzero : (G.induce (I : Set V)).edgeSet.ncard = 0 := by omega
  have hcross : (∑ u ∈ J, #(I.filter (G.Adj u))) =
      (G.induce ((I ∪ J : Finset V) : Set V)).edgeSet.ncard := by omega
  simpa only [hzero, hcross, Nat.cast_zero, zero_add] using extend G bad hd hj hc hc' hm

-- In the two tests the weights on U and B are swapped. Their masses sum to n.
private lemma heavy (bad : DenseHalves G) {U B : Finset V} (hd : Disjoint U B)
    (hu : G.IsIndepSet (U : Set V)) (hb : G.IsIndepSet (B : Set V))
    (hn : 0 < Fintype.card V) (hsize : Fintype.card V ≤ 2 * #(U ∪ B)) :
    (Fintype.card V : ℝ) ^ 2 * #(U ∪ B) <
      50 * ((G.induce ((U ∪ B : Finset V) : Set V)).edgeSet.ncard : ℝ) *
        ((Fintype.card V : ℝ) - #(U ∪ B)) := by
  let n : ℝ := Fintype.card V
  let a : ℝ := #(U ∪ B)
  let E : ℝ := (G.induce ((U ∪ B : Finset V) : Set V)).edgeSet.ncard
  have ha : 0 < a := Nat.cast_pos.mpr (by omega)
  have hle : a ≤ n := Nat.cast_le.mpr (card_le_univ (U ∪ B))
  have hge : n ≤ 2 * a := by unfold n a; exact_mod_cast hsize
  have hadd : a = (#U : ℝ) + #B := by unfold a; exact_mod_cast card_union_of_disjoint hd
  let c := (n - a) / a
  have hc : 0 ≤ c := div_nonneg (sub_nonneg.mpr hle) ha.le
  have hc' : c ≤ 1 := (div_le_one₀ ha).mpr (by linarith only [hge])
  have hca : c * a = n - a := div_mul_cancel₀ _ ha.ne'
  have he : n ^ 2 < 50 * (c * E) := by
    by_cases h : n / 2 ≤ (#U : ℝ) + c * #B
    · exact bipartite_test G bad hd hu hb hc hc' h
    have h' : n / 2 ≤ (#B : ℝ) + c * #U := by
      have hsum : c * ((#U : ℝ) + #B) = n - a := by rw [← hadd, hca]
      linarith only [h, hadd, hsum]
    unfold E
    rw [union_comm U B]
    exact bipartite_test G bad hd.symm hb hu hc hc' h'
  calc
    _ < 50 * (c * E) * a := mul_lt_mul_of_pos_right he ha
    _ = 50 * E * (c * a) := by ring
    _ = _ := by rw [hca]

-- Vertices seeing more than half of R form an independent set. Its size
-- bound leaves enough vertices of low degree in one of the two colour classes.
private lemma low_class (tf : G.CliqueFree 3) (bad : DenseHalves G)
    {U B R : Finset V} (hu : G.IsIndepSet (U : Set V)) (hb : G.IsIndepSet (B : Set V))
    (hpart : #(U ∪ B) + #R = Fintype.card V) (hr : 2 * Fintype.card V < 5 * #R) :
    ∃ J : Finset V, J ⊆ U ∪ B ∧ G.IsIndepSet (J : Set V) ∧
      Fintype.card V < 2 * (#R + #J) ∧ ∀ v ∈ J, 2 * #(R.filter (G.Adj v)) ≤ #R := by
  let L := (U ∪ B).filter fun v => 2 * #(R.filter (G.Adj v)) ≤ #R
  let H := (U ∪ B) \ L
  have high (v : V) (hv : v ∈ H) : #R < 2 * #(R.filter (G.Adj v)) := by
    obtain ⟨hmem, hnot⟩ := mem_sdiff.mp hv
    exact lt_of_not_ge fun h => hnot (mem_filter.mpr ⟨hmem, h⟩)
  have hind : G.IsIndepSet (H : Set V) := by
    intro u hU v hV _ huv
    have dis : Disjoint (R.filter (G.Adj u)) (R.filter (G.Adj v)) := by
      refine disjoint_left.mpr fun w huw hvw => ?_
      exact not_adj_of_cliqueFree_three tf huv (mem_filter.mp hvw).2 (mem_filter.mp huw).2
    have hle : #(R.filter (G.Adj u)) + #(R.filter (G.Adj v)) ≤ #R := by
      rw [← card_union_of_disjoint dis]
      exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
    have h1 := high u hU
    have h2 := high v hV
    omega
  have hcap := five_mul_indep_lt_two_mul_card G tf bad _ hind
  rw [Set.ncard_coe_finset] at hcap
  have hL : L ⊆ U ∪ B := filter_subset _ _
  have hHL : #H + #L = #(U ∪ B) := card_sdiff_add_card_eq_card hL
  have hsplit : #L ≤ #(L ∩ U) + #(L ∩ B) := by
    have h := card_union_le (L ∩ U) (L ∩ B)
    rwa [← inter_union_distrib_left, inter_eq_left.mpr hL] at h
  suffices ∃ J : Finset V, J ⊆ L ∧ G.IsIndepSet (J : Set V) ∧ #L ≤ 2 * #J by
    obtain ⟨J, hJ, hi, hj⟩ := this
    exact ⟨J, hJ.trans hL, hi, by omega, fun _ hv => (mem_filter.mp (hJ hv)).2⟩
  rcases le_total #(L ∩ U) #(L ∩ B) with h | h
  · refine ⟨L ∩ B, inter_subset_left, ?_, by omega⟩
    exact fun _ hx _ hy hxy => hb (mem_inter.mp hx).2 (mem_inter.mp hy).2 hxy
  · refine ⟨L ∩ U, inter_subset_left, ?_, by omega⟩
    exact fun _ hx _ hy hxy => hu (mem_inter.mp hx).2 (mem_inter.mp hy).2 hxy

-- Fill the deficit of R from an independent class at cost at most |R|/2 per unit.
private lemma light (bad : DenseHalves G) {R J : Finset V} (hd : Disjoint R J)
    (hi : G.IsIndepSet (J : Set V)) (hr : 2 * #R ≤ Fintype.card V)
    (hsize : Fintype.card V < 2 * (#R + #J))
    (hdeg : ∀ v ∈ J, 2 * #(R.filter (G.Adj v)) ≤ #R) :
    2 * (Fintype.card V : ℝ) ^ 2 <
      100 * ((G.induce (R : Set V)).edgeSet.ncard : ℝ) +
        25 * ((Fintype.card V : ℝ) - 2 * #R) * #R := by
  let n : ℝ := Fintype.card V
  let r : ℝ := #R
  let j : ℝ := #J
  have hj : 0 < j := Nat.cast_pos.mpr (by omega)
  have hsmall : 2 * r ≤ n := by unfold r n; exact_mod_cast hr
  have hbig : n < 2 * (r + j) := by unfold n r j; exact_mod_cast hsize
  let c := (n / 2 - r) / j
  have hc : 0 ≤ c := div_nonneg (by linarith only [hsmall]) hj.le
  have hc' : c ≤ 1 := (div_le_one₀ hj).mpr (by linarith only [hbig])
  have hcj : c * j = n / 2 - r := div_mul_cancel₀ _ hj.ne'
  have hm : n / 2 ≤ r + c * j := by linarith only [hcj]
  have he := extend G bad hd hi hc hc' hm
  let X : ℝ := ((∑ v ∈ J, #(R.filter (G.Adj v)) : ℕ) : ℝ)
  have hx : 2 * X ≤ j * r := by
    have h : 2 * ∑ v ∈ J, #(R.filter (G.Adj v)) ≤ #J * #R := by
      rw [mul_sum]
      simpa only [sum_const, smul_eq_mul] using sum_le_sum hdeg
    unfold X j r
    exact_mod_cast h
  have hcost : 2 * (c * X) ≤ (n / 2 - r) * r := by
    rw [← hcj]
    linarith only [mul_le_mul_of_nonneg_left hx hc]
  linarith only [he, hcost]

-- The first bound suffices when 5r ≤ 2n. Above this threshold the slack
-- after combining both bounds factors as (5r - 2n) (10r² - nr - n²).
private lemma combine {n r E F : ℝ} (hn : 0 ≤ n) (hr : 0 ≤ r) (hf : 0 ≤ F)
    (he : n ^ 2 * (n - r) < 50 * E * r)
    (hl : 2 * n < 5 * r → 2 * n ^ 2 < 100 * F + 25 * (n - 2 * r) * r) :
    3 * n ^ 2 < 100 * (E + F) := by
  by_contra! h
  have htotal := mul_le_mul_of_nonneg_right h hr
  have hlarge : 2 * n < 5 * r := by
    by_contra! hsmall
    linarith only [he, htotal, mul_nonneg hf hr,
      mul_le_mul_of_nonneg_left hsmall (sq_nonneg n)]
  have h1 : 0 ≤ 5 * r - 2 * n := sub_nonneg.mpr hlarge.le
  have h2 : 0 ≤ 10 * r ^ 2 - n * r - n ^ 2 := by
    have h3 : 0 ≤ 3 * r - n := by linarith only [hlarge, hr]
    linarith only [mul_nonneg hn h3, mul_nonneg hr h1]
  linarith only [he, htotal, mul_le_mul_of_nonneg_right (hl hlarge).le hr, mul_nonneg h1 h2]

end

end OMA.HeavyShore

open OMA.HeavyShore

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R4_H2_R4.H1 := by
  intro V _ _ G tf bad U B hd hu hb hsize
  classical
  let R := (univ : Finset V) \ (U ∪ B)
  have hpart : #(U ∪ B) + #R = Fintype.card V := by
    rw [add_comm, card_sdiff_add_card_eq_card (subset_univ _), card_univ]
  have hn : 0 < Fintype.card V := by
    have h := five_mul_indep_lt_two_mul_card G tf bad _ hu
    omega
  have he := heavy G bad hd hu hb hn hsize
  have hsum : (#(U ∪ B) : ℝ) + #R = (Fintype.card V : ℝ) := by exact_mod_cast hpart
  rw [show (Fintype.card V : ℝ) - #(U ∪ B) = #R by linarith only [hsum],
    show (#(U ∪ B) : ℝ) = (Fintype.card V : ℝ) - #R by linarith only [hsum]] at he
  have hh : 3 * (Fintype.card V : ℝ) ^ 2 <
      100 * (((G.induce ((U ∪ B : Finset V) : Set V)).edgeSet.ncard : ℝ) +
        ((G.induce (R : Set V)).edgeSet.ncard : ℝ)) := by
    refine combine (by positivity) (by positivity) (by positivity) he ?_
    intro hr
    have hR : 2 * Fintype.card V < 5 * #R := by exact_mod_cast hr
    obtain ⟨J, hsub, hi, hj, hdeg⟩ := low_class G tf bad hu hb hpart hR
    have hdis : Disjoint R J :=
      disjoint_left.mpr fun _ hv hw => (mem_sdiff.mp hv).2 (hsub hw)
    exact light G bad hdis hi (by omega) hj hdeg
  exact_mod_cast hh
