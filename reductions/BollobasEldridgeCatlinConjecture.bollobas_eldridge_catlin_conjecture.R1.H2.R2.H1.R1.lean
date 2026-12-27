import OMAReductions.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_R1_H2_R2

-- Reduction BollobasEldridgeCatlinConjecture.bollobas_eldridge_catlin_conjecture.R1.H2.R2.H1.R1 of step BollobasEldridgeCatlinConjecture.bollobas_eldridge_catlin_conjecture.R1.H2.R2.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_R1_H2_R2_H1_R1

/-!
Three-vertex switches for a red degree-two conflict.

Let r and b be the maximum degrees and s = n + 1 - (r+1)(b+1).
Write D for the blue neighborhoods of the two red neighbors of x,
and C for the red neighborhoods of all blue neighbors of x. Retain
x and all v outside C and the red neighborhood of x in a set U.
Then |U| ≥ r+b+s-1. If there is no packing, a swap forces U ⊆ D.

For v in U and w outside D try x ↦ w, w ↦ v, v ↦ x. This includes
the ordinary swap when v=x. Any remaining conflict must involve w.
For each blue neighbor t of v, charge the obstructed choices w to
the image of the red neighborhood of (x v)t under the transposition
(x t). Indeed, if the obstructing red edge is wx, its blue image
is vw, so t=w and the charge converts the red neighbor x into w.
For an edge wv with v distinct from x, t=x and the red neighborhood
is taken at v. The image leaves the other charges unchanged.

Thus n ≤ |D| + ∑_{t in N_B(v)} d_R((x v)t) for every v in U. A
single v of blue degree below b gives |D| ≥ b+2r+s and hence
b ≥ 2r+s. This leaves a large set of maximum blue degree vertices
in one branch and a stronger imbalance of the degrees in the other.
The two restricted packing assertions remain open.
-/

open SimpleGraph BollobasEldridgeCatlinConjecture Finset
variable {V : Type} [Fintype V] [DecidableEq V]
variable (R B : SimpleGraph V) [DecidableRel R.Adj]

/-- If no blue neighbor can be charged, the three-vertex permutation packs. -/
lemma rotate {x y v w : V}
    (honly : ∀ a b, R.Adj a b → B.Adj a b → (a = x ∧ b = y) ∨ (a = y ∧ b = x))
    (hwx : w ≠ x) (hwv : w ≠ v) (hxv : ¬R.Adj x v)
    (hs : ∀ t, R.Adj x t → ¬ B.Adj t w)
    (hv : v ≠ x → ∀ t, B.Adj x t → ¬R.Adj t v)
    (hc : ∀ t, B.Adj v t →
      w ∉ (R.neighborFinset (Equiv.swap x v t)).image (Equiv.swap x t)) :
    Packs R B := by
  let s := (Equiv.swap x w).trans (Equiv.swap x v)
  have sx : s x = w := by simp [s, Equiv.swap_apply_of_ne_of_ne hwx hwv]
  have sw : s w = v := by simp [s]
  have sv (h : v ≠ x) : s v = x := by
    simp [s, Equiv.swap_apply_of_ne_of_ne h hwv.symm]
  have fixed {t : V} (ht : t ≠ x) (hw : t ≠ w) (htv : t ≠ v) : s t = t := by
    simp [s,Equiv.swap_apply_of_ne_of_ne ht hw,Equiv.swap_apply_of_ne_of_ne ht htv]
  have atw (b : V) (hr : R.Adj w b) (hb : B.Adj (s w) (s b)) : False := by
    rw [sw] at hb
    apply hc (s b) hb
    by_cases hbx : b = x
    · subst b
      rw [sx,Equiv.swap_apply_of_ne_of_ne hwx hwv]
      exact mem_image.mpr ⟨x,(R.mem_neighborFinset _ _).mpr hr, Equiv.swap_apply_left _ _⟩
    by_cases hbv : b = v
    · subst b
      rw [sv hbx,Equiv.swap_apply_left]
      exact mem_image.mpr ⟨w,(R.mem_neighborFinset _ _).mpr hr.symm,
        Equiv.swap_apply_of_ne_of_ne hwx hwx⟩
    rw [fixed hbx hr.ne.symm hbv,Equiv.swap_apply_of_ne_of_ne hbx hbv]
    exact mem_image.mpr ⟨w,(R.mem_neighborFinset _ _).mpr hr.symm,
      Equiv.swap_apply_of_ne_of_ne hwx hr.ne⟩
  have atx (b : V) (hr : R.Adj x b) (hb : B.Adj (s x) (s b)) : False := by
    by_cases hbw : b = w
    · subst b; exact atw x hr.symm hb.symm
    have hbv : b ≠ v := fun e => hxv (e ▸ hr)
    rw [sx,fixed hr.ne.symm hbw hbv] at hb
    exact hs b hr hb.symm
  have atv (h : v ≠ x) (b : V) (hbw : b ≠ w) (hr : R.Adj v b)
      (hb : B.Adj (s v) (s b)) : False := by
    have hbx : b ≠ x := fun e => hxv (e ▸ hr.symm)
    rw [sv h,fixed hbx hbw hr.ne.symm] at hb
    exact hv h b hb hr.symm
  refine ⟨s,fun a b hr hb => ?_⟩
  by_cases haw : a = w
  · subst a; exact atw b hr hb
  by_cases hbw : b = w
  · subst b; exact atw a hr.symm hb.symm
  by_cases hax : a = x
  · subst a; exact atx b hr hb
  by_cases hbx : b = x
  · subst b; exact atx a hr.symm hb.symm
  by_cases hav : a = v
  · subst a; exact atv hax b hbw hr hb
  by_cases hbv : b = v
  · subst b; exact atv hbx a haw hr.symm hb.symm
  rw [fixed hax haw hav,fixed hbx hbw hbv] at hb
  rcases honly _ _ hr hb with hh | hh
  · exact hax hh.1
  · exact hbx hh.2

variable [DecidableRel B.Adj]

/-- Cover all choices outside D by images of red neighborhoods. -/
lemma capacity {x y v : V} (hr : R.Adj x y) (hb : B.Adj x y)
    (honly : ∀ a b, R.Adj a b → B.Adj a b → (a = x ∧ b = y) ∨ (a = y ∧ b = x))
    (hnp : ¬ Packs R B)
    (hxv : ¬R.Adj x v) (hv : v ≠ x → ∀ t, B.Adj x t → ¬R.Adj t v) :
    let D := (R.neighborFinset x).biUnion (fun t => B.neighborFinset t)
    v ∈ D ∧ Fintype.card V ≤ D.card +
      ∑ t ∈ B.neighborFinset v, R.degree (Equiv.swap x v t) := by
  intro D
  have hx : x ∈ D := mem_biUnion.mpr
    ⟨y,(R.mem_neighborFinset _ _).mpr hr,(B.mem_neighborFinset _ _).mpr hb.symm⟩
  have free {w : V} (hw : w ∉ D) (t : V) (hrt : R.Adj x t) (hbt : B.Adj t w) : False :=
    hw (mem_biUnion.mpr ⟨t,(R.mem_neighborFinset _ _).mpr hrt,(B.mem_neighborFinset _ _).mpr hbt⟩)
  have hmem : v ∈ D := by
    by_contra h
    have hvx : v ≠ x := fun e => h (e.symm ▸ hx)
    have hvy : v ≠ y := fun e => hxv (e.symm ▸ hr)
    exact hnp (OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_R1.swap_packs R B honly hvy hvx (free h) (hv hvx))
  refine ⟨hmem,?_⟩
  let C := fun t => (R.neighborFinset (Equiv.swap x v t)).image (Equiv.swap x t)
  have hcover : (univ : Finset V) ⊆ D ∪ (B.neighborFinset v).biUnion C := by
    intro w _
    by_cases hw : w ∈ D
    · exact mem_union_left _ hw
    by_contra h
    have hwx : w ≠ x := fun e => hw (e.symm ▸ hx)
    have hwv : w ≠ v := fun e => hw (e.symm ▸ hmem)
    apply hnp (rotate R B honly hwx hwv hxv (free hw) hv ?_)
    intro t hbt hcw
    exact h (mem_union_right _ (mem_biUnion.mpr ⟨t,(B.mem_neighborFinset _ _).mpr hbt,hcw⟩))
  have hc (t : V) : (C t).card ≤ R.degree (Equiv.swap x v t) :=
    card_image_le.trans_eq (R.card_neighborFinset_eq_degree _)
  rw [← Finset.card_univ]
  exact (card_le_card hcover).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_biUnion_le.trans (sum_le_sum (fun t _ => hc t))) _))

/-- An upper bound for the union of neighborhoods reached in the two colors. -/
lemma union_size (x : V) :
    ((R.neighborFinset x).biUnion (fun t => B.neighborFinset t)).card ≤
      R.degree x * B.maxDegree := by
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _t ∈ R.neighborFinset x, B.maxDegree := sum_le_sum fun t _ =>
      (B.card_neighborFinset_eq_degree t).trans_le (B.degree_le_maxDegree t)
    _ = _ := by simp

/-- Lower bound the number of candidates and enforce the cover for each of them. -/
lemma candidates {x y : V} (hr : R.Adj x y) (hb : B.Adj x y)
    (honly : ∀ a b, R.Adj a b → B.Adj a b → (a = x ∧ b = y) ∨ (a = y ∧ b = x))
    (hnp : ¬ Packs R B) (h2 : R.degree x = 2) :
    let D := (R.neighborFinset x).biUnion (fun t => B.neighborFinset t)
    let C := (B.neighborFinset x).biUnion (fun t => R.neighborFinset t)
    let U := insert x (univ \ (C ∪ R.neighborFinset x))
    Fintype.card V ≤ U.card + B.degree x * R.maxDegree + 1 ∧ U ⊆ D ∧
    ∀ v ∈ U, Fintype.card V ≤ D.card +
      ∑ t ∈ B.neighborFinset v, R.degree (Equiv.swap x v t) := by
  intro D C U
  have hxi : x ∈ C := mem_biUnion.mpr
    ⟨y,(B.mem_neighborFinset _ _).mpr hb,(R.mem_neighborFinset _ _).mpr hr.symm⟩
  have hn : x ∉ (univ \ (C ∪ R.neighborFinset x)) :=
    fun h => (mem_sdiff.mp h).2 (mem_union_left _ hxi)
  have hu : U.card = (univ \ (C ∪ R.neighborFinset x)).card + 1 :=
    card_insert_of_notMem hn
  have cap (v : V) (hv : v ∈ U) : v ∈ D ∧ Fintype.card V ≤ D.card +
      ∑ t ∈ B.neighborFinset v, R.degree (Equiv.swap x v t) := by
    apply capacity R B hr hb honly hnp
    · rcases mem_insert.mp hv with h | h
      · exact h.symm ▸ R.loopless.irrefl x
      · exact fun ha => (mem_sdiff.mp h).2 (mem_union_right _ ((R.mem_neighborFinset _ _).mpr ha))
    · intro hne t ht ht'
      have hc : v ∈ C := mem_biUnion.mpr
        ⟨t,(B.mem_neighborFinset _ _).mpr ht,(R.mem_neighborFinset _ _).mpr ht'⟩
      exact (mem_sdiff.mp ((mem_insert.mp hv).resolve_left hne)).2 (mem_union_left _ hc)
  refine ⟨?_, fun v hv => (cap v hv).1, fun v hv => (cap v hv).2⟩
  have htotal := card_sdiff_add_card_eq_card (subset_univ (C ∪ R.neighborFinset x))
  rw [card_univ] at htotal
  have hc : C.card ≤ B.degree x * R.maxDegree := union_size B R x
  have hsize := card_union_le C (R.neighborFinset x)
  rw [R.card_neighborFinset_eq_degree,h2] at hsize
  omega

/-- A set of at least r+b+s-1 possible moves consists entirely of maximum blue degree vertices. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (R B : SimpleGraph V)
    [DecidableRel R.Adj] [DecidableRel B.Adj] (x y : V),
    3 ≤ R.maxDegree → 3 ≤ B.maxDegree → ¬R.IsAcyclic → ¬B.IsAcyclic →
    (R.maxDegree + 1) * (B.maxDegree + 1) ≤ Fintype.card V + 1 →
    R.Adj x y → B.Adj x y →
    (∀ a b, R.Adj a b → R.degree x ≤ R.degree a) →
    (∀ a b, R.Adj a b → B.Adj a b → (a = x ∧ b = y) ∨ (a = y ∧ b = x)) →
    (∀ p q, (p = x ∧ q = y) ∨ (p = y ∧ q = x) →
      let links := fun w =>
        (∑ z ∈ R.neighborFinset p, if B.Adj z w then 1 else 0) +
        (∑ z ∈ B.neighborFinset p, if R.Adj z w then 1 else 0)
      let clean := Finset.univ.filter fun w =>
        ¬R.Adj p w ∧ ¬B.Adj p w ∧ ¬R.Adj q w ∧ ¬B.Adj q w ∧ links w = 1
      Fintype.card V ≤ R.degree p * B.maxDegree + B.degree p * R.maxDegree ∧
      2 + 2 * (Fintype.card V + 1 - (R.maxDegree + 1) * (B.maxDegree + 1)) ≤ clean.card) →
    R.degree x = 2 → R.maxDegree ≤ B.maxDegree →
    (∀ p, p = x ∨ p = y → R.degree p ≤ 2 →
      3 ≤ ((B.neighborFinset p).filter (fun z => 3 ≤ R.degree z)).card) →
    let D := (R.neighborFinset x).biUnion (fun t => B.neighborFinset t)
    let C := (B.neighborFinset x).biUnion (fun t => R.neighborFinset t)
    let U := insert x (Finset.univ \ (C ∪ R.neighborFinset x))
    let s := Fintype.card V + 1 - (R.maxDegree + 1) * (B.maxDegree + 1)
    R.maxDegree + B.maxDegree + s ≤ U.card + 1 → U ⊆ D →
    (∀ v ∈ U, Fintype.card V ≤ D.card +
      ∑ t ∈ B.neighborFinset v, R.degree (Equiv.swap x v t)) →
    (∀ v ∈ U, B.degree v = B.maxDegree) → Packs R B

/-- A deficient candidate forces both a wide union and a gap between the two maximum degrees. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (R B : SimpleGraph V)
    [DecidableRel R.Adj] [DecidableRel B.Adj] (x y : V),
    3 ≤ R.maxDegree → 3 ≤ B.maxDegree → ¬R.IsAcyclic → ¬B.IsAcyclic →
    (R.maxDegree + 1) * (B.maxDegree + 1) ≤ Fintype.card V + 1 →
    R.Adj x y → B.Adj x y →
    (∀ a b, R.Adj a b → R.degree x ≤ R.degree a) →
    (∀ a b, R.Adj a b → B.Adj a b → (a = x ∧ b = y) ∨ (a = y ∧ b = x)) →
    (∀ p q, (p = x ∧ q = y) ∨ (p = y ∧ q = x) →
      let links := fun w =>
        (∑ z ∈ R.neighborFinset p, if B.Adj z w then 1 else 0) +
        (∑ z ∈ B.neighborFinset p, if R.Adj z w then 1 else 0)
      let clean := Finset.univ.filter fun w =>
        ¬R.Adj p w ∧ ¬B.Adj p w ∧ ¬R.Adj q w ∧ ¬B.Adj q w ∧ links w = 1
      Fintype.card V ≤ R.degree p * B.maxDegree + B.degree p * R.maxDegree ∧
      2 + 2 * (Fintype.card V + 1 - (R.maxDegree + 1) * (B.maxDegree + 1)) ≤ clean.card) →
    R.degree x = 2 → R.maxDegree ≤ B.maxDegree →
    (∀ p, p = x ∨ p = y → R.degree p ≤ 2 →
      3 ≤ ((B.neighborFinset p).filter (fun z => 3 ≤ R.degree z)).card) →
    let D := (R.neighborFinset x).biUnion (fun t => B.neighborFinset t)
    let C := (B.neighborFinset x).biUnion (fun t => R.neighborFinset t)
    let U := insert x (Finset.univ \ (C ∪ R.neighborFinset x))
    let s := Fintype.card V + 1 - (R.maxDegree + 1) * (B.maxDegree + 1)
    R.maxDegree + B.maxDegree + s ≤ U.card + 1 → U ⊆ D →
    (∀ v ∈ U, Fintype.card V ≤ D.card +
      ∑ t ∈ B.neighborFinset v, R.degree (Equiv.swap x v t)) →
    (∃ v ∈ U, B.degree v < B.maxDegree) →
    B.maxDegree + 2*R.maxDegree + s ≤ D.card →
    2*R.maxDegree + s ≤ B.maxDegree → Packs R B

theorem main : H1 → H2 → OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_R1_H2_R2.H1 := by
  intro h₁ h₂ V _ _ R B _ _ x y hR hB hRa hBa bound hr hb hmin honly hclean hd hle hhigh
  by_contra hnp
  let D := (R.neighborFinset x).biUnion (fun t => B.neighborFinset t)
  let C := (B.neighborFinset x).biUnion (fun t => R.neighborFinset t)
  let U := insert x (univ \ (C ∪ R.neighborFinset x))
  let s := Fintype.card V + 1 - (R.maxDegree + 1) * (B.maxDegree + 1)
  have eqn : Fintype.card V =
      B.maxDegree * R.maxDegree + R.maxDegree + B.maxDegree + s := by
    unfold s
    rw [mul_comm (R.maxDegree+1) (B.maxDegree+1)] at bound ⊢
    simp only [add_mul,mul_add,one_mul,mul_one] at bound ⊢
    omega
  have hc : Fintype.card V ≤ U.card + B.degree x * R.maxDegree + 1 ∧ U ⊆ D ∧
      ∀ v ∈ U, Fintype.card V ≤ D.card +
        ∑ t ∈ B.neighborFinset v, R.degree (Equiv.swap x v t) :=
    candidates R B hr hb honly hnp hd
  obtain ⟨hu,hsub,hcap⟩ := hc
  have hus : R.maxDegree + B.maxDegree + s ≤ U.card + 1 := by
    have hm := Nat.mul_le_mul_right R.maxDegree (B.degree_le_maxDegree x)
    omega
  by_cases full : ∀ v ∈ U, B.degree v = B.maxDegree
  · exact hnp (h₁ R B x y hR hB hRa hBa bound hr hb hmin honly hclean hd hle hhigh
      hus hsub hcap full)
  push Not at full
  obtain ⟨v,hv,hne⟩ := full
  have hvd := lt_of_le_of_ne (B.degree_le_maxDegree v) hne
  have hsum : (∑ t ∈ B.neighborFinset v, R.degree (Equiv.swap x v t)) ≤
      B.degree v * R.maxDegree := by
    calc
      _ ≤ ∑ _t ∈ B.neighborFinset v, R.maxDegree :=
        sum_le_sum fun _ _ => R.degree_le_maxDegree _
      _ = _ := by simp
  have hm := Nat.mul_le_mul_right R.maxDegree hvd
  rw [Nat.succ_mul] at hm
  have hlow : B.maxDegree + 2*R.maxDegree + s ≤ D.card := by
    have ht := hcap v hv
    omega
  have hup : D.card ≤ 2 * B.maxDegree := by
    rw [← hd]
    exact union_size R B x
  have himb : 2*R.maxDegree + s ≤ B.maxDegree := by omega
  exact hnp (h₂ R B x y hR hB hRa hBa bound hr hb hmin honly hclean hd hle hhigh
    hus hsub hcap ⟨v,hv,hvd⟩ hlow himb)

end OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_R1_H2_R2_H1_R1
