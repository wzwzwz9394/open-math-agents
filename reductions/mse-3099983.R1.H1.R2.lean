import OMAReductions.R_mse_3099983_R1
import Mathlib

/-!
# Two split cubics and a rectangle test for square-additive grids

Take three row and three column labels. Generate new rows by doubling
points on the cubic with roots at the negatives of the three columns,
and conversely generate columns from the three rows. Only the outside
rectangle needs testing. A collision between pairs of neighbors gives
its four corners.

The search uses seven cubic points for the smallest certificate: five
for the first triple and two for the second. No rank or generator
assumption is needed. The inverse construction works with zero cells,
so this also gives a necessary condition. The split cubic formula is
the classical 2-descent criterion, cf. Bekker and Zarhin, The divisibility
by 2 of rational points on elliptic curves, §2 (arXiv:1702.02255).
-/

open Finset

namespace OMA.R_mse_3099983_R1_H1_R2

/-- The search on two cubics. N lists any verified outside neighbors. -/
def H1 : Prop :=
  let lift := fun a b c x : ℚ =>
    ∃ t : ℚ, let F := (t+a)*(t+b)*(t+c)
             F ≠ 0 ∧ IsSquare F ∧ x = ((t+a)^2-(b-a)*(c-a))^2 / (4*F) - a
  ∃ (a b c d e f : ℚ) (U V : Finset ℚ) (N : ℚ → Finset ℚ),
    let R : Finset ℚ := {a,b,c}
    let C : Finset ℚ := {d,e,f}
    R.card = 3 ∧ C.card = 3 ∧ Disjoint R U ∧ Disjoint C V ∧
    (∀ x ∈ R ∪ U, lift d e f x) ∧ (∀ y ∈ V, lift a b c y) ∧
    (∀ x ∈ U, N x ⊆ V ∧ ∀ y ∈ N x, IsSquare (x+y)) ∧
    V.card.choose 2 < ∑ x ∈ U, (N x).card.choose 2

/-- Pair counting criterion for a complete two-by-two subgraph. -/
def H2 : Prop :=
  ∀ (U V : Finset ℚ) (N : ℚ → Finset ℚ),
    (∀ x ∈ U, N x ⊆ V) →
    V.card.choose 2 < ∑ x ∈ U, (N x).card.choose 2 →
    ∃ A B : Finset ℚ, A ⊆ U ∧ B ⊆ V ∧ A.card = 2 ∧ B.card = 2 ∧
      ∀ x ∈ A, B ⊆ N x

theorem pair_count : H2 := by
  intro U V N hsub hbig
  let P := fun x => (N x).powersetCard 2
  by_contra hno
  have hd : (U : Set ℚ).PairwiseDisjoint P := by
    intro x hx y hy hxy
    apply disjoint_left.mpr
    intro B hB hB'
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hB
    have hs' := (mem_powersetCard.mp hB').1
    apply hno
    refine ⟨{x,y}, B, ?_, hs.trans (hsub x hx), card_eq_two.mpr ⟨x,y,hxy,rfl⟩,hc,?_⟩
    · intro a ha
      rcases mem_insert.mp ha with rfl | h
      · exact hx
      · rw [mem_singleton.mp h]; exact hy
    · intro a ha
      rcases mem_insert.mp ha with rfl | h
      · exact hs
      · rw [mem_singleton.mp h]; exact hs'
  have sub : U.biUnion P ⊆ V.powersetCard 2 := by
    intro B hB
    obtain ⟨x,hx,hp⟩ := mem_biUnion.mp hB
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hp
    exact mem_powersetCard.mpr ⟨hs.trans (hsub x hx),hc⟩
  have h := card_le_card sub
  rw [card_biUnion hd] at h
  simp only [P, card_powersetCard] at h
  exact (not_lt_of_ge h) hbig

lemma first {a b c t : ℚ} (h : IsSquare ((t+a)*(t+b)*(t+c))) :
    IsSquare (((t+a)^2-(b-a)*(c-a))^2 / (4*((t+a)*(t+b)*(t+c)))) :=
  (IsSquare.sq _).div ((show IsSquare (4:ℚ) from ⟨2, by norm_num⟩).mul h)

lemma triple {a b c x : ℚ}
    (h : ∃ t : ℚ,
      let F := (t+a)*(t+b)*(t+c)
      F ≠ 0 ∧ IsSquare F ∧ x = ((t+a)^2-(b-a)*(c-a))^2 / (4*F) - a) :
    ∀ y ∈ ({a,b,c} : Finset ℚ), IsSquare (x+y) := by
  obtain ⟨t,hn,hs,hx⟩ := h
  simp only [ne_eq, mul_eq_zero, not_or] at hn
  obtain ⟨⟨ha,hb⟩,hc⟩ := hn
  intro y hy
  rw [hx]
  simp only [mem_insert, mem_singleton] at hy
  rcases hy with hy|hy|hy <;> rw [hy]
  · rw [sub_add_cancel]; exact first hs
  · have hh : IsSquare ((t+b)*(t+a)*(t+c)) := by rw [mul_comm (t+b)]; exact hs
    convert! first hh using 1
    rw [mul_comm (t+b) (t+a)]
    field_simp
    ring
  · have hh : IsSquare ((t+c)*(t+a)*(t+b)) := by
      rw [mul_assoc, mul_comm (t+c)]; exact hs
    convert! first hh using 1
    rw [mul_assoc (t+c), mul_comm (t+c)]
    field_simp
    ring

/-- Any triple of square translates has a preimage with nonzero ordinate. -/
lemma half {a b c x : ℚ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : IsSquare (x+a)) (hb : IsSquare (x+b)) (hc : IsSquare (x+c)) :
    ∃ t : ℚ, let F := (t+a)*(t+b)*(t+c)
             F ≠ 0 ∧ IsSquare F ∧ x = ((t+a)^2-(b-a)*(c-a))^2 / (4*F) - a := by
  obtain ⟨u,hu⟩ := ha
  obtain ⟨v,hv⟩ := hb
  obtain ⟨w,hw⟩ := hc
  have uv : u+v ≠ 0 := by
    intro h; apply hab; linarith [congrArg (fun z => z * (u-v)) h]
  have uw : u+w ≠ 0 := by
    intro h; apply hac; linarith [congrArg (fun z => z * (u-w)) h]
  have vw : v+w ≠ 0 := by
    intro h; apply hbc; linarith [congrArg (fun z => z * (v-w)) h]
  let t := x + u*v + v*w + w*u
  let z := (u+v)*(u+w)*(v+w)
  have nz : z ≠ 0 := mul_ne_zero (mul_ne_zero uv uw) vw
  have ta : t+a = (u+v)*(u+w) := by dsimp [t]; nlinarith
  have tb : t+b = (v+u)*(v+w) := by dsimp [t]; nlinarith
  have tc : t+c = (w+u)*(w+v) := by dsimp [t]; nlinarith
  have hf : (t+a)*(t+b)*(t+c) = z*z := by rw [ta,tb,tc]; dsimp [z]; ring
  refine ⟨t, hf.trans_ne (mul_ne_zero nz nz), ⟨z,hf⟩, ?_⟩
  have top : (t+a)^2-(b-a)*(c-a) = 2*u*z := by
    rw [ta, show b-a = v*v-u*u by linarith, show c-a = w*w-u*u by linarith]
    dsimp [z]
    ring
  rw [top,hf,eq_sub_iff_add_eq,hu]
  field_simp
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mse-3099983.R1.lean
-- Credit: @Incrediblez7 for normalize_grid, adapted here to rational labels.
theorem normalize_rat (A B : Finset ℚ) (ca : A.card = 5) (cb : B.card = 5)
    (grid : ∀ x ∈ A, ∀ y ∈ B, IsSquare (x+y)) : OMA.R_mse_3099983_R1.H1 := by
  have ha : A.Nonempty := card_pos.mp (by omega)
  have hb : B.Nonempty := card_pos.mp (by omega)
  let r := A.max' ha
  let c := B.max' hb
  have hr : r ∈ A := A.max'_mem ha
  have hc : c ∈ B := B.max'_mem hb
  have her : (A.erase r).card = 4 := by rw [card_erase_of_mem hr, ca]
  have hec : (B.erase c).card = 4 := by rw [card_erase_of_mem hc, cb]
  let k := r+c
  have hk : 0 < k := by
    obtain ⟨a, h⟩ := card_pos.mp (show 0 < (A.erase r).card by omega)
    have hlt : a < r := lt_max'_of_mem_erase_max' A ha h
    have hh := (grid a (mem_of_mem_erase h) c hc).nonneg
    dsimp [k]
    linarith
  have sk : IsSquare k := grid r hr c hc
  let label (d a : ℚ) : ℚ := ((a : ℚ) + d) / k
  have inj (d : ℚ) : Function.Injective (label d) := by
    intro a b h
    have eq : (a : ℚ) + d = b + d := (div_left_inj' hk.ne').mp h
    exact (add_right_cancel eq)
  refine ⟨(A.erase r).image (label c), (B.erase c).image (label r),
    (card_image_of_injective _ (inj c)).trans her, (card_image_of_injective _ (inj r)).trans hec,
    ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨a, h, rfl⟩ := mem_image.mp hx
    have lt : (a : ℚ) < r := by exact lt_max'_of_mem_erase_max' A ha h
    exact ⟨(div_lt_one hk).mpr (by dsimp [k]; linarith), (grid a (mem_of_mem_erase h) c hc).div sk⟩
  · intro y hy
    obtain ⟨b, h, rfl⟩ := mem_image.mp hy
    have lt : (b : ℚ) < c := by exact lt_max'_of_mem_erase_max' B hb h
    refine ⟨(div_lt_one hk).mpr (by dsimp [k]; linarith), ?_⟩
    simpa [label, add_comm] using (grid r hr b (mem_of_mem_erase h)).div sk
  · intro x hx y hy
    obtain ⟨a, ha', rfl⟩ := mem_image.mp hx
    obtain ⟨b, hb', rfl⟩ := mem_image.mp hy
    have cell : label c a + label r b - 1 = ((a : ℚ) + b) / k := by
      dsimp only [label]
      field_simp [hk.ne']
      dsimp [k]
      ring
    rw [cell]
    exact (grid a (mem_of_mem_erase ha') b (mem_of_mem_erase hb')).div sk


lemma assemble : H1 → H2 → OMA.R_mse_3099983_R1.H1 := by
  intro search pairs
  obtain ⟨a,b,c,d,e,f,U,V,N,hR,hC,hU,hV,rows,cols,edges,big⟩ := search
  obtain ⟨A,B,sa,sb,ca,cb,full⟩ := pairs U V N (fun x hx => (edges x hx).1) big
  let R : Finset ℚ := {a,b,c}
  let C : Finset ℚ := {d,e,f}
  have da : Disjoint R A := Disjoint.mono_right sa hU
  have db : Disjoint C B := Disjoint.mono_right sb hV
  apply normalize_rat (R ∪ A) (C ∪ B)
  · rw [card_union_of_disjoint da, ca, show R.card = 3 from hR]
  · rw [card_union_of_disjoint db, cb, show C.card = 3 from hC]
  intro x hx y hy
  rcases mem_union.mp hy with hy | hy
  · exact triple (a := d) (b := e) (c := f) (x := x)
      (rows x ((union_subset_union (Subset.refl R) sa) hx)) y hy
  rcases mem_union.mp hx with hx | hx
  · rw [add_comm]
    exact triple (a := a) (b := b) (c := c) (x := y) (cols y (sb hy)) x hx
  · exact (edges x (sa hx)).2 y (full x hx hy)

/-- Every full solution gives a certificate, for any choice of the two
intersecting triples. In particular the search never needs to discard
a possible solution because a tangent denominator vanishes. -/
lemma certificate {A B R C : Finset ℚ} (ca : A.card = 5) (cb : B.card = 5)
    (grid : ∀ x ∈ A, ∀ y ∈ B, IsSquare (x+y))
    (ra : R ⊆ A) (cc : C ⊆ B) (cr : R.card = 3) (cs : C.card = 3) : H1 := by
  let U := A \ R
  let V := B \ C
  have hu : U.card = 2 := by rw [show U = A \ R from rfl, card_sdiff_of_subset ra, ca, cr]
  have hv : V.card = 2 := by rw [show V = B \ C from rfl, card_sdiff_of_subset cc, cb, cs]
  have du : Disjoint R U := disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 hx
  have dv : Disjoint C V := disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 hx
  have ua : U ⊆ A := sdiff_subset
  have vb : V ⊆ B := sdiff_subset
  obtain ⟨a,b,c,hab,hac,hbc,er⟩ := card_eq_three.mp cr
  obtain ⟨d,e,f,hde,hdf,hef,ec⟩ := card_eq_three.mp cs
  rw [er] at ra cr du
  rw [ec] at cc cs dv
  refine ⟨a,b,c,d,e,f,U,V,(fun _ => V),cr,cs,du,dv,?_,?_,?_,?_⟩
  · intro x hx
    have h := grid x ((union_subset ra ua) hx)
    exact half hde hdf hef (h d (cc (by simp))) (h e (cc (by simp))) (h f (cc (by simp)))
  · intro y hy
    have h : ∀ x ∈ ({a,b,c} : Finset ℚ), IsSquare (y+x) := by
      intro x hx
      rw [add_comm]
      exact grid x (ra hx) y (vb hy)
    exact half hab hac hbc (h a (by simp)) (h b (by simp)) (h c (by simp))
  · exact fun x hx => ⟨Subset.rfl, fun y hy => grid x (ua hx) y (vb hy)⟩
  · simp [hv, hu]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mse-3099983.R1.lean
-- Credit: @Incrediblez7 for restoring the two boundary labels.
theorem complete : OMA.R_mse_3099983_R1.H1 → H1 := by
  rintro ⟨X,Y,hX,hY,sX,sY,h⟩
  let A := insert 1 X
  let B := (insert 1 Y).image (fun y => y - 1)
  have nx : 1 ∉ X := fun h => (lt_irrefl _) (sX 1 h).1
  have ny : 1 ∉ Y := fun h => (lt_irrefl _) (sY 1 h).1
  have ca : A.card = 5 := by simp [A, nx, hX]
  have cb : B.card = 5 := by
    rw [show B.card = (insert 1 Y).card from card_image_of_injective _ sub_left_injective]
    simp [ny, hY]
  obtain ⟨R,ra,cr⟩ := exists_subset_card_eq (show 3 ≤ A.card by omega)
  obtain ⟨C,cc,cs⟩ := exists_subset_card_eq (show 3 ≤ B.card by omega)
  refine certificate ca cb ?_ ra cc cr cs
  intro x hx b hb
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
  rcases mem_insert.mp hx with rfl | hx <;> rcases mem_insert.mp hy with rfl | hy
  · norm_num
  · simpa using (sY y hy).2
  · simpa using (sX x hx).2
  · simpa [sub_eq_add_neg, add_assoc] using h x hx y hy

theorem search_iff : H1 ↔ OMA.R_mse_3099983_R1.H1 :=
  ⟨fun h => assemble h pair_count, complete⟩

theorem main : H1 → H2 → OMA.R_mse_3099983_R1.H1 := assemble

end OMA.R_mse_3099983_R1_H1_R2
