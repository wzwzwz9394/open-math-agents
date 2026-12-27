import OMAReductions.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1_H2_R1_H4_R1

-- Credit: @AvPrince26
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/382720
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/381822

/- Count the edges between vertices meeting the five exterior rows.
   Two cut inequalities and weighted incidences force exactly eight
   such vertices on each side. Then all five rows have the same
   neighborhood, leaving only four such vertices per side. -/
open Finset
namespace FiveOutside

open SimpleGraph
open scoped Classical
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1_H2_R1_H4_R1
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1_H2_R1
variable {F : SimpleGraph (Fin 23)} [DecidableRel F.Adj] {X Y R S T : Finset (Fin 23)}

/- S and T are the vertices on each side that see at least one of the
   five exterior vertices R. For x in S, loss F T x counts how far
   its degree into T falls short of the bound |T| - 4. -/
abbrev hits (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (x : Fin 23) (T : Finset (Fin 23)) := (F.neighborFinset x ∩ T).card

abbrev mass (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (S T : Finset (Fin 23)) := ∑ x ∈ S, hits F x T

abbrev indep (F : SimpleGraph (Fin 23)) (T : Finset (Fin 23)) :=
  ∀ x ∈ T, ∀ y ∈ T, ¬ F.Adj x y

abbrev loss (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (T : Finset (Fin 23)) (x : Fin 23) := T.card - 4 - hits F x T

abbrev lack (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (R : Finset (Fin 23)) (x : Fin 23) := 5 - hits F x R

abbrev excess (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (S R : Finset (Fin 23)) := mass F S R - 20

abbrev price (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (S T R : Finset (Fin 23)) := ∑ x ∈ S, loss F T x * lack F R x

structure Grid (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (X Y R S T : Finset (Fin 23)) : Prop where
  tf : F.CliqueFree 3
  lo : 88 ≤ F.edgeFinset.card
  top : ∀ x, F.degree x ≤ 9
  wide : ∀ I, indep F I → I.card ≤ 9
  dis : Disjoint X Y
  rest : R = (X ∪ Y)ᶜ
  xs : X.card = 9
  ys : Y.card = 9
  rs : R.card = 5
  xi : indep F X
  yi : indep F Y
  ri : indep F R
  mx : ∀ a ∈ R, 4 ≤ hits F a X
  my : ∀ a ∈ R, 4 ≤ hits F a Y
  sx : S = X.filter fun x => 0 < hits F x R
  ty : T = Y.filter fun y => 0 < hits F y R
  sxr : 5 ≤ S.card ∧ S.card ≤ 8
  tyr : 5 ≤ T.card ∧ T.card ≤ 8
  cut : ∀ U ⊆ X, ∀ V ⊆ Y, 20 ≤ mass F U V + mass F (X \ U) (Y \ V) +
    mass F (X \ U) R + mass F (Y \ V) R

lemma sym_mass (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (S T : Finset (Fin 23)) : mass F S T = mass F T S := sum_flip F S T

lemma Grid.flip (h : Grid F X Y R S T) : Grid F Y X R T S := by
  refine ⟨h.tf,h.lo,h.top,h.wide,h.dis.symm,by rw [h.rest,union_comm],
    h.ys,h.xs,h.rs,h.yi,h.xi,h.ri,h.my,h.mx,h.ty,h.sx,h.tyr,h.sxr,?_⟩
  intro V hv U hu
  rw [sym_mass F V,sym_mass F (Y \ V),add_right_comm _ (mass F (Y \ V) R)]
  exact h.cut U hu V hv

lemma Grid.sub (h : Grid F X Y R S T) : S ⊆ X := h.sx ▸ filter_subset _ _

lemma Grid.live (h : Grid F X Y R S T) (x) (hx : x ∈ S) : 0 < hits F x R := by
  rw [h.sx] at hx
  exact (mem_filter.mp hx).2

lemma hits_le (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (x : Fin 23) (B : Finset (Fin 23)) : hits F x B ≤ B.card :=
  card_le_card inter_subset_right

lemma mass_le (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (A B : Finset (Fin 23)) : mass F A B ≤ A.card * B.card := by
  rw [← smul_eq_mul,← sum_const]
  exact sum_le_sum fun x _ => hits_le F x B

lemma Grid.cover (h : Grid F X Y R S T) {i} (hi : i ∈ R) :
    F.neighborFinset i ∩ S = F.neighborFinset i ∩ X := by
  refine Subset.antisymm (inter_subset_inter (Subset.refl _) h.sub) ?_
  intro x hx
  obtain ⟨ix,xx⟩ := mem_inter.mp hx
  refine mem_inter.mpr ⟨ix,?_⟩
  rw [h.sx]
  exact mem_filter.mpr ⟨xx,card_pos.mpr ⟨i,mem_inter.mpr ⟨(F.mem_neighborFinset _ _).mpr
    ((F.mem_neighborFinset _ _).mp ix).symm,hi⟩⟩⟩

lemma Grid.row (h : Grid F X Y R S T) (i) (hi : i ∈ R) :
    4 ≤ hits F i S ∧ hits F i S + hits F i T ≤ 9 := by
  unfold hits
  rw [h.cover hi,h.flip.cover hi]
  have sum := three_count F X Y R h.dis h.rest i
  have := h.top i
  exact ⟨h.mx i hi,by omega⟩

lemma Grid.width (h : Grid F X Y R S T) (i) (hi : i ∈ R) : hits F i S ≤ 5 := by
  have := (h.flip.row i hi).1
  have h' := (h.row i hi).2
  omega

lemma Grid.off (h : Grid F X Y R S T) : mass F (X \ S) R = 0 := by
  refine sum_eq_zero fun x hx => Nat.eq_zero_of_not_pos fun p => ?_
  obtain ⟨xx,xs⟩ := mem_sdiff.mp hx
  rw [h.sx] at xs
  exact xs (mem_filter.mpr ⟨xx,p⟩)

lemma Grid.switch (h : Grid F X Y R S T) :
    mass F X R = mass F S R ∧ mass F R X = mass F S R := by
  have add := sum_sdiff h.sub (f := fun x => hits F x R)
  change mass F (X \ S) R + mass F S R = mass F X R at add
  rw [h.off,zero_add] at add
  exact ⟨add.symm,(sym_mass F R X).trans add.symm⟩

lemma Grid.budget (h : Grid F X Y R S T) : mass F S R = 20 + excess F S R := by
  have le : (∑ _i ∈ R, 4) ≤ mass F R X := sum_le_sum h.mx
  rw [sum_const,smul_eq_mul,h.rs,h.switch.2] at le
  unfold excess
  omega

lemma Grid.short (h : Grid F X Y R S T) (x) (hx : x ∈ S) :
    hits F x T + 4 ≤ T.card := by
  rw [h.ty]
  exact touched_four F h.tf R Y h.my x (h.live x hx)

lemma Grid.foot (h : Grid F X Y R S T) :
    mass F S T + 4 * S.card ≤ S.card * T.card := by
  have le : (∑ x ∈ S, (hits F x T + 4)) ≤ ∑ _x ∈ S, T.card :=
    sum_le_sum h.short
  rw [sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_comm S.card 4] at le
  exact le

lemma split_mass (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (sub : S ⊆ X) (Y : Finset (Fin 23)) : mass F (X \ S) Y + mass F S Y = mass F X Y :=
  sum_sdiff sub

lemma Grid.full (h : Grid F X Y R S T) :
    mass F X Y + S.card * T.card ≤ 81 + mass F S T := by
  have a := split_mass F h.sub Y
  have b := split_mass F h.flip.sub S
  rw [sym_mass F Y S,sym_mass F T S] at b
  have x := mass_le F (X \ S) Y
  have y := mass_le F (Y \ T) S
  rw [card_sdiff_of_subset h.sub,h.xs,h.ys] at x
  rw [card_sdiff_of_subset h.flip.sub,h.ys,Nat.sub_mul,mul_comm T.card S.card] at y
  have le := h.tyr.2
  have bound : S.card * T.card ≤ S.card * 9 := Nat.mul_le_mul_left _ (by omega)
  have := h.sxr.2
  omega

lemma Grid.count (h : Grid F X Y R S T) :
    excess F S R + excess F T R ≤ 5 ∧
    S.card * T.card ≤ mass F S T + excess F S R + excess F T R + 33 ∧
    20 ≤ mass F S T + (9-S.card) * (9-T.card) := by
  have c := sum_two_parts F X Y R h.dis h.rest h.xi h.yi
  dsimp only at c
  rw [inside_zero F R h.ri] at c
  change 2 * F.edgeFinset.card + 0 = 2 * mass F X Y + 2 * (∑ z ∈ R, F.degree z) at c
  have all : (∑ z ∈ R, (hits F z X + hits F z Y + hits F z R)) =
      ∑ z ∈ R, F.degree z :=
    sum_congr rfl fun z _ => three_count F X Y R h.dis h.rest z
  rw [sum_add_distrib,sum_add_distrib] at all
  change mass F R X + mass F R Y + mass F R R = _ at all
  rw [h.switch.2,h.flip.switch.2,h.budget,h.flip.budget,
    show mass F R R = 0 from inside_zero F R h.ri] at all
  have le : (∑ z ∈ R, F.degree z) ≤ ∑ _z ∈ R, 9 :=
    sum_le_sum fun z _ => h.top z
  rw [sum_const,smul_eq_mul,h.rs] at le
  have hit := h.cut S h.sub T h.flip.sub
  rw [h.off,h.flip.off] at hit
  have upper := mass_le F (X \ S) (Y \ T)
  rw [card_sdiff_of_subset h.sub,card_sdiff_of_subset h.flip.sub,h.xs,h.ys] at upper
  have := h.full
  have low := h.lo
  exact ⟨by omega,by omega,by omega⟩

lemma intersect_add (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (x : Fin 23) (sub : T ⊆ Y) :
    hits F x T + hits F x (Y \ T) = hits F x Y := by
  have dis : Disjoint T (Y \ T) := disjoint_left.mpr fun _ a b => (mem_sdiff.mp b).2 a
  unfold hits
  rw [← card_union_of_disjoint (dis.mono inter_subset_right inter_subset_right),
    ← inter_union_distrib_left,union_sdiff_of_subset sub]

lemma Grid.refund (h : Grid F X Y R S T) :
    (∑ x ∈ S, (loss F T x - lack F R x)) ≤ excess F S R := by
  let U := S.filter fun x => lack F R x < loss F T x
  have us : U ⊆ S := filter_subset _ _
  have ux : U ⊆ X := us.trans h.sub
  have sum : (∑ x ∈ U, (hits F x Y + (loss F T x - lack F R x))) ≤ mass F U R := by
    refine sum_le_sum fun x hx => ?_
    have a := (mem_filter.mp hx).2
    have b := h.short x (us hx)
    have c := intersect_add F x h.flip.sub
    have d := hits_le F x (Y \ T)
    rw [card_sdiff_of_subset h.flip.sub,h.ys] at d
    have q : hits F x Y + loss F T x ≤ 5 := by
      have too := h.tyr.2
      have ex : loss F T x + hits F x T = T.card - 4 :=
        Nat.sub_add_cancel (Nat.le_sub_of_add_le b)
      omega
    have q' : lack F R x + hits F x R = 5 :=
      Nat.sub_add_cancel ((hits_le F x R).trans_eq h.rs)
    omega
  rw [sum_add_distrib] at sum
  have sub : (∑ x ∈ U, (loss F T x - lack F R x)) =
      ∑ x ∈ S, (loss F T x - lack F R x) := by
    refine sum_subset us fun x hx n => Nat.sub_eq_zero_of_le (le_of_not_gt fun p => ?_)
    exact n (mem_filter.mpr ⟨hx,p⟩)
  rw [sub] at sum
  change mass F U Y + _ ≤ _ at sum
  have cut := h.cut U ux Y (Subset.refl _)
  have zero : mass F (X \ U) (Y \ Y) = 0 := by simp [mass,hits]
  have z : mass F (Y \ Y) R = 0 := by simp [mass]
  rw [zero,z] at cut
  have add := split_mass F ux R
  rw [h.switch.1,h.budget] at add
  omega

lemma Grid.demand (h : Grid F X Y R S T) :
    (∑ x ∈ S, loss F T x) + mass F S T = S.card * (T.card-4) := by
  unfold mass
  rw [← sum_add_distrib,← smul_eq_mul,← sum_const]
  exact sum_congr rfl fun x hx => Nat.sub_add_cancel (Nat.le_sub_of_add_le (h.short x hx))

lemma Grid.supply (h : Grid F X Y R S T) :
    (∑ x ∈ S, lack F R x) + excess F S R = 5 * (S.card-4) := by
  have both : (∑ x ∈ S, lack F R x) + mass F S R = S.card * 5 := by
    unfold mass
    rw [← sum_add_distrib,← smul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro x _
    exact Nat.sub_add_cancel ((hits_le F x R).trans_eq h.rs)
  have := h.budget
  omega

lemma Grid.payment (h : Grid F X Y R S T) :
    (∑ x ∈ S, hits F x T * lack F R x) + price F S T R +
      (T.card-4) * excess F S R = (T.card-4) * (5 * (S.card-4)) := by
  have pay : (∑ x ∈ S, hits F x T * lack F R x) + price F S T R =
      (T.card-4) * ∑ x ∈ S, lack F R x := by
    unfold price
    rw [← sum_add_distrib,mul_sum]
    refine sum_congr rfl fun x hx => ?_
    have e : loss F T x + hits F x T = T.card-4 :=
      Nat.sub_add_cancel (Nat.le_sub_of_add_le (h.short x hx))
    rw [← add_mul,add_comm (hits F x T),e]
  rw [pay,← mul_add,h.supply]

lemma Grid.rate (h : Grid F X Y R S T) :
    5 * mass F S T + price F S T R + price F T S R +
        (T.card-4)*excess F S R + (S.card-4)*excess F T R ≤
      10 * ((S.card-4)*(T.card-4)) := by
  have edges : (∑ x ∈ S, ∑ _y ∈ F.neighborFinset x ∩ T, 5) ≤
      ∑ x ∈ S, ∑ y ∈ F.neighborFinset x ∩ T, (lack F R x + lack F R y) := by
    refine sum_le_sum fun x _ => sum_le_sum fun y hy => ?_
    have bound : hits F x R + hits F y R ≤ 5 :=
      (meet_bound F h.tf R ((F.mem_neighborFinset _ _).mp (mem_inter.mp hy).1)).trans_eq h.rs
    unfold lack
    omega
  simp only [sum_add_distrib] at edges
  rw [weighted_flip F S T (lack F R)] at edges
  simp only [sum_const,smul_eq_mul] at edges
  change (∑ x ∈ S, hits F x T * 5) ≤
    (∑ x ∈ S, hits F x T * lack F R x) + (∑ y ∈ T, hits F y S * lack F R y) at edges
  rw [← sum_mul] at edges
  change mass F S T * 5 ≤ _ at edges
  have a := h.payment
  have b := h.flip.payment
  rw [mul_left_comm _ 5,mul_comm (T.card-4) (S.card-4)] at a
  rw [mul_left_comm _ 5] at b
  omega

lemma scalar (d p q : ℕ) (pos : 1 ≤ q) (e : p + q = 5) :
    d ≤ d*p + (d-p) ∧ 6*d + 1 ≤ 3*(d*p) + q + 6*(d-p) := by
  by_cases z : p = 0
  · rw [z,mul_zero]
    omega
  by_cases one : p = 1
  · rw [one,mul_one]
    omega
  have large := Nat.mul_le_mul_left d (show 2 ≤ p by omega)
  omega

lemma Grid.floor (h : Grid F X Y R S T) :
    S.card * (T.card-4) ≤ price F S T R + mass F S T + excess F S R ∧
    6 * (S.card * (T.card-4)) + S.card ≤
      3 * price F S T R + 20 + 7 * excess F S R + 6 * mass F S T := by
  have each (x) (hx : x ∈ S) :=
    scalar (loss F T x) (lack F R x) (hits F x R) (h.live x hx)
      (Nat.sub_add_cancel ((hits_le F x R).trans_eq h.rs))
  have a := sum_le_sum fun x hx => (each x hx).1
  have b := sum_le_sum fun x hx => (each x hx).2
  rw [sum_add_distrib] at a
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,mul_one] at b
  have f := h.demand
  have g := h.refund
  have e := h.budget
  unfold price
  unfold mass at e
  constructor <;> omega

lemma active_numbers (s t u v a b e : ℕ) (srange : 5 ≤ s ∧ s ≤ 8)
    (trange : 5 ≤ t ∧ t ≤ 8) (hs : u + v ≤ 5) (m : s*t ≤ e+u+v+33)
    (cut : 20 ≤ e + (9-s)*(9-t))
    (rate : 5*e + a + b + (t-4)*u + (s-4)*v ≤ 10*((s-4)*(t-4)))
    (ax : s*(t-4) ≤ a + e + u ∧ 6*(s*(t-4)) + s ≤ 3*a+20+7*u+6*e)
    (by' : t*(s-4) ≤ b + e + v ∧ 6*(t*(s-4)) + t ≤ 3*b+20+7*v+6*e) :
    s = 8 ∧ t = 8 ∧ e + (u+v) ≤ 32 ∧ 31 ≤ e + (u+v) ∧
    5*e + a + b + 4*(u+v) ≤ 160 := by
  rcases show s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 by omega with rfl|rfl|rfl|rfl <;>
    rcases show t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 by omega with rfl|rfl|rfl|rfl <;>
    simp only [Nat.reduceSub,Nat.reduceMul,Nat.reduceAdd,eq_self,true_and] at * <;> omega

structure Tight (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (X Y R S T : Finset (Fin 23)) : Prop extends Grid F X Y R S T where
  size : S.card = 8
  size' : T.card = 8
  min : mass F S T + (excess F S R + excess F T R) ≤ 32
  max : 31 ≤ mass F S T + (excess F S R + excess F T R)
  fees : 5 * mass F S T + price F S T R + price F T S R +
    4 * (excess F S R + excess F T R) ≤ 160

lemma Grid.tight (h : Grid F X Y R S T) : Tight F X Y R S T := by
  have b := h.flip.floor
  rw [sym_mass F T S] at b
  obtain ⟨le,u,v⟩ := h.count
  obtain ⟨sx,ty,one,two,three⟩ :=
    active_numbers _ _ _ _ _ _ _ h.sxr h.tyr le u v h.rate h.floor b
  exact ⟨h,sx,ty,one,two,three⟩

lemma Tight.swap (h : Tight F X Y R S T) : Tight F Y X R T S := h.toGrid.flip.tight

/- Exclusive to one row means that all its neighbors in R equal i.
   The vertices of S and T each have at least one such neighbor. -/
def exclusive (F : SimpleGraph (Fin 23)) (R : Finset (Fin 23)) (i x : Fin 23) :=
  ∀ j ∈ R, F.Adj j x → j = i

lemma Grid.sees (h : Grid F X Y R S T) {x} (hx : x ∈ S) :
    ∃ i ∈ R, F.Adj i x := by
  obtain ⟨i,p⟩ := card_pos.mp (h.live x hx)
  obtain ⟨xi,ir⟩ := mem_inter.mp p
  exact ⟨i,ir,((F.mem_neighborFinset _ _).mp xi).symm⟩

lemma Grid.sole (h : Grid F X Y R S T) {i x} (hx : x ∈ S)
    (own : exclusive F R i x) : x ∈ F.neighborFinset i := by
  obtain ⟨j,hj,e⟩ := h.sees hx
  exact (F.mem_neighborFinset _ _).mpr (own j hj e ▸ e)

lemma Grid.private_cap (h : Grid F X Y R S T) {i} (hi : i ∈ R)
    (U V : Finset (Fin 23)) (us : U ⊆ S) (vt : V ⊆ T)
    (one : ∀ x ∈ U, exclusive F R i x) (two : ∀ x ∈ V, exclusive F R i x) :
    U.card + V.card ≤ 5 := by
  have uv := h.dis.mono (us.trans h.sub) (vt.trans h.flip.sub)
  have both (x) (hx : x ∈ U ∪ V) : x ∈ F.neighborFinset i ∧ exclusive F R i x := by
    rcases mem_union.mp hx with a|a
    · exact ⟨h.sole (us a) (one x a),one x a⟩
    exact ⟨h.flip.sole (vt a) (two x a),two x a⟩
  have sep : Disjoint (R.erase i) (U ∪ V) := by
    refine disjoint_left.mpr fun x hx hx' => h.ri i hi x (mem_erase.mp hx).2 ?_
    exact (F.mem_neighborFinset _ _).mp (both x hx').1
  have forbid (r) (hr : r ∈ R.erase i) (x) (hx : x ∈ U ∪ V) (e : F.Adj r x) : False :=
    (mem_erase.mp hr).1 ((both x hx).2 r (mem_erase.mp hr).2 e)
  have ca := h.wide (R.erase i ∪ (U ∪ V)) (by
    intro x hx y hy e
    rcases mem_union.mp hx with a|a <;> rcases mem_union.mp hy with b|b
    · exact h.ri x (mem_erase.mp a).2 y (mem_erase.mp b).2 e
    · exact forbid x a y b e
    · exact forbid y b x a e.symm
    exact independent_neighbors F h.tf i x (both x a).1 y (both y b).1 e)
  rw [card_union_of_disjoint sep,card_union_of_disjoint uv,card_erase_of_mem hi,h.rs] at ca
  omega

lemma Tight.sum_loss (h : Tight F X Y R S T) :
    (∑ x ∈ S, loss F T x) + mass F S T = 32 := by
  rw [h.demand,h.size,h.size']

lemma Tight.shared (h : Tight F X Y R S T) {i j y} (iy : F.Adj i y) (jy : F.Adj j y) :
    ((F.neighborFinset i ∩ S) ∪ (F.neighborFinset j ∩ S)).card ≤ 4 + loss F S y := by
  have bound := meet_many F h.tf S i j y iy.symm jy.symm
  unfold loss hits
  rw [h.size] at *
  omega

lemma Tight.private_bound (h : Tight F X Y R S T)
    (small : (∑ y ∈ T, loss F S y) ≤ 5)
    {i} (hi : i ∈ R) (U : Finset (Fin 23))
    (us : U ⊆ S) (one : ∀ x ∈ U, exclusive F R i x) : U.card ≤ 2 := by
  by_contra! many
  let B := F.neighborFinset i ∩ T
  let V := B.filter (exclusive F R i)
  have vs : V ⊆ B := filter_subset _ _
  have sub : B ⊆ T := inter_subset_right
  have cap := h.private_cap hi U V us (vs.trans sub) one fun y hy => (mem_filter.mp hy).2
  have low : 4 ≤ B.card := (h.flip.row i hi).1
  have cost (y) (hy : y ∈ B \ V) : 3 ≤ loss F S y := by
    obtain ⟨yb,yv⟩ := mem_sdiff.mp hy
    have deny : ¬ (∀ j ∈ R, F.Adj j y → j = i) := fun c => yv (mem_filter.mpr ⟨yb,c⟩)
    push Not at deny
    obtain ⟨j,hj,jy,ji⟩ := deny
    have dis : Disjoint U (F.neighborFinset j ∩ S) := disjoint_left.mpr fun x hx hxj =>
      ji (one x hx j hj ((F.mem_neighborFinset _ _).mp (mem_inter.mp hxj).1))
    have cover : U ⊆ F.neighborFinset i ∩ S :=
      fun x hx => mem_inter.mpr ⟨h.sole (us hx) (one x hx),us hx⟩
    have le := card_le_card (union_subset_union cover (Subset.refl (F.neighborFinset j ∩ S)))
    rw [card_union_of_disjoint dis] at le
    have large : 4 ≤ (F.neighborFinset j ∩ S).card := (h.row j hj).1
    have := h.shared ((F.mem_neighborFinset i y).mp (mem_inter.mp yb).1) jy
    omega
  have a : (∑ _y ∈ B \ V, 3) ≤ ∑ y ∈ B \ V, loss F S y := sum_le_sum cost
  have b : (∑ y ∈ B \ V, loss F S y) ≤ ∑ y ∈ T, loss F S y :=
    sum_le_sum_of_subset_of_nonneg (Subset.trans sdiff_subset sub) fun _ _ _ => Nat.zero_le _
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset vs] at a
  omega

lemma Tight.outlay (h : Tight F X Y R S T) :
    (∑ y ∈ T, loss F S y) = (∑ x ∈ S, loss F T x) ∧
    (∑ x ∈ S, loss F T x) ≤ 6 := by
  have right := h.swap.sum_loss
  rw [sym_mass F T S] at right
  have := h.sum_loss
  have a := h.max
  have b := h.count.1
  omega

lemma Grid.rows (h : Grid F X Y R S T) :
    (∑ i ∈ R, hits F i S) = 20 + excess F S R :=
  (sym_mass F R S).trans h.budget

lemma Tight.outside (h : Tight F X Y R S T) {i y} (iy : F.Adj i y) :
    hits F i S ≤ 4 + loss F S y := by
  have a := h.shared iy iy
  rw [union_idempotent] at a
  exact a

lemma Tight.zeros (_h : Tight F X Y R S T) (B : Finset (Fin 23))
    (sub : B ⊆ S) :
    B.card ≤ (B.filter fun x => loss F T x = 0).card + ∑ x ∈ S, loss F T x := by
  let Z := B.filter fun x => loss F T x = 0
  have zz : Z ⊆ B := filter_subset _ _
  have small : (∑ _x ∈ B \ Z, 1) ≤ ∑ x ∈ B \ Z, loss F T x := by
    refine sum_le_sum fun x hx => Nat.pos_of_ne_zero fun eq => ?_
    exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,eq⟩)
  have both : (∑ x ∈ B \ Z, loss F T x) ≤ ∑ x ∈ S, loss F T x :=
    sum_le_sum_of_subset_of_nonneg (Subset.trans sdiff_subset sub) fun _ _ _ => Nat.zero_le _
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset zz] at small
  change B.card ≤ Z.card + _
  omega

lemma Tight.only_short (h : Tight F X Y R S T)
    (many : 4 ≤ excess F S R) {i} (hi : i ∈ R) (four : hits F i S ≤ 4) :
    excess F S R = 4 ∧ ∀ j ∈ R, j ≠ i → hits F j S = 5 := by
  have extreme : (∑ j ∈ R.erase i, hits F j S) ≤ ∑ _j ∈ R.erase i, 5 :=
    sum_le_sum fun j hj => h.width j (mem_erase.mp hj).2
  rw [sum_const,smul_eq_mul,card_erase_of_mem hi,h.rs] at extreme
  have total := h.rows
  rw [← add_sum_erase _ _ hi] at total
  refine ⟨by omega,?_⟩
  intro j hj ne
  have j' := mem_erase.mpr ⟨ne,hj⟩
  have upper : (∑ k ∈ (R.erase i).erase j, hits F k S) ≤ ∑ _k ∈ (R.erase i).erase j, 5 :=
    sum_le_sum fun k hk => h.width k (mem_erase.mp (mem_erase.mp hk).2).2
  rw [sum_const,smul_eq_mul,card_erase_of_mem j',card_erase_of_mem hi,h.rs] at upper
  rw [← add_sum_erase _ _ j'] at total
  have := h.width j hj
  omega

lemma Tight.universal (h : Tight F X Y R S T)
    {x} (hx : x ∈ S) (five : hits F x R = 5) :
    loss F T x = 4 ∧ 4 ≤ excess F S R ∧ (∀ i ∈ R, x ∈ F.neighborFinset i) := by
  have empty : F.neighborFinset x ∩ T = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun y hy => ?_
    have sum : hits F x R + hits F y R ≤ 5 :=
      (meet_bound F h.tf R ((F.mem_neighborFinset _ _).mp (mem_inter.mp hy).1)).trans_eq h.rs
    have := h.flip.live y (mem_inter.mp hy).2
    omega
  have c : loss F T x = 4 := by
    unfold loss hits
    rw [empty,h.size',card_empty]
  have low : (loss F T x - lack F R x) ≤ ∑ y ∈ S, (loss F T y - lack F R y) :=
    single_le_sum (f := fun y => loss F T y - lack F R y) (fun _ _ => Nat.zero_le _) hx
  have bound := low.trans h.refund
  rw [c,show lack F R x = 0 by rw [lack,five,Nat.sub_self],Nat.sub_zero] at bound
  refine ⟨c,bound,?_⟩
  have eq : F.neighborFinset x ∩ R = R :=
    eq_of_subset_of_card_le inter_subset_right (by rw [h.rs]; exact five.symm.le)
  intro i hi
  have inside : i ∈ F.neighborFinset x ∩ R := eq.symm ▸ hi
  exact (F.mem_neighborFinset _ _).mpr ((F.mem_neighborFinset _ _).mp (mem_inter.mp inside).1).symm

lemma Tight.share_cost (h : Tight F X Y R S T)
    {i} (hi : i ∈ R) (five : hits F i T = 5) :
    4 ≤ (∑ x ∈ S, loss F T x) ∧
    ∀ x ∈ F.neighborFinset i ∩ S,
      1 ≤ loss F T x ∧ 3 + loss F T x ≤ ∑ z ∈ S, loss F T z := by
  let B := F.neighborFinset i ∩ S
  have bs : B ⊆ S := inter_subset_right
  have big : 4 ≤ B.card := (h.row i hi).1
  have pay (x) (hx : x ∈ B) : 1 ≤ loss F T x := by
    have := h.swap.outside ((F.mem_neighborFinset _ _).mp (mem_inter.mp hx).1)
    omega
  have high : (∑ x ∈ B, loss F T x) ≤ ∑ x ∈ S, loss F T x :=
    sum_le_sum_of_subset_of_nonneg bs fun _ _ _ => Nat.zero_le _
  constructor
  · have a : (∑ _x ∈ B, 1) ≤ ∑ x ∈ B, loss F T x := sum_le_sum pay
    rw [sum_const,smul_eq_mul] at a
    omega
  intro x hx
  have mem : x ∈ B := hx
  have a : (∑ _z ∈ B.erase x, 1) ≤ ∑ z ∈ B.erase x, loss F T z :=
    sum_le_sum fun z hz => pay z (mem_erase.mp hz).2
  rw [sum_const,smul_eq_mul,card_erase_of_mem mem] at a
  rw [← add_sum_erase _ _ mem] at high
  exact ⟨pay x hx,by omega⟩

lemma Grid.has_five (h : Grid F X Y R S T)
    (pos : 1 ≤ excess F S R) : ∃ i ∈ R, hits F i S = 5 := by
  by_contra! deny
  have cap : (∑ i ∈ R, hits F i S) ≤ ∑ _i ∈ R, 4 :=
    sum_le_sum fun i hi => by
      have := h.width i hi
      have := deny i hi
      omega
  rw [h.rows,sum_const,smul_eq_mul,h.rs] at cap
  omega

lemma Tight.limited (h : Tight F X Y R S T) (x) (hx : x ∈ S) : hits F x R ≤ 4 := by
  by_contra! big
  have cap := (hits_le F x R).trans_eq h.rs
  obtain ⟨debt,exp,univ'⟩ := h.universal hx (by omega)
  have bound := h.outlay.2
  have none : excess F T R = 0 := by
    by_contra! pos
    obtain ⟨i,hi,five⟩ := h.flip.has_five (by omega)
    have := ((h.share_cost hi five).2 x (mem_inter.mpr ⟨univ' i hi,hx⟩)).2
    omega
  let V := T.filter fun y => loss F S y = 0
  have vt : V ⊆ T := filter_subset _ _
  have cost : T.card ≤ V.card + ∑ y ∈ T, loss F S y := h.swap.zeros T (Subset.refl _)
  rw [h.size',h.outlay.1] at cost
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < V.card by omega)
  obtain ⟨i,hi,iy⟩ := h.flip.sees (vt hy)
  have eq : loss F S y = 0 := (mem_filter.mp hy).2
  have see := h.outside iy
  obtain ⟨total,rest⟩ := h.only_short exp hi (by omega)
  have mx := h.max
  have cnt := h.sum_loss
  have small : (∑ x ∈ S, loss F T x) ≤ 5 := by omega
  have solo (z) (hz : z ∈ V) : exclusive F R i z := by
    intro j hj jz
    by_contra ne
    have := h.outside jz
    have dz : loss F S z = 0 := (mem_filter.mp hz).2
    have row := rest j hj ne
    omega
  have := h.swap.private_bound small hi V vt solo
  omega

lemma Tight.lower (h : Tight F X Y R S T) {U : Finset (Fin 23)} (sub : U ⊆ S) :
    (∑ x ∈ U, loss F T x) ≤ ∑ x ∈ U, loss F T x * lack F R x := by
  refine sum_le_sum fun x hx => ?_
  have el : 1 ≤ lack F R x := by
    have := h.limited x (sub hx)
    unfold lack
    omega
  simpa only [mul_one] using Nat.mul_le_mul_left (loss F T x) el

lemma Tight.expensive (h : Tight F X Y R S T) :
    (∑ x ∈ S, loss F T x) ≤ price F S T R ∧
    excess F S R + excess F T R ≤ 3 ∧ (∑ x ∈ S, loss F T x) ≤ 4 := by
  have a : (∑ x ∈ S, loss F T x) ≤ price F S T R := h.lower (Subset.refl _)
  have b : (∑ y ∈ T, loss F S y) ≤ price F T S R := h.swap.lower (Subset.refl _)
  rw [h.outlay.1] at b
  have c := h.fees
  have d := h.max
  have e := h.sum_loss
  omega

lemma Tight.paid (h : Tight F X Y R S T)
    (full : 4 ≤ ∑ x ∈ S, loss F T x) {x} (hx : x ∈ S)
    (one : loss F T x = 1) : hits F x R = 4 := by
  have a := h.expensive.1
  have b := h.swap.expensive.1
  rw [h.outlay.1] at b
  have c := h.fees
  have d := h.max
  have e := h.sum_loss
  have f := h.expensive.2
  have eq : price F S T R = ∑ z ∈ S, loss F T z := by omega
  unfold price at eq
  rw [← add_sum_erase _ _ hx,← add_sum_erase _ (loss F T) hx,one,one_mul] at eq
  have cut := h.lower (erase_subset x S)
  have small : lack F R x ≤ 1 := by omega
  have le := h.limited x hx
  unfold lack at small
  omega

lemma Tight.no_triple (h : Tight F X Y R S T) {x}
    (four : hits F x R = 4) : hits F x T ≤ 2 := by
  have one : (R \ F.neighborFinset x).card = 1 := by
    have c := card_sdiff_add_card_inter R (F.neighborFinset x)
    rw [inter_comm,h.rs] at c
    unfold hits at four
    omega
  obtain ⟨i,ei⟩ := card_eq_one.mp one
  have ir := (mem_sdiff.mp (show i ∈ R \ F.neighborFinset x by rw [ei]; simp)).1
  have solo (y) (hy : y ∈ F.neighborFinset x ∩ T) : exclusive F R i y := by
    intro j hj jy
    have m : j ∈ R \ F.neighborFinset x := mem_sdiff.mpr ⟨hj,fun xj =>
      independent_neighbors F h.tf x j xj y (mem_inter.mp hy).1 jy⟩
    rwa [ei,mem_singleton] at m
  exact h.swap.private_bound (h.expensive.2.2.trans (by decide)) ir _
    inter_subset_right solo

lemma Tight.flat (h : Tight F X Y R S T) {i} (hi : i ∈ R) : hits F i T = 4 := by
  by_contra deny
  have maxT := h.flip.width i hi
  have minT := (h.flip.row i hi).1
  obtain ⟨debt,charged⟩ := h.share_cost hi (by omega)
  obtain ⟨x,hx⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 4) (h.row i hi).1)
  have xs : x ∈ S := (mem_inter.mp hx).2
  obtain ⟨one,two⟩ := charged x hx
  have small := h.expensive.2.2
  have four := h.paid debt xs (show loss F T x = 1 by omega)
  have too := h.no_triple four
  have exactOne : loss F T x = 1 := by omega
  unfold loss at exactOne
  rw [h.size'] at exactOne
  omega

lemma Tight.poor (h : Tight F X Y R S T) : excess F S R = 0 := by
  have eq : (∑ i ∈ R, hits F i S) = ∑ _i ∈ R, 4 :=
    sum_congr rfl fun _ hi => h.swap.flat hi
  rw [h.rows,sum_const,smul_eq_mul,h.rs] at eq
  omega

lemma Tight.tiny (h : Tight F X Y R S T) : (∑ x ∈ S, loss F T x) ≤ 1 := by
  have a := h.max
  rw [h.poor,h.swap.poor] at a
  have b := h.sum_loss
  omega

lemma Tight.point (h : Tight F X Y R S T) {x} (hx : x ∈ S) : loss F T x ≤ 1 :=
  le_trans (single_le_sum (f := loss F T) (fun _ _ => Nat.zero_le _) hx) h.tiny

lemma Tight.clean (h : Tight F X Y R S T)
    {U : Finset (Fin 23)} (sub : U ⊆ S) (large : 2 ≤ U.card) :
    ∃ x ∈ U, loss F T x = 0 := by
  have c := h.zeros U sub
  have := h.tiny
  have p : 0 < (U.filter fun x => loss F T x = 0).card := by omega
  obtain ⟨x,hx⟩ := card_pos.mp p
  exact ⟨x,mem_filter.mp hx⟩

/- Once every exterior vertex sees exactly four vertices on each
   side, any overlapping pair of supports must be identical. -/
lemma Tight.common (h : Tight F X Y R S T) {i j} (hi : i ∈ R) (hj : j ∈ R)
    (many : 2 ≤ ((F.neighborFinset i ∩ T) ∩ (F.neighborFinset j ∩ T)).card) :
    F.neighborFinset i ∩ S = F.neighborFinset j ∩ S := by
  obtain ⟨y,hy,zero⟩ := h.swap.clean (Subset.trans inter_subset_left inter_subset_right) many
  obtain ⟨yi,yj⟩ := mem_inter.mp hy
  have bound := h.shared ((F.mem_neighborFinset i y).mp (mem_inter.mp yi).1)
    ((F.mem_neighborFinset j y).mp (mem_inter.mp yj).1)
  have a : (F.neighborFinset i ∩ S).card = 4 := h.swap.flat hi
  have b : (F.neighborFinset j ∩ S).card = 4 := h.swap.flat hj
  have eq : F.neighborFinset i ∩ S =
      (F.neighborFinset i ∩ S) ∪ (F.neighborFinset j ∩ S) :=
    eq_of_subset_of_card_le subset_union_left (by omega)
  exact eq.trans (eq_of_subset_of_card_le subset_union_right (by omega)).symm

lemma Tight.matching (h : Tight F X Y R S T) {i j} (hi : i ∈ R) (hj : j ∈ R)
    {x} (hx : x ∈ S) (ix : F.Adj i x) (jx : F.Adj j x) :
    F.neighborFinset i ∩ S = F.neighborFinset j ∩ S ∧
    F.neighborFinset i ∩ T = F.neighborFinset j ∩ T := by
  have a : (F.neighborFinset i ∩ T).card = 4 := h.flat hi
  have b : (F.neighborFinset j ∩ T).card = 4 := h.flat hj
  have c := card_union_add_card_inter (F.neighborFinset i ∩ T) (F.neighborFinset j ∩ T)
  have d := h.swap.shared ix jx
  have p := h.point hx
  have eq := h.common hi hj (by omega)
  refine ⟨eq,h.swap.common hi hj ?_⟩
  rw [← eq,inter_eq_left.mpr (Subset.refl (F.neighborFinset i ∩ S))]
  have z : (F.neighborFinset i ∩ S).card = 4 := h.swap.flat hi
  omega

lemma Tight.full_row (h : Tight F X Y R S T) {i} (hi : i ∈ R) :
    F.neighborFinset i = (F.neighborFinset i ∩ S) ∪ (F.neighborFinset i ∩ T) := by
  rw [h.cover hi,h.flip.cover hi,← inter_union_distrib_left]
  refine Eq.symm (inter_eq_left.mpr ?_)
  intro x hx
  by_contra n
  exact h.ri i hi x (h.rest ▸ mem_compl.mpr n) ((F.mem_neighborFinset i x).mp hx)

lemma Tight.degree (h : Tight F X Y R S T) {i} (hi : i ∈ R) :
    (F.neighborFinset i).card = 8 := by
  have dis := h.dis.mono h.sub h.flip.sub
  rw [h.full_row hi,card_union_of_disjoint (dis.mono inter_subset_right inter_subset_right)]
  exact congrArg₂ Nat.add (h.swap.flat hi) (h.flat hi)

lemma Tight.identical (h : Tight F X Y R S T) {i j} (hi : i ∈ R) (hj : j ∈ R)
    {x} (ix : x ∈ F.neighborFinset i) (jx : x ∈ F.neighborFinset j) :
    F.neighborFinset i = F.neighborFinset j := by
  have a := (F.mem_neighborFinset i x).mp ix
  have b := (F.mem_neighborFinset j x).mp jx
  rw [h.full_row hi] at ix
  rw [h.full_row hi,h.full_row hj]
  rcases mem_union.mp ix with u|u
  · obtain ⟨e,f⟩ := h.matching hi hj (mem_inter.mp u).2 a b
    rw [e,f]
  obtain ⟨f,e⟩ := h.swap.matching hi hj (mem_inter.mp u).2 a b
  rw [e,f]

lemma Tight.exceptions (h : Tight F X Y R S T) {i} (hi : i ∈ R) :
    (R.filter fun j => F.neighborFinset i ≠ F.neighborFinset j).card ≤ 1 := by
  let D := R.filter fun j => F.neighborFinset i ≠ F.neighborFinset j
  have sub : D ⊆ R := filter_subset _ _
  have sep : Disjoint (F.neighborFinset i) D :=
    disjoint_left.mpr fun x a b => h.ri i hi x (sub b) ((F.mem_neighborFinset _ _).mp a)
  have miss (x) (hx : x ∈ F.neighborFinset i) (j) (hj : j ∈ D) (e : F.Adj j x) : False :=
    (mem_filter.mp hj).2 (h.identical hi (sub hj) hx ((F.mem_neighborFinset _ _).mpr e))
  have cap := h.wide (F.neighborFinset i ∪ D) (by
    intro x hx y hy e
    rcases mem_union.mp hx with a|a <;> rcases mem_union.mp hy with b|b
    · exact independent_neighbors F h.tf i x a y b e
    · exact miss x a y b e.symm
    · exact miss y b x a e
    exact h.ri x (sub a) y (sub b) e)
  rw [card_union_of_disjoint sep,h.degree hi] at cap
  change D.card ≤ 1
  omega

lemma Tight.equal (h : Tight F X Y R S T) {i j} (hi : i ∈ R) (hj : j ∈ R) :
    F.neighborFinset i = F.neighborFinset j := by
  by_contra deny
  let A := R.filter fun x => F.neighborFinset i ≠ F.neighborFinset x
  let B := R.filter fun x => F.neighborFinset j ≠ F.neighborFinset x
  have sub : R ⊆ A ∪ B := by
    intro x hx
    by_cases c : F.neighborFinset i = F.neighborFinset x
    · exact mem_union_right _ (mem_filter.mpr ⟨hx,fun e => deny (c.trans e.symm)⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨hx,c⟩)
  have le := (card_le_card sub).trans (card_union_le _ _)
  have a : A.card ≤ 1 := h.exceptions hi
  have b : B.card ≤ 1 := h.exceptions hj
  rw [h.rs] at le
  omega

lemma Tight.absurd (h : Tight F X Y R S T) : False := by
  obtain ⟨i,hi⟩ := card_pos.mp (h.rs.symm ▸ (by decide : 0 < 5) : 0 < R.card)
  have sub : S ⊆ F.neighborFinset i ∩ S := by
    intro x hx
    obtain ⟨j,hj,e⟩ := h.sees hx
    exact mem_inter.mpr ⟨(h.equal hj hi) ▸ ((F.mem_neighborFinset j x).mpr e),hx⟩
  have cap := card_le_card sub
  have small : (F.neighborFinset i ∩ S).card = 4 := h.swap.flat hi
  rw [h.size,small] at cap
  omega

lemma solve : OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro F inst X Y R ind s touch tf lo _ top wide dis er xs ys rs xi yi ri mx my sx ty cut
  have h : Grid F X Y R (touch X) (touch Y) :=
    ⟨tf,lo,top,wide,dis,er,xs,ys,rs,xi,yi,ri,mx,my,rfl,rfl,sx,ty,cut⟩
  exact h.tight.absurd

end FiveOutside

theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := FiveOutside.solve
