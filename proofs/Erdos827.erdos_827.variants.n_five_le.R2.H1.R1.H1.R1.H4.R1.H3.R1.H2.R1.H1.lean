import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R2_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1

/-!
# Compatible clean extensions of a triangle

This proof uses the two-face dichotomy of @SeokhunEom (see below),
the saturated-chord theorem in the R2.H1.R1 reduction and the radius
coloring in the R2 reduction. Sum over the four faces of a quartet
whose triangles have the same radius. Each of the 33 exterior points
extends at least two faces cleanly, giving 66 incidences.
Our compatible extension and counting arguments are shared with the
companion proof of R2.H1.R1.H2.R1.H4.R1.H4.R1.H2.

A clean extension carries
three distinct colors, one for each edge of the original triangle. At
most two points per edge realize a given color. Disjoint color sets
therefore give compatible extensions, and any equal-radius collision
remaining in the five-set must use both new points in one triangle.
-/

namespace Radius827
noncomputable section

open Finset EuclideanGeometry Erdos827
open scoped Classical

def Count : Prop := ∀ {α β : Type} [DecidableEq α] [DecidableEq β]
    (Z : Finset α) (F : α → Finset β),
    (∀ y ∈ Z, (F y).card = 3) → (∀ r, (Z.filter fun y => r ∈ F y).card ≤ 6) →
    16 * Z.card ≤ 228 + ∑ y ∈ Z, (Z.filter fun z => z ≠ y ∧ Disjoint (F y) (F z)).card

def clean (X T : Finset ℝ²) :=
  (X \ T).filter fun y => HasDistinctCircumradii (insert y T)

def colors (c : Finset ℝ² → ℝ) (T : Finset ℝ²) (y : ℝ²) :=
  (T.powersetCard 2).image fun B => c (insert y B)

def compatible (T : Finset ℝ²) (y z : ℝ²) : Prop :=
  z ≠ y ∧ ∀ B ∈ T.powersetCard 2, ∀ C ∈ T.powersetCard 2, ∀ t : ℝ,
    OnCircleOfRadius (insert y B) t → ¬ OnCircleOfRadius (insert z C) t

def collision (T : Finset ℝ²) (y z : ℝ²) : Prop :=
  ∃ U ⊆ insert y (insert z T), ∃ V ⊆ insert y (insert z T),
    U.card = 3 ∧ V.card = 3 ∧ U ≠ V ∧ y ∈ U ∧ z ∈ U ∧
    ∃ t : ℝ, OnCircleOfRadius U t ∧ OnCircleOfRadius V t

def hits (X T : Finset ℝ²) :=
  ∑ y ∈ clean X T, ((clean X T).filter fun z =>
    compatible T y z ∧ collision T y z).card

variable {X T : Finset ℝ²} {y z : ℝ²} {c : Finset ℝ² → ℝ}

lemma clean_mem (hy : y ∈ clean X T) :
    y ∈ X ∧ y ∉ T ∧ HasDistinctCircumradii (insert y T) :=
  ⟨(mem_sdiff.mp (mem_filter.mp hy).1).1,
    (mem_sdiff.mp (mem_filter.mp hy).1).2,(mem_filter.mp hy).2⟩

lemma insert_edge {B : Finset ℝ²} (st : T ⊆ X) (hy : y ∈ clean X T)
    (hb : B ∈ T.powersetCard 2) :
    insert y B ⊆ X ∧ (insert y B).card = 3 ∧ insert y B ⊆ insert y T ∧ y ∉ B := by
  obtain ⟨s,h⟩ := mem_powersetCard.mp hb
  have ny : y ∉ B := fun e => (clean_mem hy).2.1 (s e)
  exact ⟨insert_subset (clean_mem hy).1 (s.trans st),by rw [card_insert_of_notMem ny,h],
    insert_subset_insert y s,ny⟩

lemma three_colors
    (hc : ∀ U ⊆ X, U.card = 3 → ∀ r, c U = r ↔ OnCircleOfRadius U r)
    (st : T ⊆ X) (ht : T.card = 3) (hy : y ∈ clean X T) :
    (colors c T y).card = 3 := by
  unfold colors
  rw [card_image_of_injOn,card_powersetCard,ht]
  · decide
  intro B hB C hC eq
  obtain ⟨sb,cb,ib,nb⟩ := insert_edge st hy hB
  obtain ⟨sc,cc,ic,nc⟩ := insert_edge st hy hC
  have e : insert y B = insert y C := by
    by_contra hne
    exact (clean_mem hy).2.2 _ ib _ ic cb cc hne _ ((hc _ sb cb _).mp eq) ((hc _ sc cc _).mp rfl)
  simpa only [erase_insert nb,erase_insert nc] using congrArg (fun S => S.erase y) e

lemma six_extensions
    (hd : ∀ B ⊆ X, B.card = 2 → ∀ r, ((X \ B).filter fun z => c (insert z B) = r).card ≤ 2)
    (st : T ⊆ X) (ht : T.card = 3) (r : ℝ) :
    ((clean X T).filter fun y => r ∈ colors c T y).card ≤ 6 := by
  let D (B : Finset ℝ²) := (X \ B).filter fun y => c (insert y B) = r
  have sub : ((clean X T).filter fun y => r ∈ colors c T y) ⊆ (T.powersetCard 2).biUnion D := by
    intro y hy
    obtain ⟨hy,hr⟩ := mem_filter.mp hy
    obtain ⟨B,hB,e⟩ := mem_image.mp hr
    exact mem_biUnion.mpr ⟨B,hB,mem_filter.mpr ⟨mem_sdiff.mpr
      ⟨(clean_mem hy).1,(insert_edge st hy hB).2.2.2⟩,e⟩⟩
  calc
    _ ≤ _ := card_le_card sub
    _ ≤ ∑ B ∈ T.powersetCard 2, (D B).card := card_biUnion_le
    _ ≤ ∑ _B ∈ T.powersetCard 2, 2 := by
      apply sum_le_sum
      intro B hB
      obtain ⟨s,h⟩ := mem_powersetCard.mp hB
      exact hd B (s.trans st) h r
    _ = 6 := by rw [sum_const,card_powersetCard,ht]; decide

lemma compatible_of_disjoint
    (hc : ∀ U ⊆ X, U.card = 3 → ∀ r, c U = r ↔ OnCircleOfRadius U r)
    (st : T ⊆ X) (hy : y ∈ clean X T) (hz : z ∈ clean X T)
    (ne : z ≠ y) (d : Disjoint (colors c T y) (colors c T z)) :
    compatible T y z := by
  refine ⟨ne,?_⟩
  intro B hB C hC t a b
  obtain ⟨sb,cb,_⟩ := insert_edge st hy hB
  obtain ⟨sc,cc,_⟩ := insert_edge st hz hC
  exact disjoint_left.mp d
    (mem_image.mpr ⟨B,hB,(hc _ sb cb t).mpr a⟩)
    (mem_image.mpr ⟨C,hC,(hc _ sc cc t).mpr b⟩)

lemma omit_point {A B : Finset ℝ²} {p : ℝ²} (h : A ⊆ insert p B) (np : p ∉ A) :
    A ⊆ B := by
  intro w hw
  rcases mem_insert.mp (h hw) with rfl|k
  · exact False.elim (np hw)
  · exact k

lemma as_edge {A : Finset ℝ²} {p : ℝ²} (h : A ⊆ insert p T) (hp : p ∈ A) (s : A.card = 3) :
    A.erase p ∈ T.powersetCard 2 := by
  refine mem_powersetCard.mpr ⟨omit_point ((erase_subset p A).trans h) (notMem_erase p A),?_⟩
  rw [card_erase_of_mem hp,s]

lemma collision_of_compatible
    (no : ¬ ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y)
    (st : T ⊆ X) (ht : T.card = 3) (hy : y ∈ clean X T) (hz : z ∈ clean X T)
    (ap : compatible T y z) : collision T y z := by
  obtain ⟨my,ny,dy⟩ := clean_mem hy
  obtain ⟨mz,nz,dz⟩ := clean_mem hz
  have yz := ap.1.symm
  by_contra bad
  apply no
  refine ⟨insert y (insert z T),insert_subset my (insert_subset mz st),?_,?_⟩
  · rw [card_insert_of_notMem (by simp [yz,ny]),card_insert_of_notMem nz,ht]
  intro U hu V hv cu cv ne t a b
  have hu' : U ⊆ insert z (insert y T) := by rwa [insert_comm]
  have hv' : V ⊆ insert z (insert y T) := by rwa [insert_comm]
  have one_y : y ∈ U ∨ y ∈ V := by
    by_contra! e
    exact dz _ (omit_point hu e.1) _ (omit_point hv e.2) cu cv ne t a b
  have one_z : z ∈ U ∨ z ∈ V := by
    by_contra! e
    exact dy _ (omit_point hu' e.1) _ (omit_point hv' e.2) cu cv ne t a b
  have nn : ¬ (y ∈ U ∧ z ∈ U) := fun e =>
    bad ⟨U,hu,V,hv,cu,cv,ne,e.1,e.2,t,a,b⟩
  have nn' : ¬ (y ∈ V ∧ z ∈ V) := fun e =>
    bad ⟨V,hv,U,hu,cv,cu,ne.symm,e.1,e.2,t,b,a⟩
  rcases one_y with yu|yv
  · have nu : z ∉ U := fun e => nn ⟨yu,e⟩
    have zv := one_z.resolve_left nu
    have nv : y ∉ V := fun e => nn' ⟨e,zv⟩
    exact ap.2 _ (as_edge (omit_point hu' nu) yu cu) _ (as_edge (omit_point hv nv) zv cv) t
      (by rwa [insert_erase yu]) (by rwa [insert_erase zv])
  · have nv : z ∉ V := fun e => nn' ⟨yv,e⟩
    have zu := one_z.resolve_right nv
    have nu : y ∉ U := fun e => nn ⟨e,zu⟩
    exact ap.2 _ (as_edge (omit_point hv' nv) yv cv) _ (as_edge (omit_point hu nu) zu cu) t
      (by rwa [insert_erase yv]) (by rwa [insert_erase zu])

lemma hit_count (counting : Count)
    (gp : InGeneralPosition (X : Set ℝ²))
    (no : ¬ ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y)
    (st : T ⊆ X) (ht : T.card = 3) :
    16 * (clean X T).card ≤ 228 + hits X T := by
  obtain ⟨f,hf,hd⟩ := OMA.CircumradiusOverlap.radius_coloring X gp
  apply (counting (clean X T) (colors f T) (fun _ hy => three_colors hf st ht hy)
    (six_extensions hd st ht)).trans
  apply Nat.add_le_add_left
  apply sum_le_sum
  intro y hy
  apply card_le_card
  intro z hz
  obtain ⟨hz,ne,d⟩ := mem_filter.mp hz
  have ap := compatible_of_disjoint hf st hy hz ne d
  exact mem_filter.mpr ⟨hz,ap,collision_of_compatible no st ht hy hz ap⟩


end
end Radius827

namespace Radius827
open Finset
open scoped Classical

private lemma tangent (n a : ℕ) : 2 * a * n ≤ n^2 + a^2 := by
  have h : 2 * (a : ℤ) * n ≤ (n : ℤ)^2 + (a : ℤ)^2 := by
    nlinarith [sq_nonneg ((n : ℤ) - a)]
  exact_mod_cast h

/-- The loss for shared colours, sharpened by repeated pairs of common high colours.
The only rounding issue is the extremal case of eight high colours. -/
private lemma scalar {n m L D c : ℕ} (par : Even c)
    (hcap : 3*n ≤ 6*m + L) (hD : 24*m + 7*L ≤ D + 12*n)
    (h1 : n ^ 2 + D ≤ c + 16*n)
    (h2 : 3 * (n ^ 2 + D) + 12*n ≤ 3 * (c + 16*n) + 2*m*(m-1) + 8*L) :
    16*n ≤ 228 + c := by
  have hL : 3*L ≤ D := by omega
  by_cases hm : m ≤ 7
  · have hb : 2*m*(m-1) ≤ 2*7*6 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2 hm) (by omega)
    have t := tangent n 14
    norm_num at hb t
    omega
  by_cases h8 : m = 8
  · subst m
    have t := tangent n 16
    rw [Nat.even_iff] at par
    norm_num at h2 t
    omega
  by_cases h12 : 12 ≤ m
  · have t := tangent n 22
    norm_num at t
    omega
  have hb : 2*m*(m-1) + 198 ≤ 38*m := by
    have h9 : 9 ≤ m := by omega
    have h11 : m ≤ 11 := by omega
    rw [Nat.mul_sub, mul_one]
    have hu : 2*m*m + 198 ≤ 40*m := by nlinarith
    omega
  have t := tangent n 18
  have t' := tangent n 20
  norm_num at t t'
  omega

private lemma deficit {β : Type} [DecidableEq β] (U : Finset β) (d : β → ℕ)
    (hd : ∀ r, d r ≤ 6) :
    let H := U.filter (fun r => 4 ≤ d r)
    let L := ∑ r ∈ U \ H, d r
    (∑ r ∈ U, d r) ≤ 6*H.card + L ∧
    24*H.card + 7*L ≤ (∑ r ∈ U, d r * (6-d r)) + 4*(∑ r ∈ U, d r) := by
  intro H L
  have hH : H ⊆ U := filter_subset _ _
  have highCap : ∑ r ∈ H, d r ≤ 6*H.card := by
    simpa [Nat.mul_comm] using
      (sum_le_sum (s := H) (f := d) (g := fun _ => 6) (fun r _ => hd r))
  have high : 24*H.card ≤ (∑ r ∈ H, d r * (6-d r)) + 4*(∑ r ∈ H, d r) := by
    rw [Finset.mul_sum, ← sum_add_distrib]
    calc
      24 * H.card = ∑ _r ∈ H, 24 := by simp [Nat.mul_comm]
      _ ≤ _ := by
        refine sum_le_sum fun r hr => ?_
        have h4 : 4 ≤ d r := (mem_filter.mp hr).2
        have h := Nat.mul_le_mul_right (6-d r) h4
        omega
  have low : 3*L ≤ ∑ r ∈ U \ H, d r * (6-d r) := by
    unfold L
    rw [Finset.mul_sum]
    refine sum_le_sum fun r hr => ?_
    have h3 : d r < 4 := lt_of_not_ge fun e =>
      (mem_sdiff.mp hr).2 (mem_filter.mpr ⟨(mem_sdiff.mp hr).1, e⟩)
    rw [Nat.mul_comm 3]
    exact Nat.mul_le_mul_left _ (by omega)
  rw [← sum_sdiff hH (f := d), ← sum_sdiff hH (f := fun r => d r * (6-d r))]
  unfold L at *
  constructor <;> omega

theorem finish {α β : Type} [DecidableEq α] [DecidableEq β]
    (Z : Finset α) (F : α → Finset β) (h3 : ∀ y ∈ Z, (F y).card = 3)
    (hd : ∀ r, (Z.filter fun y => r ∈ F y).card ≤ 6) (c : ℕ) (par : Even c) :
    let U := Z.biUnion F
    let d := fun r => (Z.filter fun y => r ∈ F y).card
    let D := ∑ r ∈ U, d r * (6 - d r)
    let H := U.filter (fun r => 4 ≤ d r)
    let m := H.card
    let L := ∑ r ∈ U \ H, d r
    Z.card ^ 2 + D ≤ c + 16 * Z.card →
    3 * (Z.card ^ 2 + D) + 12 * Z.card ≤ 3 * (c + 16 * Z.card) + 2*m*(m - 1) + 8*L →
    16 * Z.card ≤ 228 + c := by
  intro U d D H m L h1 h2
  have total : (∑ r ∈ U, d r) = 3 * Z.card := by
    unfold d
    simp_rw [Finset.card_filter]
    rw [sum_comm]
    calc
      _ = ∑ _y ∈ Z, 3 := by
        refine sum_congr rfl fun y hy => ?_
        rw [← Finset.card_filter, filter_mem_eq_inter,
          inter_eq_right.mpr (show F y ⊆ U from subset_biUnion_of_mem F hy), h3 y hy]
      _ = 3 * Z.card := by simp [Nat.mul_comm]
  obtain ⟨hu,hl⟩ := deficit U d hd
  rw [total] at hu hl
  exact scalar par hu (by rw [← Nat.mul_assoc 4] at hl; exact hl) h1 h2

end Radius827

namespace Radius827
open Finset
open scoped Classical
variable {α β : Type} [DecidableEq α] [DecidableEq β]

private theorem parityPairs (Z : Finset α) (F : α → Finset β) :
    Even (∑ y ∈ Z, (Z.filter fun z => z ≠ y ∧ Disjoint (F y) (F z)).card) := by
  let f (y z : α) : ℕ := if z ≠ y ∧ Disjoint (F y) (F z) then 1 else 0
  have flip (y z : α) : f y z = f z y := by
    unfold f
    exact if_congr (and_congr ne_comm disjoint_comm) rfl rfl
  simp_rw [card_filter]
  change Even (∑ y ∈ Z, ∑ z ∈ Z, f y z)
  induction Z using Finset.induction_on with
  | empty => simp
  | @insert a Z ha ih =>
    rw [sum_insert ha, sum_insert ha]
    simp_rw [sum_insert ha, sum_add_distrib]
    have dd : f a a = 0 := by simp [f]
    have eq := sum_congr (s₁:=Z) rfl (fun z _ => flip z a)
    rw [dd, zero_add, eq, ← add_assoc]
    exact Even.add ⟨_, rfl⟩ ih

omit [DecidableEq α] in
private theorem incid (Z : Finset α) (F : α → Finset β) (U : Finset β) :
    (∑ r ∈ U, (Z.filter fun y => r ∈ F y).card) =
      ∑ y ∈ Z, (F y ∩ U).card := by
  simp_rw [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [inter_comm, ← filter_mem_eq_inter, card_filter]

omit [DecidableEq α] in
private theorem overlap (Z : Finset α) (F : α → Finset β) (U : Finset β)
    (sub : ∀ y ∈ Z, F y ⊆ U) :
    (∑ y ∈ Z, ∑ z ∈ Z, (F y ∩ F z).card) =
      ∑ r ∈ U, (Z.filter fun y => r ∈ F y).card ^ 2 := by
  have expand (y : α) (hy : y ∈ Z) (z : α) : (F y ∩ F z).card =
      ∑ r ∈ U, (if r ∈ F y then 1 else 0) * (if r ∈ F z then 1 else 0) := by
    have e : F y ∩ F z = U.filter (fun r => r ∈ F y ∧ r ∈ F z) := by
      ext r
      simp only [mem_inter, mem_filter]
      exact ⟨fun h => ⟨sub y hy h.1,h⟩, And.right⟩
    rw [e, card_filter]
    apply sum_congr rfl
    intro r _
    by_cases hy' : r ∈ F y <;> by_cases hz' : r ∈ F z <;> simp [hy',hz']
  calc
    _ = ∑ y ∈ Z, ∑ z ∈ Z, ∑ r ∈ U, (if r ∈ F y then 1 else 0) * (if r ∈ F z then 1 else 0) :=
      sum_congr rfl fun y hy => sum_congr rfl fun z _ => expand y hy z
    _ = _ := by
      simp_rw [sum_comm (s := Z) (t := U)]
      simp_rw [← mul_sum, ← sum_mul, card_filter, sq]

/- Count ordered pairs of disjoint triples, using incidences of colours and
of ordered pairs of colours of degree at least four. -/
set_option maxHeartbeats 1300000 in
theorem count (Z : Finset α) (F : α → Finset β)
    (h3 : ∀ y ∈ Z, (F y).card = 3) (hd : ∀ r, (Z.filter fun y => r ∈ F y).card ≤ 6) :
    16 * Z.card ≤ 228 + ∑ y ∈ Z, (Z.filter fun z => z ≠ y ∧ Disjoint (F y) (F z)).card := by
  let U := Z.biUnion F
  let d := fun r => (Z.filter fun y => r ∈ F y).card
  let D := ∑ r ∈ U, d r * (6 - d r)
  let H := U.filter (fun r => 4 ≤ d r)
  let L := ∑ r ∈ U \ H, d r
  let P := fun y => (F y ∩ H).offDiag
  let b := fun r => (Z.filter fun y => r ∈ P y).card
  let c := ∑ y ∈ Z, (Z.filter fun z => z ≠ y ∧ Disjoint (F y) (F z)).card
  have sf (y) (hy : y ∈ Z) : F y ⊆ U := subset_biUnion_of_mem F hy
  have sp (y) (_ : y ∈ Z) : P y ⊆ H.offDiag := offDiag_mono inter_subset_right
  have mass : (∑ r ∈ U, d r) = Z.card * 3 := by
    rw [show (∑ r ∈ U, d r) = _ from incid Z F U]
    exact sum_const_nat fun y hy => by rw [inter_eq_left.mpr (sf y hy), h3 y hy]
  have balance : (∑ r ∈ U, d r ^ 2) + D = 18 * Z.card := by
    unfold D
    rw [← sum_add_distrib]
    calc
      _ = ∑ r ∈ U, 6 * d r := by
        refine sum_congr rfl fun r _ => ?_
        have hr : d r ≤ 6 := hd r
        nlinarith [Nat.sub_add_cancel hr]
      _ = _ := by rw [← mul_sum, mass]; ring
  have floorP : 6 * Z.card ≤ (∑ r ∈ H.offDiag, b r) + 4 * L := by
    unfold L b d
    rw [incid, incid, mul_sum, ← sum_add_distrib]
    calc
      _ = ∑ _y ∈ Z, 6 := by simp [Nat.mul_comm]
      _ ≤ _ := by
        refine sum_le_sum fun y hy => ?_
        rw [inter_eq_left.mpr (sp y hy)]
        have t : F y ∩ (U \ H) = F y \ H := by
          ext r
          simp only [mem_inter, mem_sdiff]
          exact ⟨fun a => ⟨a.1,a.2.2⟩, fun a => ⟨a.1,sf y hy a.1,a.2⟩⟩
        rw [t, show P y = (F y ∩ H).offDiag from rfl, offDiag_card]
        have g := card_sdiff_add_card_inter (F y) H
        rw [h3 y hy] at g
        have m : (F y ∩ H).card ≤ 3 := by omega
        interval_cases q : (F y ∩ H).card <;> omega
  have pairs : 3 * (∑ r ∈ H.offDiag, b r) ≤
      (∑ r ∈ H.offDiag, b r ^ 2) + 2 * H.card * (H.card - 1) := by
    have eq : 2 * H.card * (H.card - 1) = ∑ _r ∈ H.offDiag, 2 := by
      rw [sum_const, smul_eq_mul, offDiag_card, mul_assoc, Nat.mul_sub, mul_one, mul_comm 2]
    rw [eq, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun r _ => ?_
    by_cases g : b r < 2
    · interval_cases q : b r <;> norm_num
    nlinarith
  let hit (y z : α) : ℕ := if z ≠ y ∧ Disjoint (F y) (F z) then 1 else 0
  have cross (y : α) (hy : y ∈ Z) (z : α) :
      3 + (P y ∩ P z).card + (if z = y then 6 else 0) ≤
        3 * (F y ∩ F z).card + 3 * hit y z + (if z = y then (P y).card else 0) := by
    by_cases he : z = y
    · subst z
      simp [hit,h3 y hy]
      omega
    have cap : (P y ∩ P z).card ≤ (F y ∩ F z).card * (F y ∩ F z).card - (F y ∩ F z).card := by
      unfold P
      rw [← offDiag_inter, ← offDiag_card]
      exact card_le_card (offDiag_mono (inter_subset_inter inter_subset_left inter_subset_left))
    have g := card_le_card (inter_subset_left (s₁ := F y) (s₂ := F z))
    rw [h3 y hy] at g
    simp only [hit, ne_eq, he, not_false_eq_true, true_and, disjoint_iff_inter_eq_empty, ← card_eq_zero]
    interval_cases q : (F y ∩ F z).card <;> norm_num at cap ⊢ <;> omega
  have total := sum_le_sum (s:=Z) fun y hy => sum_le_sum (s:=Z) fun z _ => cross y hy z
  have cc : (∑ y ∈ Z, ∑ z ∈ Z, hit y z) = c := by unfold c hit; simp_rw [card_filter]
  have i6 (y : α) (hy : y ∈ Z) : (∑ z ∈ Z, if z = y then 6 else 0) = 6 := by simp [hy]
  have ip (y : α) (hy : y ∈ Z) :
      (∑ z ∈ Z, if z = y then (P y).card else 0) = (P y).card := by simp [hy]
  have capdiag : (∑ y ∈ Z, (P y).card) = ∑ r ∈ H.offDiag, b r := by
    unfold b
    rw [incid]
    exact sum_congr rfl fun y hy => by rw [inter_eq_left.mpr (sp y hy)]
  simp only [sum_add_distrib, ← mul_sum] at total
  rw [overlap Z F U sf, overlap Z P H.offDiag sp, cc, sum_const_nat i6,
    sum_congr rfl ip, capdiag] at total
  have const : (∑ _y ∈ Z, ∑ _z ∈ Z, 3) = Z.card^2 * 3 := by simp [sq,mul_assoc]
  rw [const] at total
  change Z.card^2 * 3 + (∑ r ∈ H.offDiag, b r ^ 2) + Z.card * 6 ≤
      3 * (∑ r ∈ U, d r ^ 2) + 3 * c + (∑ r ∈ H.offDiag, b r) at total
  apply finish Z F h3 hd c (parityPairs Z F)
  · change Z.card ^ 2 + D ≤ c + 16 * Z.card
    have lo : (∑ r ∈ H.offDiag, b r) ≤ ∑ r ∈ H.offDiag, b r ^ 2 :=
      sum_le_sum fun r _ => Nat.le_self_pow (by decide) (b r)
    omega
  · change 3 * (Z.card ^ 2 + D) + 12 * Z.card ≤ 3 * (c + 16 * Z.card) +
      2 * H.card * (H.card - 1) + 8 * L
    omega

end Radius827

-- Local face argument adapted from the following merged proof.
-- Git blob d712fcd494d7e7561db1dacd9507cee2f4aaaeb5
-- Step Erdos827.erdos_827.variants.n_five_le.R1.H3.R1.H1.R1.H1: hypothesis H1 of reduction Erdos827.erdos_827.variants.n_five_le.R1.H3.R1.H1.R1
-- Credit: @SeokhunEom
-- uses note #136651
-- uses note #2739203
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/19543
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/303124

/-
# A four-point block has either two or four clean extensions at one point

The two-face bound was reported by @aliuyar1234. The split by @jfsagasti
asks for this exact local step. We give a proof using directed chord angles.
For a chord xy let D(x,y) be the unit complex number with twice its argument.
Two triangles xyb, xyc of equal radius give D(x,b)D(x,c) = D(y,b)D(y,c).
This transfers an equality between two edges to the opposite vertex of the
block. A second equality either gives three triangles on a chord or makes
a four-cycle whose alternating center sums force a parallelogram.
-/

namespace Block827
open Erdos827 OMA.CircumradiusOverlap OMA.CircumradiusHyperbola Finset
open EuclideanGeometry
open scoped ComplexConjugate Classical

noncomputable section

abbrev point : ℝ² ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm

def axis (a b : ℝ²) : ℂ :=
  if a = b then 1 else (point a - point b) / conj (point a - point b)

lemma axis_ne (a b : ℝ²) : axis a b ≠ 0 := by
  unfold axis
  split
  · exact one_ne_zero
  · rename_i h
    have hn := sub_ne_zero.mpr (point.injective.ne h)
    exact div_ne_zero hn (by
      intro e
      exact hn ((starRingEnd ℂ).injective (e.trans (map_zero _).symm)))

lemma chord_axis {a x p : ℝ²} (hne : a ≠ x) (h : dist a p = dist x p) :
    axis a x * conj (point x - point p) = -(point a - point p) := by
  have hu : ‖point a - point p‖ = ‖point x - point p‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm, point.dist_map, point.dist_map, h]
  have E : (point a - point p) * conj (point a - point p) =
      (point x - point p) * conj (point x - point p) := by
    rw [Complex.mul_conj', Complex.mul_conj', hu]
  have hn := sub_ne_zero.mpr (point.injective.ne hne)
  have hc : conj (point a - point x) ≠ 0 := by
      intro e
      exact hn ((starRingEnd ℂ).injective (e.trans (map_zero _).symm))
  rw [axis, if_neg hne, div_mul_eq_mul_div, div_eq_iff hc]
  simp only [map_sub] at E ⊢
  linear_combination E

def view (a b x : ℝ²) : ℂ := axis a x / axis b x

lemma view_center {a b x p : ℝ²} (hax : a ≠ x) (hbx : b ≠ x)
    (ha : dist a p = dist x p) (hb : dist b p = dist x p) :
    view a b x * (point b - point p) = point a - point p := by
  have h := chord_axis hax ha
  have k := chord_axis hbx hb
  apply neg_injective
  rw [view, ← mul_neg, ← k, ← h,
    ← mul_assoc, div_mul_cancel₀ _ (axis_ne b x)]

variable {X : Finset ℝ²} {a b c d : ℝ²}

/-- Two equal radii give mutually inverse signed views of their common chord. -/
lemma view_inverse (gn : NoFourConcyclic (X : Set ℝ²))
    (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (hd : d ∈ X)
    (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) (hda : d ≠ a) (hdb : d ≠ b)
    (hcd : c ≠ d) {r : ℝ} (h₁ : OnCircleOfRadius {c,a,b} r)
    (h₂ : OnCircleOfRadius {d,a,b} r) :
    view a b c * view a b d = 1 := by
  obtain ⟨p, hp⟩ := h₁
  obtain ⟨q, hq⟩ := h₂
  have hn : ({c,d,a,b} : Finset ℝ²).card = 4 := by
    simp [hcd, hca, hcb, hda, hdb, hab]
  have hpq := four_mem_ne_centers gn r hc hd ha hb hn hp hq
  have hap := hp a (by simp)
  have hbp := hp b (by simp)
  have hcp := hp c (by simp)
  have haq := hq a (by simp)
  have hbq := hq b (by simp)
  have hdq := hq d (by simp)
  have hs : point a + point b = point p + point q := by
    rw [← map_add, ← map_add, chord_sum hab hpq hap haq hbp hbq]
  have hc' := view_center hca.symm hcb.symm (hap.trans hcp.symm) (hbp.trans hcp.symm)
  have hd' := view_center hda.symm hdb.symm (haq.trans hdq.symm) (hbq.trans hdq.symm)
  have hnq : point b - point q ≠ 0 := sub_ne_zero.mpr (point.injective.ne (by
    rintro rfl
    exact hab (dist_eq_zero.mp (haq.trans (hbq.symm.trans (dist_self _))))))
  apply mul_right_cancel₀ hnq
  rw [mul_assoc, hd', one_mul]
  linear_combination view a b c * hs - hc' - hs

def rest (X : Finset ℝ²) (a b : ℝ²) := (X.erase a).erase b

lemma mem_rest {x : ℝ²} : x ∈ rest X a b ↔ x ≠ b ∧ x ≠ a ∧ x ∈ X := by
  simp only [rest, mem_erase]

lemma axis_norm (a b : ℝ²) : ‖axis a b‖ = 1 := by
  by_cases h : a = b
  · simp [axis, h]
  have hn := sub_ne_zero.mpr (point.injective.ne h)
  rw [axis, if_neg h, norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hn)]

lemma view_norm (a b x : ℝ²) : ‖view a b x‖ = 1 := by
  rw [view, norm_div, axis_norm, axis_norm, div_one]

private theorem exists_radius (gp : InGeneralPosition (X : Set ℝ²))
    {T : Finset ℝ²} (ht : T ⊆ X) (h3 : T.card = 3) : ∃ r, OnCircleOfRadius T r := by
  obtain ⟨f, hf, -⟩ := radius_coloring X gp
  exact ⟨f T, (hf T ht h3 _).mp rfl⟩

lemma view_center_ne (gp : InGeneralPosition (X : Set ℝ²))
    (ha : a ∈ X) (hb : b ∈ X) (hab : a ≠ b) (hc : c ∈ rest X a b) :
    ∃ p : ℝ², OnCircleOfRadius {c,a,b} (dist b p) ∧
        view a b c * (point b - point p) = point a - point p ∧ view a b c ≠ 1 := by
  obtain ⟨hcb,hca,hc'⟩ := mem_rest.mp hc
  obtain ⟨r,p,hp⟩ := exists_radius gp (T := {c,a,b})
    (by simp [insert_subset_iff,hc',ha,hb]) (by simp [hca,hcb,hab])
  have hap := hp a (by simp)
  have hbp := hp b (by simp)
  have hcp := hp c (by simp)
  have v := view_center hca.symm hcb.symm (hap.trans hcp.symm) (hbp.trans hcp.symm)
  refine ⟨p, ⟨p, fun x hx => (hp x hx).trans hbp.symm⟩, v, ?_⟩
  intro e
  rw [e,one_mul] at v
  exact hab (point.injective (sub_left_inj.mp v.symm))

lemma view_radius {p a b c : ℝ²} (h : view a b c * (point b - point p) = point a - point p) :
    ‖view a b c - 1‖ * dist b p = dist a b := by
  rw [← point.dist_map b p, ← point.dist_map a b, dist_eq_norm, dist_eq_norm,
    ← norm_mul, sub_mul, one_mul, h, sub_sub_sub_cancel_right]

theorem same_radius_of_inverse (gp : InGeneralPosition (X : Set ℝ²))
    (ha : a ∈ X) (hb : b ∈ X) (hab : a ≠ b) (hc : c ∈ rest X a b)
    (hd : d ∈ rest X a b) (h : view a b c * view a b d = 1) :
    ∃ r, OnCircleOfRadius {c,a,b} r ∧ OnCircleOfRadius {d,a,b} r := by
  obtain ⟨p,hp,hvp,hne⟩ := view_center_ne gp ha hb hab hc
  obtain ⟨q,hq,hvq,_⟩ := view_center_ne gp ha hb hab hd
  have eq : ‖view a b c - 1‖ = ‖view a b d - 1‖ := by
    rw [← one_mul ‖view a b d - 1‖, ← view_norm a b c, ← norm_mul, mul_sub, h, mul_one,
      norm_sub_rev]
  have e : dist b p = dist b q := by
    apply mul_left_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))
    rw [view_radius hvp, eq, view_radius hvq]
  exact ⟨_,hp,e.symm ▸ hq⟩

lemma inverse_iff (p q x y : ℝ²) :
    view p q x * view p q y = 1 ↔ axis p x * axis p y = axis q x * axis q y := by
  simp only [view, div_mul_div_comm, div_eq_iff (mul_ne_zero (axis_ne q x) (axis_ne q y)), one_mul]

/-- Equalities on the two chords ua and ad propagate to ud. -/
theorem propagate (gp : InGeneralPosition (X : Set ℝ²))
    {u : ℝ²} (hu : u ∈ X) (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (hd : d ∈ X)
    (hua : u ≠ a) (hub : u ≠ b) (huc : u ≠ c) (hud : u ≠ d)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    {s r : ℝ} (hb' : OnCircleOfRadius {b,u,a} s) (hc' : OnCircleOfRadius {c,u,a} s)
    (h₁ : OnCircleOfRadius {b,a,d} r) (h₂ : OnCircleOfRadius {c,a,d} r) :
    ∃ t, OnCircleOfRadius {b,u,d} t ∧ OnCircleOfRadius {c,u,d} t := by
  have h := view_inverse gp.2 hu ha hb hc hua hub.symm hab.symm huc.symm hac.symm hbc hb' hc'
  have k := view_inverse gp.2 ha hd hb hc had hab.symm hbd hac.symm hcd hbc h₁ h₂
  exact same_radius_of_inverse gp hu hd hud (mem_rest.mpr ⟨hbd, hub.symm, hb⟩)
    (mem_rest.mpr ⟨hcd, huc.symm, hc⟩)
    ((inverse_iff ..).mpr (((inverse_iff ..).mp h).trans ((inverse_iff ..).mp k)))

/-- The centers of two different equal-radius triangles on a chord sum
to the sum of its endpoints. -/
private theorem center_sum (h : NoFourConcyclic (X : Set ℝ²))
    (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (hd : d ∈ X)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    {r : ℝ} {p q : ℝ²}
    (ap : dist a p = r) (bp : dist b p = r) (cp : dist c p = r)
    (aq : dist a q = r) (bq : dist b q = r) (dq : dist d q = r) :
    a + b = p + q := by
  refine chord_sum hab (four_mem_ne_centers h r hc hd ha hb ?_ ?_ ?_) ap aq bp bq
  · simp [hcd,hac.symm,hbc.symm,had.symm,hbd.symm,hab]
  all_goals
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption

-- Adapted using the center-sum lemma.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6ca037177030d42d7386d3ee69854eaf28aa996f/proofs/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H2.lean#L2030-L2100 (via LTS Wiki)
theorem four_cycle (gp : InGeneralPosition (X : Set ℝ²))
    {u : ℝ²} (hu : u ∈ X) (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (hd : d ∈ X)
    (hua : u ≠ a) (hub : u ≠ b) (huc : u ≠ c) (hud : u ≠ d)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    {r : ℝ} (uab : OnCircleOfRadius {u,a,b} r) (uac : OnCircleOfRadius {u,a,c} r)
    (udb : OnCircleOfRadius {u,d,b} r) (udc : OnCircleOfRadius {u,d,c} r) : a+d = b+c := by
  obtain ⟨p,hp⟩ := uab
  obtain ⟨q,hq⟩ := uac
  obtain ⟨s,hs⟩ := udb
  obtain ⟨t,ht⟩ := udc
  have A := center_sum gp.2 hu ha hb hc hua hub huc hab hac hbc
    (hp _ (by simp)) (hp _ (by simp)) (hp _ (by simp))
    (hq _ (by simp)) (hq _ (by simp)) (hq _ (by simp))
  have B := center_sum gp.2 hu hb ha hd hub hua hud hab.symm hbd had
    (hp _ (by simp)) (hp _ (by simp)) (hp _ (by simp))
    (hs _ (by simp)) (hs _ (by simp)) (hs _ (by simp))
  have C := center_sum gp.2 hu hc ha hd huc hua hud hac.symm hcd had
    (hq _ (by simp)) (hq _ (by simp)) (hq _ (by simp))
    (ht _ (by simp)) (ht _ (by simp)) (ht _ (by simp))
  have D := center_sum gp.2 hu hd hb hc hud hub huc hbd.symm hcd.symm hbc
    (hs _ (by simp)) (hs _ (by simp)) (hs _ (by simp))
    (ht _ (by simp)) (ht _ (by simp)) (ht _ (by simp))
  apply add_left_cancel (a := u+u)
  calc
    _ = (u+a)+(u+d) := by abel
    _ = (u+b)+(u+c) := by rw [A,B,C,D]; abel
    _ = _ := by abel

-- Use the imported non-parallelogram lemma.
theorem no_parallelogram (gp : InGeneralPosition (X : Set ℝ²))
    (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (hd : d ∈ X)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    {r : ℝ} (abc : OnCircleOfRadius {a,b,c} r) (abd : OnCircleOfRadius {a,b,d} r)
    (acd : OnCircleOfRadius {a,c,d} r) : a+d ≠ b+c := by
  exact eq_radius_four_no_parallelogram gp.2 ha hd hb hc
    (by simp [had,hab,hac,hbd.symm,hcd.symm,hbc])
    (by rwa [pair_comm d b]) (by rwa [pair_comm d c]) abc

variable {K : Finset ℝ²} {u : ℝ²} {r : ℝ} {f : Finset ℝ² → ℝ}

structure Block (K : Finset ℝ²) (u : ℝ²) (r : ℝ) (f : Finset ℝ² → ℝ) : Prop where
  outside : u ∉ K
  gp : InGeneralPosition (↑(insert u K) : Set ℝ²)
  same : ∀ T ⊆ K, T.card = 3 → OnCircleOfRadius T r
  sat : ∀ B ⊆ K, B.card = 2 → ¬ OnCircleOfRadius (insert u B) r
  color : ∀ T ⊆ insert u K, T.card = 3 → ∀ s, f T = s ↔ OnCircleOfRadius T s
  bound : ∀ B ⊆ insert u K, B.card = 2 → ∀ s,
    (((insert u K) \ B).filter fun x => f (insert x B) = s).card ≤ 2

lemma Block.ne (h : Block K u r f) (ha : a ∈ K) : u ≠ a := by
  rintro rfl
  exact h.outside ha

lemma Block.edge (h : Block K u r f) (ha : a ∈ K) (hb : b ∈ K) (hab : a ≠ b) (s : ℝ) :
    f {u,a,b} = s ↔ OnCircleOfRadius {u,a,b} s := by
  exact h.color _ (insert_subset (mem_insert_self ..) (Subset.trans
    (by simp [insert_subset_iff, ha, hb] : ({a,b} : Finset ℝ²) ⊆ K) (subset_insert ..)))
    (by simp [h.ne ha, h.ne hb, hab]) s

lemma Block.off (h : Block K u r f) (ha : a ∈ K) (hb : b ∈ K) (hab : a ≠ b) :
    f {u,a,b} ≠ r :=
  fun e => h.sat _ (by simp [insert_subset_iff,ha,hb]) (card_pair hab) ((h.edge ha hb hab r).mp e)

lemma rotate (x y z : ℝ²) : ({z,x,y} : Finset ℝ²) = {x,y,z} := by
  rw [insert_comm z x, pair_comm z y]

lemma Block.passes (h : Block K u r f) (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K) (hd : d ∈ K)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (e : f {u,a,b} = f {u,a,c}) : f {u,d,b} = f {u,d,c} := by
  have p := (h.edge ha hb hab _).mp e
  have q := (h.edge ha hc hac _).mp rfl
  rw [← rotate] at p
  conv at q => arg 1; rw [← rotate]
  obtain ⟨s,hb',hc'⟩ := propagate h.gp (mem_insert_self ..) (mem_insert_of_mem ha)
    (mem_insert_of_mem hb) (mem_insert_of_mem hc) (mem_insert_of_mem hd)
    (h.ne ha) (h.ne hb) (h.ne hc) (h.ne hd) hab hac had hbc hbd hcd p q
    (h.same _ (by simp [insert_subset_iff,hb,ha,hd]) (by simp [hab.symm,hbd,had]))
    (h.same _ (by simp [insert_subset_iff,hc,ha,hd]) (by simp [hac.symm,hcd,had]))
  rw [rotate] at hb' hc'
  exact ((h.edge hd hb hbd.symm s).mpr hb').trans ((h.edge hd hc hcd.symm s).mpr hc').symm

lemma Block.third (h : Block K u r f) (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K) (hd : d ∈ K)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (e : f {u,a,b} = f {u,a,c}) : f {u,a,b} ≠ f {u,a,d} := by
  intro eq
  have bound := h.bound {u,a} (insert_subset (mem_insert_self ..)
    (singleton_subset_iff.mpr (mem_insert_of_mem ha))) (card_pair (h.ne ha)) (f {u,a,b})
  have mem (x : ℝ²) (hx : x ∈ K) (hax : a ≠ x) (ex : f {u,a,b} = f {u,a,x}) :
      x ∈ (((insert u K) \ {u,a}).filter fun z => f (insert z {u,a}) = f {u,a,b}) :=
    mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_insert_of_mem hx,
      by simp [(h.ne hx).symm, hax.symm]⟩, by rw [rotate, ex]⟩
  exact (not_lt.mpr bound) (two_lt_card_iff.mpr
    ⟨b,c,d,mem b hb hab rfl,mem c hc hac e,mem d hd had eq,hbc,hbd,hcd⟩)

lemma Block.opposite (h : Block K u r f)
    (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K) (hd : d ∈ K)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (e : f {u,a,b} = f {u,a,c}) (e' : f {u,d,b} = f {u,d,c}) : f {u,a,b} ≠ f {u,d,b} := by
  intro eq
  have par := four_cycle h.gp (mem_insert_self ..) (mem_insert_of_mem ha) (mem_insert_of_mem hb)
    (mem_insert_of_mem hc) (mem_insert_of_mem hd) (h.ne ha) (h.ne hb) (h.ne hc) (h.ne hd)
    hab hac had hbc hbd hcd ((h.edge ha hb hab _).mp rfl) ((h.edge ha hc hac _).mp e.symm)
    ((h.edge hd hb hbd.symm _).mp eq.symm) ((h.edge hd hc hcd.symm _).mp (eq.trans e').symm)
  apply no_parallelogram h.gp (mem_insert_of_mem ha) (mem_insert_of_mem hb)
    (mem_insert_of_mem hc) (mem_insert_of_mem hd) hab hac had hbc hbd hcd
    (h.same _ (by simp [insert_subset_iff,ha,hb,hc]) (by simp [hab,hac,hbc]))
    (h.same _ (by simp [insert_subset_iff,ha,hb,hd]) (by simp [hab,had,hbd]))
    (h.same _ (by simp [insert_subset_iff,ha,hc,hd]) (by simp [hac,had,hcd])) par

lemma subface (hua : u ≠ a) (hub : u ≠ b) (hab : a ≠ b)
    {T : Finset ℝ²} (h : T ⊆ ({u,a,b,c} : Finset ℝ²)) (h3 : T.card = 3) :
    T = {a,b,c} ∨ T = {u,a,b} ∨ T = {u,a,c} ∨ T = {u,b,c} := by
  have eq (x y z w : ℝ²) (hw : w ∉ T) (sub : T ⊆ ({w,x,y,z} : Finset ℝ²)) : T = {x,y,z} := by
    apply eq_of_subset_of_card_le _ (card_le_three.trans h3.ge)
    intro v hv
    exact (mem_insert.mp (sub hv)).resolve_left (by rintro rfl; exact hw hv)
  by_cases hu : u ∈ T
  · by_cases ha : a ∈ T
    · by_cases hb : b ∈ T
      · exact Or.inr (Or.inl (eq_of_subset_of_card_le
          (insert_subset hu (insert_subset ha (singleton_subset_iff.mpr hb)))
          (by simp [h3,hua,hub,hab]) |>.symm))
      · exact Or.inr (Or.inr (Or.inl (eq u a c b hb
          (by rw [insert_comm b u,insert_comm b a]; exact h))))
    · exact Or.inr (Or.inr (Or.inr (eq u b c a ha (by rw [insert_comm a u]; exact h))))
  · exact Or.inl (eq a b c u hu h)

lemma Block.good (h : Block K u r f) (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (x : f {u,a,b} ≠ f {u,a,c}) (y : f {u,a,b} ≠ f {u,b,c}) (z : f {u,a,c} ≠ f {u,b,c}) :
    HasDistinctCircumradii {u,a,b,c} := by
  have S : ({u,a,b,c} : Finset ℝ²) ⊆ insert u K :=
    by simp [insert_subset_iff,ha,hb,hc]
  have H : ({a,b,c} : Finset ℝ²) ⊆ K := by simp [insert_subset_iff,ha,hb,hc]
  have N : ({a,b,c} : Finset ℝ²).card = 3 := by simp [hab,hac,hbc]
  have e := (h.color _ (H.trans (subset_insert ..)) N _).mpr (h.same _ H N)
  have nx := h.off ha hb hab
  have ny := h.off ha hc hac
  have nz := h.off hb hc hbc
  intro s hs t ht h3 h3' ne w hs' ht'
  have eq := ((h.color _ (hs.trans S) h3 w).mpr hs').trans
    ((h.color _ (ht.trans S) h3' w).mpr ht').symm
  rcases subface (h.ne ha) (h.ne hb) hab hs h3 with rfl|rfl|rfl|rfl <;>
    rcases subface (h.ne ha) (h.ne hb) hab ht h3' with rfl|rfl|rfl|rfl <;>
      grind only

lemma Block.bad (h : Block K u r f) (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (e : f {u,a,b} = f {u,a,c}) :
    ¬ HasDistinctCircumradii {u,a,b,c} := by
  intro H
  refine H {u,a,b} (by simp [insert_subset_iff]) {u,a,c} (by simp [insert_subset_iff])
    (by simp [h.ne ha,h.ne hb,hab]) (by simp [h.ne ha,h.ne hc,hac]) ?_ _
    ((h.edge ha hb hab _).mp e) ((h.edge ha hc hac _).mp rfl)
  intro eq
  have m : b ∈ ({u,a,c} : Finset ℝ²) := eq ▸ (by simp : b ∈ ({u,a,b} : Finset ℝ²))
  simp [(h.ne hb).symm,hab.symm,hbc] at m

lemma Block.clean_of_swap (h : Block K u r f)
    (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K) (hd : d ∈ K)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (e : f {u,a,b} = f {u,a,c}) : HasDistinctCircumradii {u,a,d,b} := by
  have e' := h.passes ha hb hc hd hab hac had hbc hbd hcd e
  have t := h.third ha hb hc hd hab hac had hbc hbd hcd e
  have t' := h.third hd hb hc ha hbd.symm hcd.symm had.symm hbc hab.symm hac.symm e'
  rw [pair_comm d a] at t'
  exact h.good ha hd hb had hab hbd.symm t.symm t'.symm
    (h.opposite ha hb hc hd hab hac had hbc hbd hcd e e')

def clean (K : Finset ℝ²) (u : ℝ²) :=
  (K.powersetCard 3).filter fun T => HasDistinctCircumradii (insert u T)

lemma count_two {V F : Finset (Finset ℝ²)} {x y z w : Finset ℝ²}
    (hv : V.card = 4) (sub : F ⊆ V)
    (hx : x ∈ F) (hy : y ∈ F) (hxy : x ≠ y)
    (hz : z ∈ V) (hw : w ∈ V) (hne : z ≠ w) (nz : z ∉ F) (nw : w ∉ F) : F.card = 2 := by
  have h1 := one_lt_card.mpr ⟨x, hx, y, hy, hxy⟩
  have h2 : 1 < (V \ F).card :=
    one_lt_card.mpr ⟨z, mem_sdiff.mpr ⟨hz,nz⟩, w, mem_sdiff.mpr ⟨hw,nw⟩, hne⟩
  rw [card_sdiff_of_subset sub] at h2
  omega

lemma Block.exact_two (h : Block K u r f) (hk : K.card = 4)
    (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (e : f {u,a,b} = f {u,a,c}) : (clean K u).card = 2 := by
  have H : ({a,b,c} : Finset ℝ²) ⊆ K := by simp [insert_subset_iff,ha,hb,hc]
  have N : ({a,b,c} : Finset ℝ²).card = 3 := by simp [hab,hac,hbc]
  obtain ⟨d,hd⟩ := card_pos.mp (show 0 < (K \ {a,b,c}).card by
    rw [card_sdiff_of_subset H,hk,N]; decide)
  obtain ⟨hd,hn⟩ := mem_sdiff.mp hd
  simp only [mem_insert,mem_singleton,not_or] at hn
  obtain ⟨hda,hdb,hdc⟩ : d ≠ a ∧ d ≠ b ∧ d ≠ c := hn
  have e' := h.passes ha hb hc hd hab hac hda.symm hbc hdb.symm hdc.symm e
  have A := h.clean_of_swap ha hb hc hd hab hac hda.symm hbc hdb.symm hdc.symm e
  have B := h.clean_of_swap ha hc hb hd hac hab hda.symm hbc.symm hdc.symm hdb.symm e.symm
  have no₁ := h.bad ha hb hc hab hac hbc e
  have no₂ := h.bad hd hb hc hdb hdc hbc e'
  refine count_two (V := K.powersetCard 3) (x := {a,d,b}) (y := {a,d,c})
    (z := {a,b,c}) (w := {d,b,c}) (by rw [card_powersetCard,hk]; decide) (filter_subset ..)
    (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,?_⟩,A⟩)
    (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,?_⟩,B⟩) ?_
    (mem_powersetCard.mpr ⟨H,N⟩) (mem_powersetCard.mpr ⟨?_,?_⟩) ?_
    (fun q => no₁ (mem_filter.mp q).2) (fun q => no₂ (mem_filter.mp q).2)
  · simp [insert_subset_iff,ha,hd,hb]
  · simp [hda.symm,hab,hdb]
  · simp [insert_subset_iff,ha,hd,hc]
  · simp [hda.symm,hac,hdc]
  · intro eq
    have m : b ∈ ({a,d,c} : Finset ℝ²) := eq ▸ (by simp : b ∈ ({a,d,b} : Finset ℝ²))
    simp [hab.symm,hdb.symm,hbc] at m
  · simp [insert_subset_iff,hd,hb,hc]
  · simp [hdb,hdc,hbc]
  · intro eq
    have m : a ∈ ({d,b,c} : Finset ℝ²) := eq ▸ (by simp : a ∈ ({a,b,c} : Finset ℝ²))
    simp [hda.symm,hab,hac] at m

/-- An outside point spoils exactly two faces or none. -/
theorem dichotomy (hk : K.card = 4) (hu : u ∉ K)
    (gp : InGeneralPosition (↑(insert u K) : Set ℝ²))
    (same : ∀ T ⊆ K, T.card = 3 → OnCircleOfRadius T r)
    (sat : ∀ B ⊆ K, B.card = 2 → ¬ OnCircleOfRadius (insert u B) r) :
    (clean K u).card = 2 ∨ (clean K u).card = 4 := by
  obtain ⟨f,col,bnd⟩ := radius_coloring _ gp
  have h : Block K u r f := ⟨hu,gp,same,sat,col,bnd⟩
  by_cases H : ∀ T ∈ K.powersetCard 3, HasDistinctCircumradii (insert u T)
  · right
    rw [clean, filter_eq_self.mpr H, card_powersetCard, hk]
    decide
  left
  push Not at H
  obtain ⟨T,hT,bad⟩ := H
  obtain ⟨S,N⟩ := mem_powersetCard.mp hT
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := card_eq_three.mp N
  have ha : a ∈ K := S (by simp)
  have hb : b ∈ K := S (by simp)
  have hc : c ∈ K := S (by simp)
  by_cases x : f {u,a,b} = f {u,a,c}
  · exact h.exact_two hk ha hb hc hab hac hbc x
  by_cases y : f {u,a,b} = f {u,b,c}
  · rw [pair_comm a b] at y
    exact h.exact_two hk hb ha hc hab.symm hbc hac y
  by_cases z : f {u,a,c} = f {u,b,c}
  · rw [pair_comm a c, pair_comm b c] at z
    exact h.exact_two hk hc ha hb hac.symm hbc.symm hab z
  exact (bad (h.good ha hb hc hab hac hbc x y z)).elim

end
end Block827

namespace Radius827
open Finset Erdos827 EuclideanGeometry
open scoped Classical

variable {X Q : Finset ℝ²} {r : ℝ}

/-- A clean extension of a face can only come from outside the quartet. -/
lemma clean_off (q4 : Q.card = 4) (same : ∀ T ∈ Q.powersetCard 3, OnCircleOfRadius T r)
    {T : Finset ℝ²} (hT : T ∈ Q.powersetCard 3) :
    clean X T = (X \ Q).filter (fun u => HasDistinctCircumradii (insert u T)) := by
  obtain ⟨tq,ct⟩ := mem_powersetCard.mp hT
  ext y
  constructor
  · intro hy
    obtain ⟨m,n,d⟩ := clean_mem hy
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨m,?_⟩,d⟩
    intro h
    have eq : insert y T = Q := eq_of_subset_of_card_le (insert_subset h tq)
      (by rw [card_insert_of_notMem n,ct,q4])
    rw [eq] at d
    obtain ⟨B,b,C,c,e⟩ := one_lt_card.mp (show 1 < (Q.powersetCard 3).card by
      rw [card_powersetCard,q4];decide)
    exact d B (mem_powersetCard.mp b).1 C (mem_powersetCard.mp c).1
      (mem_powersetCard.mp b).2 (mem_powersetCard.mp c).2 e r (same B b) (same C c)
  · intro hy
    obtain ⟨p,d⟩ := mem_filter.mp hy
    obtain ⟨m,n⟩ := mem_sdiff.mp p
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨m,fun e => n (tq e)⟩,d⟩

lemma clean_incidence (sz : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    (qs : Q ⊆ X) (q4 : Q.card = 4)
    (same : ∀ T ∈ Q.powersetCard 3, OnCircleOfRadius T r) :
    66 ≤ ∑ T ∈ Q.powersetCard 3, (clean X T).card := by
  calc
    66 = ∑ _y ∈ X \ Q, 2 := by
      rw [sum_const,card_sdiff_of_subset qs,sz,q4];decide
    _ ≤ ∑ y ∈ X \ Q, (Block827.clean Q y).card := by
      apply sum_le_sum
      intro y hy
      obtain ⟨m,n⟩ := mem_sdiff.mp hy
      have sub : (↑(insert y Q) : Set ℝ²) ⊆ ↑X := coe_subset.mpr (insert_subset m qs)
      have gp' : InGeneralPosition (↑(insert y Q) : Set ℝ²) :=
        ⟨Set.Triplewise.mono sub gp.1,fun S s => gp.2 S (s.trans sub)⟩
      have sat := OMA.CircumradiusFanPacking.saturated_chords gp qs q4 same
      rcases Block827.dichotomy (r:=r) q4 n gp'
        (fun T t s => same T (mem_powersetCard.mpr ⟨t,s⟩))
        (fun B b h => sat B (mem_powersetCard.mpr ⟨b,h⟩) y hy) with h|h <;> omega
    _ = ∑ T ∈ Q.powersetCard 3,
        ((X \ Q).filter fun y => HasDistinctCircumradii (insert y T)).card := by
      simp only [Block827.clean,card_filter]
      rw [sum_comm]
    _ = _ := sum_congr rfl fun _ h => congrArg Finset.card (clean_off q4 same h).symm

end Radius827

open Finset Radius827 in
theorem OMA.solution :
    OMA.R_Erdos827_erdos_827_variants_n_five_le_R2_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H1 := by
  classical
  intro X sz gp r Q sq q4 same no
  have m := clean_incidence sz gp sq q4 same
  have h (T) (ht : T ∈ Q.powersetCard 3) :
      16 * (clean X T).card ≤ 228 + hits X T := by
    obtain ⟨tq,t3⟩ := mem_powersetCard.mp ht
    exact hit_count (@Radius827.count) gp no (tq.trans sq) t3
  have g := sum_le_sum h
  have n : (Q.powersetCard 3).card = 4 := by rw [card_powersetCard,q4];decide
  rw [←mul_sum,sum_add_distrib,sum_const,n,smul_eq_mul] at g
  have u : 144 ≤ ∑ T ∈ Q.powersetCard 3, hits X T := by omega
  apply u.trans
  apply sum_le_sum
  intro T ht
  unfold hits
  rw [clean_off q4 same ht]
  apply sum_le_sum
  intro y _
  exact card_le_card (fun z hz => mem_filter.mpr (mem_filter.mp hz))
