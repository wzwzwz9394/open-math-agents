import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R2_H1_R1_H2_R1_H4_R1_H4_R1

/-!
# Compatible clean extensions of a triangle

Use the radius coloring in the R2 reduction. A clean extension carries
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

theorem geometry (counting : Count) :
    OMA.R_Erdos827_erdos_827_variants_n_five_le_R2_H1_R1_H2_R1_H4_R1_H4_R1.H2 := by
  intro X size gp u hu v hv uv many no
  let S := (X.erase u).erase v
  have sz : S.card = 35 := by
    unfold S
    rw [card_erase_of_mem (mem_erase.mpr ⟨uv.symm,hv⟩),
      card_erase_of_mem hu,size]
  have aux (x : ℝ²) (hx : x ∈ S) :
      16 * (clean X {u,v,x}).card ≤ 228 + hits X {u,v,x} := by
    obtain ⟨xv,h⟩ := mem_erase.mp hx
    obtain ⟨xu,mx⟩ := mem_erase.mp h
    exact hit_count counting gp no (insert_subset hu (insert_subset hv (singleton_subset_iff.mpr mx)))
      (by simp [uv,xu.symm,xv.symm])
  have summed := sum_le_sum aux
  rw [←mul_sum,sum_add_distrib,sum_const,sz,smul_eq_mul] at summed
  change 609 ≤ ∑ x ∈ S, (clean X {u,v,x}).card at many
  have h : 1764 ≤ ∑ x ∈ S, hits X {u,v,x} := by omega
  apply h.trans
  apply sum_le_sum
  intro x _
  apply sum_le_sum
  intro y _
  exact card_le_card (fun z hz => mem_filter.mpr (mem_filter.mp hz))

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

theorem OMA.solution :
    OMA.R_Erdos827_erdos_827_variants_n_five_le_R2_H1_R1_H2_R1_H4_R1_H4_R1.H2 :=
  Radius827.geometry (@Radius827.count)
