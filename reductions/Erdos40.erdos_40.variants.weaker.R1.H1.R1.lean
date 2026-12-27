import OMAReductions.R_Erdos40_erdos_40_variants_weaker_R1
import Mathlib

-- Reduction Erdos40.erdos_40.variants.weaker.R1.H1.R1 of step Erdos40.erdos_40.variants.weaker.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_Erdos40_erdos_40_variants_weaker_R1_H1_R1

/-!
Choose a dyadic depth t = 16*a^2 and a short distance cutoff W = a*M^2+1.
The two estimates concern different statistics of the gap graph.
H1 counts directions with many starts. H2 counts distinct pairs of side
lengths, with no multiplicity for the location of a rectangle.

A second translate of a nondegenerate rectangle would give five ordered
representations of one sum. Consequently the second moment of large gap
multiplicities is controlled by the shape count. Cauchy on the popular
directions and the trivial estimate elsewhere give at most 4*a*W pairs.
In the opposite direction, persistent prefix density lets us pick disjoint
blocks of geometrically increasing rank. Counting pairs inside cells of
width W contributes M^2 at each level, including diagonal and reverse pairs.
With a = 4*d^4 these bounds are incompatible.
-/

open Finset

lemma cell_count (X : Finset ℕ) (W b : ℕ) (hx : ∀ x ∈ X, x/W < b) :
    X.card^2 ≤ b * ((X ×ˢ X).filter (fun p => p.1 / W = p.2 / W)).card := by
  let F (j : ℕ) := X.filter (fun x => x/W=j)
  let P := (X ×ˢ X).filter (fun p => p.1/W=p.2/W)
  have he : X.card = ∑ j ∈ range b, (F j).card :=
    card_eq_sum_card_fiberwise (f:=fun x => x/W) (t:=range b)
      (fun _ h => mem_range.mpr (hx _ h))
  have hp : P.card = ∑ j ∈ range b, (F j).card^2 := by
    have hh : Set.MapsTo (fun p : ℕ × ℕ => p.1/W) (↑P) (↑(range b)) := by
      intro p h
      exact mem_range.mpr (hx _ (mem_product.mp (mem_filter.mp h).1).1)
    rw [card_eq_sum_card_fiberwise hh]
    refine sum_congr rfl ?_
    intro j _
    have e : P.filter (fun p => p.1/W=j) = (F j) ×ˢ (F j) := by
      ext ⟨x,y⟩
      simp only [P,F,mem_filter,mem_product]
      aesop
    rw [e,card_product,sq]
  have hc := sum_mul_sq_le_sq_mul_sq (range b) (fun _ => 1) (fun j => (F j).card)
  simp only [one_mul,one_pow,sum_const,card_range,smul_eq_mul,mul_one] at hc
  rw [←he,←hp] at hc
  exact hc

lemma merge_cells (S T : Finset ℕ) (W : ℕ) (hd : Disjoint S T) :
    ((S ×ˢ S).filter (fun p => p.1/W=p.2/W)).card +
    ((T ×ˢ T).filter (fun p => p.1/W=p.2/W)).card ≤
      (((S ∪ T) ×ˢ (S ∪ T)).filter (fun p => p.1/W=p.2/W)).card := by
  have he : Disjoint ((S ×ˢ S).filter (fun p => p.1/W=p.2/W))
      ((T ×ˢ T).filter (fun p => p.1/W=p.2/W)) := by
    rw [Finset.disjoint_left] at hd ⊢
    intro z hs ht
    exact hd (mem_product.mp (mem_filter.mp hs).1).1 (mem_product.mp (mem_filter.mp ht).1).1
  rw [←card_union_of_disjoint he]
  apply card_le_card
  intro p hp
  simp only [mem_filter,mem_product,mem_union] at hp ⊢
  tauto

/-- Select fresh points at each rank doubling and accumulate the cell counts. -/
lemma blocks {M d W : ℕ} (B : Finset ℕ) (hW : W=4*d^4*M^2+1)
    (t : ℕ) (hb : ∀ j ≤ t, 2^j*M ≤
        (B.filter (fun x => 1 ≤ x ∧ x ≤ (d^2*(2^j*M))^2)).card) :
    ∃ S ⊆ B, S.card = 2^t*M ∧
      (∀ x ∈ S, 1 ≤ x ∧ x ≤ (d^2*(2^t*M))^2) ∧
      t*M^2 ≤ ((S ×ˢ S).filter (fun p => p.1/W=p.2/W)).card := by
  induction t with
  | zero =>
    obtain ⟨S,hh,hc⟩ := exists_subset_card_eq (hb 0 le_rfl)
    exact ⟨S,hh.trans (filter_subset _ _),hc,
      fun x hx => (mem_filter.mp (hh hx)).2,by simp⟩
  | succ t ih =>
    obtain ⟨S,hs,hsc,hsv,hsp⟩ := ih (fun j hj => hb j (by omega))
    let A := B.filter (fun x => 1 ≤ x ∧ x ≤ (d^2*(2^(t+1)*M))^2)
    have ha : S ⊆ A := by
      intro x hx
      obtain ⟨h1,h2⟩ := hsv x hx
      exact mem_filter.mpr ⟨hs hx,h1,h2.trans (by gcongr <;> omega)⟩
    have hA : 2^(t+1)*M ≤ A.card := hb _ le_rfl
    have hl : 2^t*M ≤ (A \ S).card := by
      rw [card_sdiff_of_subset ha,hsc]
      rw [pow_succ,mul_right_comm] at hA
      omega
    obtain ⟨T,ht,htc⟩ := exists_subset_card_eq hl
    have htA : T ⊆ A := ht.trans sdiff_subset
    have hh : Disjoint S T := disjoint_sdiff.mono_right ht
    have hua : S ∪ T ⊆ A := union_subset ha htA
    refine ⟨S ∪ T,hua.trans (filter_subset _ _),?_,fun x hx => (mem_filter.mp (hua hx)).2,?_⟩
    · rw [card_union_of_disjoint hh,hsc,htc,pow_succ]
      ring
    have hc := cell_count T W ((2^t)^2) (by
      intro x hx
      apply (Nat.div_lt_iff_lt_mul (by omega : 0<W)).mpr
      have h := (mem_filter.mp (htA hx)).2.2
      rw [hW]
      have he : (2^t)^2 * (4*d^4*M^2+1) =
          (d^2*(2^(t+1)*M))^2 + (2^t)^2 := by ring
      rw [he]
      exact lt_of_le_of_lt h (Nat.lt_add_of_pos_right (by positivity)))
    rw [htc,mul_pow] at hc
    have ht' := Nat.le_of_mul_le_mul_left hc (by positivity)
    rw [Nat.succ_mul]
    exact (Nat.add_le_add hsp ht').trans (merge_cells S T W hh)

lemma cell_positive (S : Finset ℕ) (W : ℕ) :
    ((S ×ˢ S).filter (fun p => p.1/W=p.2/W)).card ≤ S.card +
      2*((S ×ˢ S).filter (fun p => p.1 < p.2 ∧ p.1/W=p.2/W)).card := by
  let D := (S ×ˢ S).filter (fun p => p.1 < p.2 ∧ p.1/W=p.2/W)
  have he : (S ×ˢ S).filter (fun p => p.1/W=p.2/W) ⊆ S.diag ∪ (D ∪ D.image Prod.swap) := by
    rintro ⟨x,y⟩ hp
    simp only [mem_filter,mem_product] at hp
    rcases lt_trichotomy x y with h|h|h
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr hp.1,h,hp.2⟩))
    · subst y
      exact mem_union_left _ (by simp [hp.1.1])
    · exact mem_union_right _ (mem_union_right _ (mem_image.mpr
        ⟨(y,x),mem_filter.mpr ⟨mem_product.mpr hp.1.symm,h,hp.2.symm⟩,rfl⟩))
  have hc := (card_le_card he).trans (card_union_le _ _)
  rw [diag_card] at hc
  have h₁ := card_union_le D (D.image Prod.swap)
  have h₂ : (D.image Prod.swap).card ≤ D.card := card_image_le
  change _ ≤ S.card + 2*D.card
  omega

lemma gap_sum {W : ℕ} (hw : 0<W) (S : Finset ℕ) :
    ((S ×ˢ S).filter (fun p => p.1 < p.2 ∧ p.1/W=p.2/W)).card ≤
      ∑ h ∈ range W, (S.filter (fun x => 0<h ∧ x+h ∈ S)).card := by
  let D := (S ×ˢ S).filter (fun p => p.1 < p.2 ∧ p.1/W=p.2/W)
  have ht : Set.MapsTo (fun p : ℕ × ℕ => p.2-p.1) (↑D) (↑(range W)) := by
    rintro ⟨x,y⟩ h
    obtain ⟨hxy,he⟩ : x < y ∧ x/W=y/W := (mem_filter.mp h).2
    have hk : y/W < x/W+1 := by omega
    have hu := (Nat.div_lt_iff_lt_mul hw).mp hk
    have hl := Nat.div_mul_le_self x W
    rw [add_mul,one_mul] at hu
    apply mem_range.mpr
    change y-x < W
    omega
  rw [card_eq_sum_card_fiberwise ht]
  apply sum_le_sum
  intro h _
  apply card_le_card_of_injOn Prod.fst
  · rintro ⟨x,y⟩ ht
    obtain ⟨hxy,he⟩ := mem_filter.mp ht
    obtain ⟨hmem,hlt,_⟩ := mem_filter.mp hxy
    obtain ⟨hx,hy⟩ := mem_product.mp hmem
    simp only at he hlt hx hy ⊢
    exact mem_filter.mpr ⟨hx,by omega,by rwa [show x+h=y by omega]⟩
  · rintro ⟨x,y⟩ h₁ ⟨v,w⟩ h₂ e
    have a := (mem_filter.mp (mem_filter.mp h₁).1).2.1
    have b := (mem_filter.mp (mem_filter.mp h₂).1).2.1
    have c := (mem_filter.mp h₁).2
    have d := (mem_filter.mp h₂).2
    simp only [Prod.mk.injEq] at a b c d e ⊢
    omega

/-- Convert the cell count into a lower bound for positive gap multiplicities. -/
lemma dense_budget {M d t L U : ℕ} (B : Finset ℕ) (hd : 0<d) (hl : L ≤ M)
    (hm : 2^t ≤ M) (hu : U=(d^2*(2^t*M))^2)
    (hn : ∀ n ∈ Icc L U, n ≤ (d^2*(B.filter (fun x => 1 ≤ x ∧ x ≤ n)).card)^2) :
    ∃ S ⊆ B, S.card=2^t*M ∧ (∀ x ∈ S, x ≤ U) ∧
      t*M^2 ≤ M^2 + 2 * ∑ h ∈ range (4*d^4*M^2+1),
        (S.filter (fun x => 0<h ∧ x+h ∈ S)).card := by
  let W := 4*d^4*M^2+1
  have hb (j : ℕ) (hj : j ≤ t) : 2^j*M ≤
      (B.filter (fun x => 1 ≤ x ∧ x ≤ (d^2*(2^j*M))^2)).card := by
    have hj' : L ≤ (d^2*(2^j*M))^2 := by
      have huj : M ≤ 2^j*M := Nat.le_mul_of_pos_left _ (by positivity)
      have h₂ : 2^j*M ≤ d^2*(2^j*M) := Nat.le_mul_of_pos_left _ (by positivity)
      exact hl.trans (huj.trans (h₂.trans (Nat.le_self_pow (by decide) _)))
    have hj'' : (d^2*(2^j*M))^2 ≤ U := by rw [hu]; gcongr; omega
    have h := hn _ (mem_Icc.mpr ⟨hj',hj''⟩)
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < d^2)
    exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp h
  obtain ⟨S,hS,hc,hbound,hs⟩ := blocks B (W:=W) rfl t hb
  refine ⟨S,hS,hc,fun x hx => (hbound x hx).2.trans_eq hu.symm,?_⟩
  have hcard : S.card ≤ M^2 := by rw [hc,sq]; exact Nat.mul_le_mul_right _ hm
  exact hs.trans ((cell_positive S W).trans
    (Nat.add_le_add hcard (Nat.mul_le_mul_left _ (gap_sum (by unfold W;omega) S))))


/-- A fixed pair of unequal positive sides determines the base point uniquely. -/
lemma rectangle {B : Finset ℕ} {U : ℕ} (hb : B ⊆ range (U+1))
    (hc : ∀ s ∈ range (2*U+1), ((antidiagonal s).filter
      (fun p => p.1 ∈ B ∧ p.2 ∈ B)).card ≤ 4)
    {h k x y : ℕ} (hh : 0<h) (hk : 0<k) (hne : h ≠ k)
    (hx : x ∈ B ∧ x+h ∈ B ∧ x+k ∈ B ∧ x+k+h ∈ B)
    (hy : y ∈ B ∧ y+h ∈ B ∧ y+k ∈ B ∧ y+k+h ∈ B) (hxy : x<y) : False := by
  let s := x+(y+k+h)
  have hs : s ∈ range (2*U+1) := by
    have hx' := mem_range.mp (hb hx.1)
    have hy' := mem_range.mp (hb hy.2.2.2)
    apply mem_range.mpr
    unfold s
    omega
  let D : Finset ℕ := {x,x+h,x+k,x+k+h,y+k+h}
  have hd : D.card = 5 := by
    unfold D
    rw [card_insert_of_notMem,card_insert_of_notMem,card_insert_of_notMem,
      card_insert_of_notMem,card_singleton] <;> simp only [mem_insert,mem_singleton] <;> omega
  have hin : D ⊆ (((antidiagonal s).filter
      (fun p => p.1 ∈ B ∧ p.2 ∈ B)).image Prod.fst) := by
    intro a ha
    simp only [D,mem_insert,mem_singleton] at ha
    rcases ha with ha|ha|ha|ha|ha <;> subst a
    · exact mem_image.mpr ⟨(x,y+k+h),mem_filter.mpr ⟨mem_antidiagonal.mpr rfl,hx.1,hy.2.2.2⟩,rfl⟩
    · exact mem_image.mpr ⟨(x+h,y+k),mem_filter.mpr ⟨mem_antidiagonal.mpr
        (show x+h+(y+k)=s by unfold s;omega),hx.2.1,hy.2.2.1⟩,rfl⟩
    · exact mem_image.mpr ⟨(x+k,y+h),mem_filter.mpr ⟨mem_antidiagonal.mpr
        (show x+k+(y+h)=s by unfold s;omega),hx.2.2.1,hy.2.1⟩,rfl⟩
    · exact mem_image.mpr ⟨(x+k+h,y),mem_filter.mpr ⟨mem_antidiagonal.mpr
        (show x+k+h+y=s by unfold s;omega),hx.2.2.2,hy.1⟩,rfl⟩
    · exact mem_image.mpr ⟨(y+k+h,x),mem_filter.mpr ⟨mem_antidiagonal.mpr
        (show y+k+h+x=s by unfold s;omega),hy.2.2.2,hx.1⟩,rfl⟩
  have hl := (card_le_card hin).trans (card_image_le.trans (hc _ hs))
  omega


/-- Count pairs of starts. Equal side lengths cost at most one partner per start. -/
lemma gap_square {B S : Finset ℕ} {V U h : ℕ} (hb : B ⊆ range (V+1))
    (hc : ∀ s ∈ range (2*V+1), ((antidiagonal s).filter
      (fun p => p.1 ∈ B ∧ p.2 ∈ B)).card ≤ 4)
    (hs : S ⊆ B) (hu : ∀ x ∈ S, x ≤ U)
    (X : Finset ℕ) (hX : X = S.filter (fun x => 0<h ∧ x+h ∈ S)) (hx : 6 ≤ X.card) :
    X.card^2 ≤ 4 * ((range (U+1)).filter (fun k => 0<k ∧ k≠h ∧
      ∃ x ∈ B, x+h ∈ B ∧ x+k ∈ B ∧ x+k+h ∈ B ∧ x+k+h ≤ U)).card := by
  let R := (range (U+1)).filter (fun k => 0<k ∧ k≠h ∧
      ∃ x ∈ B, x+h ∈ B ∧ x+k ∈ B ∧ x+k+h ∈ B ∧ x+k+h ≤ U)
  let P := (X ×ˢ X).filter (fun p => p.1 < p.2)
  let Q (p : ℕ × ℕ) := p.2-p.1 = h
  have pair {x y : ℕ} (hxy : (x,y) ∈ P) :
      x < y ∧ 0<h ∧ x ∈ S ∧ x+h ∈ S ∧ y ∈ S ∧ y+h ∈ S := by
    obtain ⟨hp,ht⟩ := mem_filter.mp hxy
    obtain ⟨ha,hb'⟩ := mem_product.mp hp
    rw [hX] at ha hb'
    obtain ⟨h1,h2,h3⟩ := mem_filter.mp ha
    obtain ⟨h4,_,h5⟩ := mem_filter.mp hb'
    exact ⟨ht,h2,h1,h3,h4,h5⟩
  have he : (P.filter Q).card ≤ X.card := by
    apply card_le_card_of_injOn Prod.fst
    · intro p hp
      exact (mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
    · rintro ⟨x,y⟩ hp ⟨u,v⟩ hq e
      obtain ⟨hp',ep⟩ := mem_filter.mp hp
      obtain ⟨hq',eq⟩ := mem_filter.mp hq
      have a := (pair hp').1
      have b := (pair hq').1
      simp only [Prod.mk.injEq,Q] at ep eq e ⊢
      omega
  have lift {x y : ℕ} (hp : (x,y) ∈ P.filter (fun p => ¬Q p)) {k : ℕ} (hk : y-x=k) :
      0<h ∧ 0<k ∧ h≠k ∧ x ∈ B ∧ x+h ∈ B ∧ x+k ∈ B ∧ x+k+h ∈ B ∧ x+k+h ≤ U := by
    obtain ⟨hp',hn⟩ := mem_filter.mp hp
    obtain ⟨a,b,c,d,e,f⟩ := pair hp'
    change y-x ≠ h at hn
    rw [show x+k=y by omega]
    exact ⟨b,by omega,by omega,hs c,hs d,hs e,hs f,hu _ f⟩
  have hf : (P.filter (fun p => ¬Q p)).card ≤ R.card := by
    apply card_le_card_of_injOn (fun p => p.2-p.1)
    · rintro ⟨x,y⟩ hp
      obtain ⟨_,a,b,c,d,e,f,g⟩ := lift hp rfl
      exact mem_filter.mpr ⟨mem_range.mpr (show y-x < U+1 by omega),a,b.symm,x,c,d,e,f,g⟩
    · rintro ⟨x,y⟩ hp ⟨u,v⟩ hq e
      change y-x = v-u at e
      obtain ⟨a,b,c,d,f,g,i,_⟩ := lift hp e
      obtain ⟨_,_,_,j,k,l,m,_⟩ := lift hq rfl
      have h₁ := (pair (mem_filter.mp hp).1).1
      have h₂ := (pair (mem_filter.mp hq).1).1
      rcases lt_trichotomy x u with w|w|w
      · exact False.elim (rectangle hb hc a b c ⟨d,f,g,i⟩ ⟨j,k,l,m⟩ w)
      · exact Prod.ext w (show y=v by omega)
      · exact False.elim (rectangle hb hc a b c ⟨j,k,l,m⟩ ⟨d,f,g,i⟩ w)
  have hcount := cell_positive X 0
  simp only [Nat.div_zero, and_true,filter_true,card_product] at hcount
  have hP : P.card ≤ X.card + R.card := by
    simpa only [card_filter_add_card_filter_not] using Nat.add_le_add he hf
  change X.card * X.card ≤ X.card + 2*P.card at hcount
  change X.card^2 ≤ 4*R.card
  nlinarith


/-- Interpolate the size of the popular support and its second moment. -/
lemma directions {W a : ℕ} (ha : 4 ≤ a) (r c : ℕ → ℕ)
    (hbig : a^2 * ((range W).filter (fun h => 2*a ≤ r h)).card ≤ W)
    (hc : ∑ h ∈ range W, c h ≤ a^4*W)
    (hs : ∀ h, 2*a ≤ r h → (r h)^2 ≤ 4*c h) :
    ∑ h ∈ range W, r h ≤ 4*a*W := by
  let P := (range W).filter (fun h => 2*a ≤ r h)
  have hp : P ⊆ range W := filter_subset _ _
  have hsq : ∑ h ∈ P, (r h)^2 ≤ 4*(a^4*W) := by
    calc
      _ ≤ ∑ h ∈ P, 4*c h := sum_le_sum (fun h hh => hs h (mem_filter.mp hh).2)
      _ = 4*∑ h ∈ P, c h := (mul_sum ..).symm
      _ ≤ _ := Nat.mul_le_mul_left _ ((sum_le_sum_of_subset hp).trans hc)
  have hcs := sum_mul_sq_le_sq_mul_sq P (fun _ => 1) r
  simp only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one] at hcs
  have hp' : ∑ h ∈ P, r h ≤ 2*a*W := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<a^2)
    calc
      _ ≤ a^2 * (P.card * ∑ h ∈ P, (r h)^2) := Nat.mul_le_mul_left _ hcs
      _ = (a^2 * P.card) * ∑ h ∈ P, (r h)^2 := by rw [mul_assoc]
      _ ≤ W * (4*(a^4*W)) := Nat.mul_le_mul hbig hsq
      _ = _ := by ring
  have hrest : ∑ h ∈ (range W) \ P, r h ≤ 2*a*W := by
    calc
      _ ≤ ∑ _h ∈ (range W) \ P, 2*a := by
        apply sum_le_sum
        intro h hh
        obtain ⟨hm,hn⟩ := mem_sdiff.mp hh
        exact le_of_not_ge (fun h' => hn (mem_filter.mpr ⟨hm,h'⟩))
      _ = ((range W) \ P).card * (2*a) := by simp
      _ ≤ W*(2*a) := Nat.mul_le_mul_right _
        ((card_le_card sdiff_subset).trans_eq (card_range _))
      _ = _ := by ring
  rw [← sum_sdiff hp]
  exact (Nat.add_le_add hrest hp').trans_eq (by ring)

lemma numerical {a M : ℕ} (ha : 4 ≤ a) (hm : 1 ≤ M) :
    M^2 + 2*(4*a*(a*M^2+1)) < 16*a^2*M^2 := by
  have h : 1 ≤ M^2 := one_le_pow₀ hm
  have h1 : M^2 ≤ a^2*M^2 := Nat.le_mul_of_pos_left _ (by positivity)
  have h2 : 4*a ≤ a^2*M^2 :=
    (show 4*a ≤ a^2 by rw [sq]; gcongr).trans (Nat.le_mul_of_pos_right _ h)
  nlinarith


/-- Few popular directions at one scale. Each direction is charged just once,
regardless of how many starts it has. The scale bound is uniform in the set. -/
def H1 : Prop :=
  ∀ a : ℕ, 4 ≤ a → ∀ L : ℕ, ∃ K : ℕ,
    ∀ V : ℕ, ∀ B ⊆ range (V+1),
    (∀ s ∈ range (2*V+1), ((antidiagonal s).filter
      (fun p => p.1 ∈ B ∧ p.2 ∈ B)).card ≤ 4) →
    ∃ M ∈ Icc L K,
      let W := a*M^2+1
      let U := (a*(2^(16*a^2)*M))^2
      a^2 * ((range W).filter (fun h => 2*a ≤
        (B.filter (fun x => 0<h ∧ x+h ∈ B ∧ x+h ≤ U)).card)).card ≤ W

/-- A window with a quadratic bound in the number of dyadic levels on the
mean number of distinct transverse lengths per short side. The endpoint
function lets a window contain a scale supplied by a separate estimate. -/
def H2 : Prop :=
  ∀ a : ℕ, 4 ≤ a → ∀ L : ℕ, ∀ f : ℕ → ℕ, ∃ K : ℕ,
    ∀ V : ℕ, ∀ B ⊆ range (V+1),
    (∀ s ∈ range (2*V+1), ((antidiagonal s).filter
      (fun p => p.1 ∈ B ∧ p.2 ∈ B)).card ≤ 4) →
    ∃ m ≥ L, f m ≤ K ∧ ∀ M ∈ Icc m (f m),
      let W := a*M^2+1
      let U := (a*(2^(16*a^2)*M))^2
      ∑ h ∈ range W, ((range (U+1)).filter (fun k => 0<k ∧ k≠h ∧ 0<h ∧
        ∃ x ∈ B, x+h ∈ B ∧ x+k ∈ B ∧ x+k+h ∈ B ∧ x+k+h ≤ U)).card ≤ a^4*W

theorem main : H1 → H2 → OMA.R_Erdos40_erdos_40_variants_weaker_R1.H1 := by
  intro h₁ h₂ d L hd
  let a := 4*d^4
  let t := 16*a^2
  have ha : 4 ≤ a := Nat.le_mul_of_pos_right _ (by positivity)
  choose f hf using h₁ a ha
  obtain ⟨K,hK⟩ := h₂ a ha (max L (2^t)) f
  let V := (d^2*(2^t*K))^2
  refine ⟨V,?_⟩
  intro B hB hc
  have hb := mem_powerset.mp hB
  obtain ⟨m,hm,hfK,hwindow⟩ := hK V B hb hc
  obtain ⟨M,hM,hpop⟩ := hf m V B hb hc
  have hshapes := hwindow M hM
  obtain ⟨hl,ht⟩ := max_le_iff.mp hm
  obtain ⟨hmin,hmax⟩ := mem_Icc.mp hM
  have hm' := ht.trans hmin
  have hM1 : 1 ≤ M := (one_le_pow₀ (by decide : 1 ≤ (2:ℕ)) (n:=t)).trans hm'
  let W := a*M^2+1
  let U := (a*(2^t*M))^2
  let N := (d^2*(2^t*M))^2
  have hNV : N ≤ V := by unfold N V; gcongr; exact hmax.trans hfK
  have hNU : N ≤ U := by
    unfold N U a
    have hle : d^2 ≤ d^4 := Nat.pow_le_pow_right hd (by decide)
    gcongr
    exact hle.trans (Nat.le_mul_of_pos_left _ (by decide))
  by_contra! hnone
  obtain ⟨S,hs,_,hbound,hshort⟩ := dense_budget B hd (hl.trans hmin) hm' (U:=N) rfl
    (fun n hn => hnone n (Icc_subset_Icc le_rfl hNV hn))
  let r := fun h => (S.filter (fun x => 0<h ∧ x+h ∈ S)).card
  let c := fun h => ((range (U+1)).filter (fun k => 0<k ∧ k≠h ∧ 0<h ∧
    ∃ x ∈ B, x+h ∈ B ∧ x+k ∈ B ∧ x+k+h ∈ B ∧ x+k+h ≤ U)).card
  have hAU (x) (hx : x ∈ S) : x ≤ U := (hbound x hx).trans hNU
  have hr : a^2 * ((range W).filter (fun h => 2*a ≤ r h)).card ≤ W := by
    apply le_trans _ hpop
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro h hh
    obtain ⟨hw,he⟩ := mem_filter.mp hh
    refine mem_filter.mpr ⟨hw,le_trans he (card_le_card ?_)⟩
    intro x hx
    obtain ⟨hx,h0,hy⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hs hx,h0,hs hy,hAU _ hy⟩
  have htotal : ∑ h ∈ range W, r h ≤ 4*a*W := by
    apply directions ha r c hr hshapes
    intro h hh
    have hpos : 0<h := by
      by_contra! hn
      have hzero : r h = 0 := by simp [r, Nat.eq_zero_of_le_zero hn]
      omega
    have hsq := gap_square (h:=h) hb hc hs hAU _ rfl (show 6 ≤ r h by omega)
    simpa only [r,c,hpos,true_and] using hsq
  have hlower : t*M^2 ≤ M^2 + 2*∑ h ∈ range W, r h := hshort
  exact (not_lt_of_ge (hlower.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ htotal) _)))
    (numerical ha hM1)

end OMA.R_Erdos40_erdos_40_variants_weaker_R1_H1_R1
