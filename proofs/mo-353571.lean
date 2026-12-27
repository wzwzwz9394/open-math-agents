import OMAStatements.S_mo_353571

namespace Quantum353
open OMA.S_mo_353571 Finset

variable {n : ℕ} {r : Grid n}

lemma telescope (f : Fin (n+1) → ℤ) :
    ∑ i : Fin n, (f i.succ - f i.castSucc) = f (Fin.last n) - f 0 := by
  rw [sum_sub_distrib]
  have h := (Fin.sum_univ_succ f).symm.trans (Fin.sum_univ_castSucc f)
  omega

lemma rowTotal (hr : Rank r) (i : Fin n) : ∑ j, mixed r i j = 1 := by
  have h := telescope (fun j => r i.succ j - r i.castSucc j)
  calc
    _ = ∑ j : Fin n, (r i.succ j.succ - r i.castSucc j.succ -
        (r i.succ j.castSucc - r i.castSucc j.castSucc)) := by
          apply sum_congr rfl
          intro j _
          unfold mixed
          omega
    _ = 1 := by rw [h]; simp [(hr.1 _).1,(hr.1 _).2.2.1]

lemma colTotal (hr : Rank r) (j : Fin n) : ∑ i, mixed r i j = 1 := by
  have h := telescope (fun i => r i j.succ - r i j.castSucc)
  calc
    _ = ∑ i : Fin n, (r i.succ j.succ - r i.succ j.castSucc -
        (r i.castSucc j.succ - r i.castSucc j.castSucc)) := by
          apply sum_congr rfl
          intro i _
          unfold mixed
          omega
    _ = 1 := by rw [h]; simp [(hr.1 _).2.1,(hr.1 _).2.2.2]

lemma singletonRow (f : Fin n → ℤ) (hf : ∀ j, 0 ≤ f j) (ht : ∑ j, f j = 1) :
    ∃ a, ∀ j, f j = if a = j then 1 else 0 := by
  have hp : ∃ a, 0 < f a := by
    by_contra! hn
    have := sum_nonpos (s := univ) (fun j _ => hn j)
    omega
  obtain ⟨a,ha⟩ := hp
  refine ⟨a,fun j => ?_⟩
  by_cases e : a = j
  · rw [if_pos e,← e]
    have := single_le_sum (s := univ) (fun j _ => hf j) (mem_univ a)
    omega
  · rw [if_neg e]
    have := add_le_sum (s := univ) (fun j _ => hf j) (mem_univ a) (mem_univ j) e
    have := hf j
    omega

lemma permOfNonneg (hr : Rank r) (hm : ∀ i j, 0 ≤ mixed r i j) : PermCorner r := by
  choose f hf using fun i => singletonRow (mixed r i) (hm i) (rowTotal hr i)
  have hinj : Function.Injective f := by
    intro i k e
    by_contra hne
    have h := add_le_sum (s := univ) (fun a _ => hm a (f i)) (mem_univ i) (mem_univ k) hne
    rw [colTotal hr,hf,hf,if_pos rfl,if_pos e.symm] at h
    omega
  have hb := (Fintype.bijective_iff_injective_and_card f).2 ⟨hinj,rfl⟩
  exact ⟨hr,Equiv.ofBijective f hb,hf⟩

end Quantum353


namespace Quantum353
open OMA.S_mo_353571

/-! Extremal corner arrays with the value at one position fixed.
The permutation condition is detected by supermodularity. -/

variable {n : ℕ} {r s : Grid n}

lemma closed (hr : Rank r) (hs : Rank s) : Rank (r ⊓ s) ∧ Rank (r ⊔ s) := by
  constructor
  · constructor
    · intro i
      simp only [Pi.inf_apply]
      have := hr.1 i
      have := hs.1 i
      omega
    · intro i j k
      simp only [Pi.inf_apply]
      have := hr.2 i j k
      have := hs.2 i j k
      omega
  · constructor
    · intro i
      simp only [Pi.sup_apply]
      have := hr.1 i
      have := hs.1 i
      omega
    · intro i j k
      simp only [Pi.sup_apply]
      have := hr.2 i j k
      have := hs.2 i j k
      omega

lemma bounds (hr : Rank r) (i j : Fin (n+1)) :
    max 0 ((i.val : ℤ)+j.val-n) ≤ r i j ∧ r i j ≤ min (i.val : ℤ) j.val := by
  have hi := hr.1 i
  have hj := hr.1 j
  have h1 := hr.2 i j 0
  have h2 := hr.2 i 0 j
  have h3 := hr.2 i (Fin.last n) j
  simp only [Fin.val_zero,Fin.val_last] at *
  omega

def low (a b : Fin (n+1)) (z : ℤ) : Grid n := fun i j =>
  max (max 0 ((i.val : ℤ)+j.val-n))
    (z - max 0 ((a.val : ℤ)-i.val) - max 0 ((b.val : ℤ)-j.val))

def high (a b : Fin (n+1)) (z : ℤ) : Grid n := fun i j =>
  min (min (i.val : ℤ) j.val)
    (z + max 0 ((i.val : ℤ)-a.val) + max 0 ((j.val : ℤ)-b.val))

lemma sandwich (hr : Rank r) (a b : Fin (n+1)) :
    low a b (r a b) ≤ r ∧ r ≤ high a b (r a b) := by
  have h (i j : Fin (n+1)) :
      low a b (r a b) i j ≤ r i j ∧ r i j ≤ high a b (r a b) i j := by
    have := bounds hr i j
    have := hr.2 a b i
    have := hr.2 i b j
    have := hr.2 i j a
    have := hr.2 a j b
    unfold low high
    omega
  exact ⟨fun i j => (h i j).1,fun i j => (h i j).2⟩

lemma rankLow (hr : Rank r) (a b : Fin (n+1)) : Rank (low a b (r a b)) := by
  constructor
  · intro i
    have H := (sandwich hr a b).1
    have h0 := H i 0
    have h1 := H 0 i
    have hn := H i (Fin.last n)
    have hm := H (Fin.last n) i
    have := hr.1 i
    rw [this.1] at h0
    rw [this.2.1] at h1
    rw [this.2.2.1] at hn
    rw [this.2.2.2] at hm
    refine ⟨le_antisymm h0 ?_, le_antisymm h1 ?_, le_antisymm hn ?_, le_antisymm hm ?_⟩ <;>
      apply le_max_of_le_left <;> simp only [Fin.val_last,Fin.val_zero] <;> omega
  · intro i j k
    unfold low
    omega

lemma rankHigh (hr : Rank r) (a b : Fin (n+1)) : Rank (high a b (r a b)) := by
  constructor
  · intro i
    have H := (sandwich hr a b).2
    have h0 := H i 0
    have h1 := H 0 i
    have hn := H i (Fin.last n)
    have hm := H (Fin.last n) i
    have := hr.1 i
    rw [this.1] at h0
    rw [this.2.1] at h1
    rw [this.2.2.1] at hn
    rw [this.2.2.2] at hm
    refine ⟨le_antisymm ?_ h0, le_antisymm ?_ h1, le_antisymm ?_ hn, le_antisymm ?_ hm⟩ <;>
      apply min_le_of_left_le <;> simp only [Fin.val_last,Fin.val_zero] <;> omega
  · intro i j k
    unfold high
    omega

lemma superLow (a b : Fin (n+1)) (z : ℤ) (i j : Fin n) :
    0 ≤ mixed (low a b z) i j := by
  simp only [mixed,low,Fin.val_succ,Fin.val_castSucc,Nat.cast_add,Nat.cast_one]
  omega

lemma superHigh (a b : Fin (n+1)) (z : ℤ) (i j : Fin n) :
    0 ≤ mixed (high a b z) i j := by
  simp only [mixed,high,Fin.val_succ,Fin.val_castSucc,Nat.cast_add,Nat.cast_one]
  omega

lemma dense (hr : Rank r) (i j : Fin (n+1)) :
    (∃ u, PermCorner u ∧ u ≤ r ∧ u i j = r i j) ∧
    (∃ v, PermCorner v ∧ r ≤ v ∧ v i j = r i j) := by
  have h := bounds hr i j
  obtain ⟨hl,hh⟩ := sandwich hr i j
  refine ⟨⟨_,permOfNonneg (rankLow hr i j) (superLow _ _ _),hl,?_⟩,
    ⟨_,permOfNonneg (rankHigh hr i j) (superHigh _ _ _),hh,?_⟩⟩
  · unfold low
    omega
  · unfold high
    omega

end Quantum353


namespace Quantum353
open OMA.S_mo_353571
open scoped Kronecker

variable {L : Type} [Field L] (q x y : L)

set_option maxHeartbeats 2500000 in
theorem intertwiner : Affine q x y (R q x y) := by
  intro s
  refine ⟨?_,?_,?_⟩ <;> apply Matrix.ext <;>
    rintro ⟨i,j⟩ ⟨k,l⟩ <;> cases s <;> cases i <;> cases j <;> cases k <;> cases l <;>
    simp [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.kroneckerMap_apply,
      R,e,h,b,a,c,Matrix.one_apply] <;> ring

end Quantum353


namespace Quantum353
open OMA.S_mo_353571
open scoped Classical

/-! A strict reversal can only happen across opposite corners. In each
case the two original vertices are forced, as are the two new ones. -/

def Cell (u v w z : ℤ) : Prop :=
  (u ≤ v ∧ v ≤ u+1) ∧ (u ≤ w ∧ w ≤ u+1) ∧ (v ≤ z ∧ z ≤ v+1) ∧ (w ≤ z ∧ z ≤ w+1)

lemma cellRank {n : ℕ} {r : Grid n} (hr : Rank r) (i j : Fin n) :
    Cell (r i.castSucc j.castSucc) (r i.castSucc j.succ)
      (r i.succ j.castSucc) (r i.succ j.succ) := by
  have h (p : Fin n) (k : Fin (n+1)) :
      r p.castSucc k ≤ r p.succ k ∧ r p.succ k ≤ r p.castSucc k + 1 ∧
      r k p.castSucc ≤ r k p.succ ∧ r k p.succ ≤ r k p.castSucc + 1 := by
    have := (hr.2 p.castSucc k p.succ).1
    have := (hr.2 p.succ k p.castSucc).1
    have := (hr.2 k p.castSucc p.succ).2
    have := (hr.2 k p.succ p.castSucc).2
    simp only [Fin.val_succ,Fin.val_castSucc,Nat.cast_add,Nat.cast_one] at *
    omega
  exact ⟨(h j i.castSucc).2.2, ⟨(h i j.castSucc).1,(h i j.castSucc).2.1⟩,
    ⟨(h i j.succ).1,(h i j.succ).2.1⟩,(h j i.succ).2.2⟩

variable {L : Type} [Field L] (q x y : L)

lemma six (u : ℤ) :
    entry q x y u u u u = a q x y ∧
    entry q x y u (u+1) (u+1) (u+2) = a q x y ∧
    entry q x y u u (u+1) (u+1) = b q x y ∧
    entry q x y u (u+1) u (u+1) = b q x y ∧
    entry q x y u u u (u+1) = c q x y ∧
    entry q x y u (u+1) (u+1) (u+1) = c q x y := by
  have h : u+2-(u+1) = 1 := by omega
  simp [entry,R,h]

lemma lawCell {u v w z U V W Z : ℤ} (h : Cell u v w z) (H : Cell U V W Z) :
    entry q x y (min u U) (min v V) (min w W) (min z Z) *
      entry q x y (max u U) (max v V) (max w W) (max z Z) *
      (if opposite u U z Z then (a q x y)^2 else if opposite v V w W then (b q x y)^2 else 1) =
    entry q x y u v w z * entry q x y U V W Z *
      (if opposite u U z Z then (c q x y)^2 else if opposite v V w W then (c q x y)^2 else 1) := by
  unfold Cell at *
  by_cases ha : opposite u U z Z
  · rw [if_pos ha,if_pos ha]
    rcases ha with ha|ha
    · obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ :
          v = u+1 ∧ w = u+1 ∧ z = u+2 ∧ U = u+1 ∧ V = u+1 ∧ W = u+1 ∧ Z = u+1 := by omega
      obtain ⟨_,e1,_,_,_,e5⟩ := six q x y u
      have e0 := (six q x y (u+1)).1
      have e4 := (six q x y (u+1)).2.2.2.2.1
      rw [show u+1+1 = u+2 by omega] at e4
      simp only [min_eq_left (show u ≤ u+1 by omega),min_self,
        min_eq_right (show u+1 ≤ u+2 by omega), max_eq_right (show u ≤ u+1 by omega),
        max_self,max_eq_left (show u+1 ≤ u+2 by omega),e0,e1,e4,e5]
      ring
    · obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ :
          V = U+1 ∧ W = U+1 ∧ Z = U+2 ∧ u = U+1 ∧ v = U+1 ∧ w = U+1 ∧ z = U+1 := by omega
      obtain ⟨_,e1,_,_,_,e5⟩ := six q x y U
      have e0 := (six q x y (U+1)).1
      have e4 := (six q x y (U+1)).2.2.2.2.1
      rw [show U+1+1 = U+2 by omega] at e4
      simp only [min_eq_right (show U ≤ U+1 by omega),min_self,
        min_eq_left (show U+1 ≤ U+2 by omega),max_eq_left (show U ≤ U+1 by omega),
        max_self,max_eq_right (show U+1 ≤ U+2 by omega),e0,e1,e4,e5]
      ring
  rw [if_neg ha,if_neg ha]
  by_cases hb : opposite v V w W
  · rw [if_pos hb,if_pos hb]
    obtain ⟨_,_,e2,e3,e4,e5⟩ := six q x y u
    rcases hb with hb|hb
    · obtain ⟨a1,a2,a3,a4,a5,a6,a7⟩ :
          v = u ∧ w = u+1 ∧ z = u+1 ∧ U = u ∧ V = u+1 ∧ W = u ∧ Z = u+1 := by omega
      subst v w z U V W Z
      simp only [min_eq_left (show u ≤ u+1 by omega),min_eq_right (show u ≤ u+1 by omega),
        min_self,max_eq_left (show u ≤ u+1 by omega),max_eq_right (show u ≤ u+1 by omega),
        max_self,e2,e3,e4,e5]
      ring
    · obtain ⟨a1,a2,a3,a4,a5,a6,a7⟩ :
          v = u+1 ∧ w = u ∧ z = u+1 ∧ U = u ∧ V = u ∧ W = u+1 ∧ Z = u+1 := by omega
      subst v w z U V W Z
      simp only [min_eq_left (show u ≤ u+1 by omega),min_eq_right (show u ≤ u+1 by omega),
        min_self,max_eq_left (show u ≤ u+1 by omega),max_eq_right (show u ≤ u+1 by omega),
        max_self,e2,e3,e4,e5]
      ring
  rw [if_neg hb,if_neg hb]
  unfold opposite at ha hb
  rcases (show (u ≤ U ∧ v ≤ V ∧ w ≤ W ∧ z ≤ Z) ∨ (U ≤ u ∧ V ≤ v ∧ W ≤ w ∧ Z ≤ z)
      by omega) with ⟨hu,hv,hw,hz⟩|⟨hu,hv,hw,hz⟩
  · rw [min_eq_left hu,min_eq_left hv,min_eq_left hw,min_eq_left hz,
      max_eq_right hu,max_eq_right hv,max_eq_right hw,max_eq_right hz]
  · rw [min_eq_right hu,min_eq_right hv,min_eq_right hw,min_eq_right hz,
      max_eq_left hu,max_eq_left hv,max_eq_left hw,max_eq_left hz,mul_comm (entry _ _ _ U _ _ _)]

end Quantum353


namespace Quantum353
open OMA.S_mo_353571 Finset

variable {L : Type} [Field L] (q : L) {n : ℕ} (x y : Fin n → L)
    {r s : Grid n}

lemma law (hr : Rank r) (hs : Rank s) :
    let W := wt q x y
    let atCell := fun (f : L → L → L → L) (p : Pos n) => f q (x p.1) (y p.2)
    W (r ⊓ s) * W (r ⊔ s) * factors r s (atCell a) (atCell b) =
      W r * W s * factors r s (atCell c) (atCell c) := by
  dsimp only [wt,factors]
  simp only [← prod_mul_distrib]
  apply prod_congr rfl
  intro p _
  exact lawCell q (x p.1) (y p.2) (cellRank hr p.1 p.2) (cellRank hs p.1 p.2)

lemma nonzeroVertex (x y : L) {u v w z : ℤ} (h : Cell u v w z)
    (ha : a q x y ≠ 0) (hb : b q x y ≠ 0) (hc : c q x y ≠ 0) :
    entry q x y u v w z ≠ 0 := by
  obtain ⟨e0,e1,e2,e3,e4,e5⟩ := six q x y u
  unfold Cell at h
  have H : (v = u ∧ w = u ∧ z = u) ∨
      (v = u+1 ∧ w = u+1 ∧ z = u+2) ∨
      (v = u ∧ w = u+1 ∧ z = u+1) ∨
      (v = u+1 ∧ w = u ∧ z = u+1) ∨
      (v = u ∧ w = u ∧ z = u+1) ∨
      (v = u+1 ∧ w = u+1 ∧ z = u+1) := by omega
  rcases H with H|H|H|H|H|H <;> obtain ⟨e,f,g⟩ := H <;> rw [e,f,g]
  · exact e0.symm ▸ ha
  · exact e1.symm ▸ ha
  · exact e2.symm ▸ hb
  · exact e3.symm ▸ hb
  · exact e4.symm ▸ hc
  · exact e5.symm ▸ hc

lemma nonzeroWeight (x y : L) (hr : Rank r)
    (ha : a q x y ≠ 0) (hb : b q x y ≠ 0) (hc : c q x y ≠ 0) :
    wt q (fun _ => x) (fun _ => y) r ≠ 0 := by
  unfold wt
  exact prod_ne_zero_iff.mpr (fun p _ => nonzeroVertex q x y (cellRank hr p.1 p.2) ha hb hc)

end Quantum353


namespace Quantum353
open OMA.S_mo_353571

/-! The middle elements of each diamond differ by opposite unit
changes at two and only two positions. -/

variable {n : ℕ} {r s t : Grid n}

lemma squeezed (hl : r ⊓ s ≤ t) (hh : t ≤ r ⊔ s) (i j : Fin (n+1)) :
    min (r i j) (s i j) ≤ t i j ∧ t i j ≤ max (r i j) (s i j) :=
  ⟨hl i j,hh i j⟩

lemma twoBits (hr : PermCorner r) (hs : PermCorner s)
    (i j k l : Fin (n+1)) (e : r i j = s i j + 1) (f : s k l = r k l + 1)
    (ht : ∀ x y, (x = i ∧ y = j) ∨ (x = k ∧ y = l) ∨ r x y = s x y) :
    Diamond r s := by
  refine ⟨hr,hs,fun h => ?_,fun h => ?_,?_⟩
  · have : r i j ≤ s i j := h i j
    omega
  · have : s k l ≤ r k l := h k l
    omega
  intro t _ hl hh
  have aux (v : Grid n) (vl : r ⊓ s ≤ v) (vh : v ≤ r ⊔ s)
      (x : t i j = v i j) (y : t k l = v k l) : t = v := by
    funext a b
    rcases ht a b with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|he
    · exact x
    · exact y
    · have := squeezed hl hh a b
      have := squeezed vl vh a b
      omega
  have := squeezed hl hh i j
  have := squeezed hl hh k l
  rcases (show t i j = r i j ∨ t i j = s i j by omega) with ht|ht <;>
    rcases (show t k l = r k l ∨ t k l = s k l by omega) with hu|hu
  · exact Or.inr (Or.inl (aux r inf_le_left le_sup_left ht hu))
  · right; right; right
    apply aux _ (inf_le_sup) le_rfl
    · exact ht.trans (max_eq_left (show s i j ≤ r i j by omega)).symm
    · exact hu.trans (max_eq_right (show r k l ≤ s k l by omega)).symm
  · left
    apply aux _ le_rfl inf_le_sup
    · exact ht.trans (min_eq_right (show s i j ≤ r i j by omega)).symm
    · exact hu.trans (min_eq_left (show r k l ≤ s k l by omega)).symm
  · exact Or.inr (Or.inr (Or.inl (aux s inf_le_right le_sup_right ht hu)))

def p₁ : Grid 3 := ![![0,0,0,0],![0,1,1,1],![0,1,1,2],![0,1,2,3]]
def p₂ : Grid 3 := ![![0,0,0,0],![0,0,1,1],![0,1,2,2],![0,1,2,3]]
def p₃ : Grid 3 := ![![0,0,0,0],![0,0,1,1],![0,0,1,2],![0,1,2,3]]
def p₄ : Grid 3 := ![![0,0,0,0],![0,0,0,1],![0,1,1,2],![0,1,2,3]]

lemma upper : Diamond p₁ p₂ := by
  apply twoBits _ _ 1 1 2 2
  · decide
  · decide
  · decide
  · apply permOfNonneg
    · unfold Rank; decide
    · decide
  · apply permOfNonneg
    · unfold Rank; decide
    · decide

lemma lower : Diamond p₃ p₄ := by
  apply twoBits _ _ 1 2 2 1
  · decide
  · decide
  · decide
  · apply permOfNonneg
    · unfold Rank; decide
    · decide
  · apply permOfNonneg
    · unfold Rank; decide
    · decide

lemma central : p₁ ⊓ p₂ = p₃ ⊔ p₄ := by
  funext i j
  exact (show ∀ i j, min (p₁ i j) (p₂ i j) = max (p₃ i j) (p₄ i j) by decide) i j

end Quantum353


namespace Quantum353
open OMA.S_mo_353571 Finset
open scoped Classical

variable {L : Type} [Field L]

lemma factorsA (u v : L) : factors p₁ p₂ (fun _ => u) (fun _ => v) = u^2 := by
  have ha : ∀ p, crossA p₁ p₂ p ↔ p = (1,1) := by unfold crossA opposite; decide
  have hb : ∀ p, ¬crossB p₁ p₂ p := by unfold crossB opposite; decide
  simp [factors,ha,hb]

lemma factorsB (u v : L) : factors p₃ p₄ (fun _ => u) (fun _ => v) = v^2 := by
  have ha : ∀ p, ¬crossA p₃ p₄ p := by unfold crossA opposite; decide
  have hb : ∀ p, crossB p₃ p₄ p ↔ p = (1,1) := by unfold crossB opposite; decide
  simp [factors,ha,hb]

variable (q x y : L)

lemma readRatio {r s : Grid 3} (d : Diamond r s)
    (ha : a q x y ≠ 0) (hb : b q x y ≠ 0) (hc : c q x y ≠ 0)
    (u : L) (hu : factors r s (fun _ => a q x y) (fun _ => b q x y) = u^2)
    (hv : factors r s (fun _ => c q x y) (fun _ => c q x y) = (c q x y)^2) :
    ratio q x y r s = (u / c q x y)^2 := by
  have hr := d.1.1
  have hs := d.2.1.1
  have h := law q (fun _ => x) (fun _ => y) hr hs
  dsimp only at h
  rw [hu,hv] at h
  obtain ⟨hl,hh⟩ := closed hr hs
  have hlo := nonzeroWeight q x y hl ha hb hc
  have hhi := nonzeroWeight q x y hh ha hb hc
  dsimp only [ratio]
  rw [div_pow,div_eq_div_iff (mul_ne_zero hlo hhi) (pow_ne_zero 2 hc)]
  exact h.symm.trans (mul_comm _ _)

lemma parameter (ha : a q x y ≠ 0) (hb : b q x y ≠ 0) (hc : c q x y ≠ 0) :
    let A := (a q x y / c q x y)^2
    let B := (b q x y / c q x y)^2
    (A+B-1)^2 / (A*B) = (q+q⁻¹)^2 := by
  have hq : q ≠ 0 := by
    intro e
    exact hb (by simp [b,e])
  have key : q * (a q x y ^ 2 + b q x y ^ 2 - c q x y ^ 2) =
      a q x y * b q x y * (q^2+1) := by unfold a b c; ring
  dsimp only
  field_simp
  linear_combination (q * (a q x y ^ 2 + b q x y ^ 2 - c q x y ^ 2) +
    a q x y * b q x y * (q^2+1)) * key

end Quantum353


open OMA.S_mo_353571 Quantum353

theorem OMA.solution : type_of% @OMA.S_mo_353571.main := by
  refine ⟨fun n r hr => ⟨fun s hs => closed hr hs,dense hr⟩,
    fun L _ q x y => intertwiner q x y,
    fun L _ q n x y r s => law q x y,
    p₁,p₂,p₃,p₄,upper,lower,central,?_⟩
  intro L _ q x y h A B
  obtain ⟨⟨ha,hb⟩,hc⟩ := (show (a q x y ≠ 0 ∧ b q x y ≠ 0) ∧ c q x y ≠ 0
    by simpa only [ne_eq,mul_eq_zero,not_or] using h)
  have hA : A = (a q x y / c q x y)^2 :=
    readRatio q x y upper ha hb hc _ (factorsA _ _) (factorsA _ _)
  have hB : B = (b q x y / c q x y)^2 :=
    readRatio q x y lower ha hb hc _ (factorsB _ _) (factorsB _ _)
  refine ⟨hA,hB,?_⟩
  rw [hA,hB]
  exact parameter q x y ha hb hc
