-- Credit: @longvvy
import OMAReductions.R_Erdos128_erdos_128_R4_H2_R6
/-!
# Sparse halves for balanced pairs of wings

Choosing one wing from each pair gives an independent set of fixed size.
Relative to any subset X of the outside vertices, we can choose the wings
so that each selected vertex sees at most half of X.

If the outside has size at least 2n/5, take as many outside vertices as needed
and fill any deficit from the light wings. Otherwise, when all wings have size
at most n/10, start with one wing per pair and fill from the opposite wings.
In the remaining case, choose a set X of half the outside vertices avoiding
one large wing. That wing contributes no edges. The other selected wings have
k vertices in total, with k + |X| ≤ 2n/5, so at most k|X|/2 ≤ n²/50 edges
are induced. All halves are rounded down, including for odd n.
-/

open Finset OMA.R_Erdos128_erdos_128_R4

namespace OMA.BalancedWings

-- Each of k vertices sees at most half of an outside set of size a.
private lemma light_cost {n k a : ℕ} (h : 5 * (k + a) ≤ 2 * n) :
    50 * (k * (a / 2)) ≤ n ^ 2 := by
  have hs := Nat.pow_le_pow_left h 2
  have hd := Nat.mul_le_mul_left k (Nat.mul_div_le a 2)
  have hp : 25 * (k * a) ≤ n ^ 2 := by
    zify at hs ⊢
    nlinarith only [hs, sq_nonneg ((k : ℤ) - a)]
  linarith only [hd, hp]

-- If a ≥ 2n/5 and a + k ≤ n/2, then 5(4k + a) ≤ 4n.
private lemma outside_cost {n k a : ℕ} (ha : 2 * n ≤ 5 * a) (hk : a + k ≤ n / 2) :
    50 * (k * (a / 2)) ≤ n ^ 2 := by
  have h := light_cost (n := 2 * n) (k := 4 * k) (a := a) (by omega)
  linarith only [h]

private lemma small_cost {n k : ℕ} (hk : 5 * k ≤ n) :
    50 * (k * (n / 10)) ≤ n ^ 2 := by
  have h := Nat.mul_le_mul hk (Nat.mul_div_le n 10)
  linarith only [h]

variable {V : Type}

-- Take the less frequent bit, keeping the comparison with both bits.
private lemma minority (X : Finset V) (t : V → Bool) :
    ∃ b : Bool, #(X.filter (fun v => t v = b)) ≤ #X / 2 ∧
      ∀ c : Bool, #(X.filter (fun v => t v = b)) ≤ #(X.filter (fun v => t v = c)) := by
  have h := card_filter_add_card_filter_not (s := X) (fun v => t v = false)
  simp only [Bool.eq_true_eq_not_eq_false] at h
  rcases le_total #(X.filter (fun v => t v = false)) #(X.filter (fun v => t v = true))
    with hle | hle
  · exact ⟨false, by omega, by intro c; cases c <;> omega⟩
  · exact ⟨true, by omega, by intro c; cases c <;> omega⟩

private def Free (G : SimpleGraph V) (A : Finset V) : Prop :=
  ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v

variable [Fintype V] [DecidableEq V] {G : SimpleGraph V}

private def Sparse (G : SimpleGraph V) : Prop :=
  ∃ T : Finset V, #T = Fintype.card V / 2 ∧
    50 * (G.induce (T : Set V)).edgeSet.ncard ≤ Fintype.card V ^ 2

section Counting

variable [DecidableRel G.Adj]

-- Count each edge from its endpoint in B. A designated subset Z of B is free.
private lemma join {A B Z : Finset V} (ha : Free G A) (hb : Free G B)
    (hd : Disjoint A B) (hm : #A + #B = Fintype.card V / 2)
    (hz : Z ⊆ B) (hzero : ∀ v ∈ Z, #(A.filter (G.Adj v)) = 0)
    {d : ℕ} (hdeg : ∀ v ∈ B, #(A.filter (G.Adj v)) ≤ d)
    (hc : 50 * ((#B - #Z) * d) ≤ Fintype.card V ^ 2) : Sparse G := by
  refine ⟨A ∪ B, (card_union_of_disjoint hd).trans hm, ?_⟩
  have he := two_mul_induce_edgeSet_ncard G (A ∪ B)
  have hbb : ∑ v ∈ B, #(B.filter (G.Adj v)) = 0 := by
    refine sum_eq_zero fun v hv => card_eq_zero.mpr (filter_eq_empty_iff.mpr ?_)
    exact hb v hv
  rw [sum_adj_union_indep G hd ha, hbb, add_zero] at he
  have hsum : ∑ v ∈ B, #(A.filter (G.Adj v)) ≤ (#B - #Z) * d := by
    rw [← sum_sdiff hz, sum_eq_zero hzero, add_zero, ← card_sdiff_of_subset hz]
    simpa only [sum_const, smul_eq_mul] using
      (sum_le_sum (s := B \ Z) fun v hv => hdeg v (mem_sdiff.mp hv).1)
  omega

-- Fill A to the exact target size from B using a uniform degree bound.
private lemma fill {A B : Finset V} (ha : Free G A) (hb : Free G B)
    (hd : Disjoint A B) {k d : ℕ} (hm : #A + k = Fintype.card V / 2) (hk : k ≤ #B)
    (hdeg : ∀ v ∈ B, #(A.filter (G.Adj v)) ≤ d)
    (hc : 50 * (k * d) ≤ Fintype.card V ^ 2) : Sparse G := by
  obtain ⟨S, hs, hcard⟩ := exists_subset_card_eq hk
  refine join ha (fun u hu v hv => hb u (hs hu) v (hs hv)) (hd.mono_right hs)
    (by rwa [hcard]) (empty_subset S) (by simp) (fun v hv => hdeg v (hs hv)) ?_
  simpa only [card_empty, Nat.sub_zero, hcard] using hc

end Counting

variable {E I : Type} [DecidableEq E] [DecidableEq I] [Fintype I]

private def outside (f : V → E ⊕ I × Bool) : Finset V :=
  univ.filter fun v => (f v).isLeft

private def wing (f : V → E ⊕ I × Bool) (i : I) (b : Bool) : Finset V :=
  univ.filter fun v => f v = Sum.inr (i, b)

private def side (f : V → E ⊕ I × Bool) (p : I → Bool) : Finset V :=
  univ.biUnion fun i => wing f i (p i)

variable {f : V → E ⊕ I × Bool} {t : I → V → Bool}

private lemma mem_side {v : V} {p : I → Bool} :
    v ∈ side f p ↔ ∃ i, f v = Sum.inr (i, p i) := by
  simp [side, wing]

private lemma outside_disjoint (f : V → E ⊕ I × Bool) (p : I → Bool) :
    Disjoint (outside f) (side f p) := by
  refine disjoint_left.mpr fun v hv hw => ?_
  obtain ⟨i, hi⟩ := mem_side.mp hw
  simp [outside, hi] at hv

private lemma opposite_disjoint (f : V → E ⊕ I × Bool) (p : I → Bool) :
    Disjoint (side f p) (side f fun i => !(p i)) := by
  refine disjoint_left.mpr fun v hv hw => ?_
  obtain ⟨i, hi⟩ := mem_side.mp hv
  obtain ⟨j, hj⟩ := mem_side.mp hw
  obtain ⟨rfl, h⟩ := Prod.mk.inj (Sum.inr.inj (hi.symm.trans hj))
  simp at h

private lemma side_card (f : V → E ⊕ I × Bool) (p : I → Bool) :
    #(side f p) = ∑ i, #(wing f i (p i)) := by
  apply card_biUnion
  intro i _ j _ hij
  refine disjoint_left.mpr fun v hv hw => hij ?_
  exact (Prod.mk.inj (Sum.inr.inj ((mem_filter.mp hv).2.symm.trans (mem_filter.mp hw).2))).1

-- The tag t i v records the unique possible direction of an outside edge at pair i.
private structure Layout (G : SimpleGraph V) (f : V → E ⊕ I × Bool)
    (t : I → V → Bool) : Prop where
  balanced : ∀ i, #(wing f i false) = #(wing f i true)
  independent : Free G (outside f)
  inside : ∀ {u v i j b c}, f u = Sum.inr (i, b) → f v = Sum.inr (j, c) →
    G.Adj u v → i = j ∧ b ≠ c
  cross : ∀ {u v i b}, f u = Sum.inr (i, b) → v ∈ outside f → G.Adj u v → t i v = b

private lemma side_size (L : Layout G f t) (p : I → Bool) :
    #(outside f) + 2 * #(side f p) = Fintype.card V := by
  let q := fun i => !(p i)
  have heq : #(side f p) = #(side f q) := by
    rw [side_card, side_card]
    refine sum_congr rfl fun i _ => ?_
    unfold q
    cases p i
    · exact L.balanced i
    · exact (L.balanced i).symm
  have hall : outside f ∪ (side f p ∪ side f q) = univ := by
    refine eq_univ_of_forall fun v => ?_
    rcases hv : f v with e | ⟨i, b⟩
    · exact mem_union_left _ (by simp [outside, hv])
    apply mem_union_right
    by_cases h : b = p i
    · exact mem_union_left _ (mem_side.mpr ⟨i, by rw [hv, h]⟩)
    have hq : b = q i := Bool.eq_not_iff.mpr h
    exact mem_union_right _ (mem_side.mpr ⟨i, by rw [hv, hq]⟩)
  have hd : Disjoint (outside f) (side f p ∪ side f q) :=
    disjoint_union_right.mpr ⟨outside_disjoint f p, outside_disjoint f q⟩
  rw [two_mul, ← card_univ, ← hall, card_union_of_disjoint hd,
    card_union_of_disjoint (opposite_disjoint f p), ← heq]

private lemma side_free (L : Layout G f t) (p : I → Bool) : Free G (side f p) := by
  intro u hu v hv huv
  obtain ⟨i, hi⟩ := mem_side.mp hu
  obtain ⟨j, hj⟩ := mem_side.mp hv
  obtain ⟨rfl, h⟩ := L.inside hi hj huv
  exact h rfl

-- The second conclusion lets us compare with an avoided wing in any one pair.
private lemma light_side [DecidableRel G.Adj] (L : Layout G f t)
    {X : Finset V} (hx : X ⊆ outside f) :
    ∃ p : I → Bool,
      (∀ v ∈ side f p, #(X.filter (G.Adj v)) ≤ #X / 2) ∧
      ∀ i b, ∀ v ∈ wing f i (p i), #(X.filter (G.Adj v)) ≤
        #(X.filter (fun u => t i u = b)) := by
  choose p hp hmin using fun i => minority X (t i)
  have hsub (i : I) (v : V) (hv : f v = Sum.inr (i, p i)) :
      X.filter (G.Adj v) ⊆ X.filter (fun u => t i u = p i) := by
    intro u hu
    obtain ⟨hu, hadj⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨hu, L.cross hv (hx hu) hadj⟩
  refine ⟨p, ?_, ?_⟩
  · intro v hv
    obtain ⟨i, hi⟩ := mem_side.mp hv
    exact (card_le_card (hsub i v hi)).trans (hp i)
  · intro i b v hv
    exact (card_le_card (hsub i v (mem_filter.mp hv).2)).trans (hmin i b)

private lemma many_outside (L : Layout G f t)
    (ha : 2 * Fintype.card V ≤ 5 * #(outside f)) : Sparse G := by
  classical
  by_cases h : Fintype.card V / 2 ≤ #(outside f)
  · exact fill (A := ∅) (d := 0) (by simp [Free]) L.independent (by simp)
      (by simp) h (by simp) (by simp)
  obtain ⟨p, hp, _⟩ := light_side L (Subset.rfl : outside f ⊆ outside f)
  have hs := side_size L p
  refine fill L.independent (side_free L p) (outside_disjoint f p)
    (k := Fintype.card V / 2 - #(outside f)) (by omega) (by omega) hp ?_
  exact outside_cost ha (by omega)

private lemma small_wings (L : Layout G f t)
    (ha : 5 * #(outside f) < 2 * Fintype.card V)
    (hs : ∀ i, 10 * #(wing f i false) ≤ Fintype.card V) : Sparse G := by
  classical
  let p : I → Bool := fun _ => false
  let q : I → Bool := fun i => !(p i)
  have hp := side_size L p
  have hq := side_size L q
  refine fill (side_free L p) (side_free L q) (opposite_disjoint f p)
    (k := #(outside f) / 2) (d := Fintype.card V / 10)
    (by omega) (by omega) ?_ (small_cost (by omega))
  intro v hv
  obtain ⟨i, hi⟩ := mem_side.mp hv
  have hsub : (side f p).filter (G.Adj v) ⊆ wing f i false := by
    intro u hu
    obtain ⟨hu, hadj⟩ := mem_filter.mp hu
    obtain ⟨j, hj⟩ := mem_side.mp hu
    obtain ⟨rfl, _⟩ := L.inside hi hj hadj
    exact mem_filter.mpr ⟨mem_univ _, hj⟩
  exact (card_le_card hsub).trans (by have := hs i; omega)

-- Select half of the outside vertices whose tags avoid the same wing of pair j.
-- Its light wing then contributes no edges, even if the minority bit is tied.
private lemma large_wing (L : Layout G f t) (j : I)
    (hj : Fintype.card V ≤ 10 * #(wing f j false)) : Sparse G := by
  classical
  obtain ⟨b, hb, _⟩ := minority (outside f) (t j)
  have hbig : #(outside f) / 2 ≤ #((outside f).filter (fun u => ¬ t j u = b)) := by
    have := card_filter_add_card_filter_not (s := outside f) (fun u => t j u = b)
    omega
  obtain ⟨X, hx, hcard⟩ := exists_subset_card_eq hbig
  have hx' : X ⊆ outside f := hx.trans (filter_subset _ _)
  have havoid : X.filter (fun u => t j u = b) = ∅ :=
    filter_eq_empty_iff.mpr fun _ hu => (mem_filter.mp (hx hu)).2
  obtain ⟨p, hp, hmin⟩ := light_side L hx'
  have hs := side_size L p
  have hz : wing f j (p j) ⊆ side f p :=
    fun _ hv => mem_side.mpr ⟨j, (mem_filter.mp hv).2⟩
  have heq : #(wing f j (p j)) = #(wing f j false) := by
    cases p j
    · rfl
    · exact (L.balanced j).symm
  refine join (A := X) (fun u hu v hv => L.independent u (hx' hu) v (hx' hv))
    (side_free L p) ((outside_disjoint f p).mono_left hx') (by omega) hz ?_ hp ?_
  · intro v hv
    have h := hmin j b v hv
    rw [havoid, card_empty] at h
    exact Nat.eq_zero_of_le_zero h
  · have hle := card_le_card hz
    exact light_cost (by omega)

end OMA.BalancedWings

open OMA.BalancedWings

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R4_H2_R6.H1 := by
  intro V _ _ G _ E I _ _ _ _ bits f allowed balanced
  let t (i : I) (v : V) : Bool := (f v).elim (fun e => bits e i) (fun _ => false)
  have L : Layout G f t := by
    refine ⟨balanced, ?_, ?_, ?_⟩
    · intro u hu v hv hadj
      have h := allowed u v hadj
      cases h₁ : f u <;> cases h₂ : f v <;> simp [outside, h₁, h₂] at hu hv h
    · intro u v i j b c hu hv hadj
      simpa [hu, hv] using allowed u v hadj
    · intro u v i b hu hv hadj
      have h := allowed u v hadj
      cases h₂ : f v with
      | inl e => simpa [t, hu, h₂] using h
      | inr w => simp [outside, h₂] at hv
  by_cases ha : 2 * Fintype.card V ≤ 5 * #(outside f)
  · exact many_outside L ha
  by_cases hs : ∀ i, 10 * #(wing f i false) ≤ Fintype.card V
  · exact small_wings L (lt_of_not_ge ha) hs
  push Not at hs
  obtain ⟨j, hj⟩ := hs
  exact large_wing L j hj.le
