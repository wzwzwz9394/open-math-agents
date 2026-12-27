import OMAReductions.R_finance_monotone_count_vector_blocks_R1

/-!
# Tight boundary profiles and the assignment of middle labels

Reduction of finance-monotone-count-vector-blocks.R1.H1
Credit: @minimumnz
Source: https://zenodo.org/records/24852671, Conjecture 2.27.

For 1 ≤ h and n*h < c put s = c - n*h. The cut slack is the sum of
min (v-h) s with multiplicities, minus s*m. This is the boundary inequality
in the parent discussion by @brownjasonlee. The prefix calculation below
shows that a nonpositive slack forces s = 1 and just two levels of counts.
The proof uses @Zac0dev's layer decomposition in the imported reduction.

At equality every row has one large label. The smaller labels have to fill
r = n-1 places with every sum from 0 to r*h, with equal multiplicities.
Start with balanced rows. Replace a pair of sum t by min t h and t-h
using natural subtraction. Separate even and odd h to recover the required
counts throughout the interval. The two endpoint counts follow from the
total mass and weight.

For strict cuts, put the labels c and c-1 in their forced rows. Extend
the observation by @Harry-Jing about the two lowest labels to the three
lowest labels. Row i with f units of sum and k places remaining needs
between f-k and f/2 twos, inclusive. Once middle labels have been placed,
only aggregate bounds and local capacity need checking. Both hypotheses
deal only the labels in [3,c-2]. The sparse case has a parity constraint.

Details of the equality argument were shared in notes 3210059 and 3210124
on the parent problem. No assertion about the other step with K < c.
-/

namespace OMA.R_finance_monotone_count_vector_blocks_R1_H1_R1

open Finset OMA.S_finance_monotone_count_vector_blocks
open OMA.R_finance_monotone_count_vector_blocks_R1 (layerWeight)

private lemma rise_sum (p h : ℕ) :
    2 * (∑ v ∈ range (p+1), (v-h)) = (p-h)*(p-h+1) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [sum_range_succ, mul_add, ih]
    by_cases he : p < h
    · rw [show p-h=0 by omega, show p+1-h=0 by omega]
    · rw [show p+1-h=p-h+1 by omega]
      ring

private lemma cap_sum (p h s : ℕ) :
    2 * (∑ v ∈ range (p+1), min (v-h) s) + (p-(h+s))*(p-(h+s)+1) =
      (p-h)*(p-h+1) := by
  rw [← rise_sum, ← rise_sum p h, ← mul_add, ← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun v _ => by omega

private lemma plateau_aux (n h s u : ℤ) (hn : 3 ≤ n) (hh : 1 ≤ h)
    (hs : 1 ≤ s) (hu : 0 ≤ u) :
    let G := h*((n*h+1)*((s-n*u)*(s-n*u-1) + n*(n-1)*u) + (n-1)*s*(s-1))
    0 ≤ G ∧ (G = 0 → s = 1 ∧ u = 0) := by
  have hz : 0 ≤ (s-n*u)*(s-n*u-1) := by
    by_cases e : 0 < s-n*u
    · exact mul_nonneg e.le (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have hn' : 0 < n - 1 := by omega
  have hs' : 0 ≤ s - 1 := by omega
  intro G
  constructor
  · unfold G; positivity
  · intro hg
    constructor
    · by_contra! he
      have : 0 < s - 1 := by omega
      have : 0 < G := by unfold G; positivity
      omega
    · by_contra! he
      have : 0 < u := by omega
      have : 0 < G := by unfold G; positivity
      omega

private lemma cut_prefix_factor (n h s c p : ℕ) (hn : 3 ≤ n) (hh : 1 ≤ h) (hs : 1 ≤ s)
    (hc : c = n*h+s) (hp : p ≤ c) :
    let Q : ℤ := ↑(∑ v ∈ range (p+1), min (v-h) s)
    let F := 2*(c : ℤ)*(c+1)*Q + (p+1)*(2*h*s*c - s*(2*c-s+1)*p)
    0 ≤ F ∧ (F = 0 → p = c ∨ (s = 1 ∧ p = h)) := by
  intro Q F
  have ec : (c : ℤ) = n*h+s := by exact_mod_cast hc
  have cb : h+s ≤ c := by nlinarith
  have cp : 0 < (c : ℤ) := by omega
  have sp : 0 < (s : ℤ) := by omega
  have hq : 2*Q + (↑(p-(h+s)) : ℤ)*(↑(p-(h+s))+1) = ↑(p-h)*(↑(p-h)+1) := by
    unfold Q
    exact_mod_cast cap_sum p h s
  by_cases eh : p < h
  · have hq' : Q = 0 := by
      rw [show p-h=0 by omega, show p-(h+s)=0 by omega] at hq
      omega
    have eq : F = s*(p+1)*(2*(c : ℤ)*(h-p) + p*(s-1)) := by
      unfold F; rw [hq']; ring
    have hn1 : 0 < (h : ℤ) - p := by omega
    have hn2 : 0 ≤ (s : ℤ) - 1 := by omega
    have hf : 0 < F := by rw [eq]; positivity
    exact ⟨hf.le,fun h0 => by omega⟩
  by_cases eu : p < h+s
  · let u : ℤ := p-h
    have hu : 0 ≤ u := by unfold u; omega
    have hu' : (p : ℤ) = h+u := by unfold u; ring
    rw [show (↑(p-h) : ℤ)=u by unfold u; omega, show p-(h+s)=0 by omega] at hq
    have eq : (n : ℤ)*F = h*((n*(h : ℤ)+1)*((s-n*u)*(s-n*u-1) + n*(n-1)*u)
        + (n-1)*s*(s-1)) := by
      unfold F
      rw [ec, hu']
      linear_combination (n:ℤ)*(n*h+s)*(n*h+s+1)*hq
    have hw := plateau_aux n h s u (by omega) (by omega) (by omega) hu
    rw [← eq] at hw
    refine ⟨nonneg_of_mul_nonneg_right hw.1 (by omega),?_⟩
    intro he
    have hf := hw.2 (by rw [he,mul_zero])
    omega
  have e1 : (↑(p-h) : ℤ) = p-h := by omega
  have e2 : (↑(p-(h+s)) : ℤ) = p-h-s := by omega
  rw [e1,e2] at hq
  let X : ℤ := (2*c-s+1)*(p+1)-c*(2*h+s+1)
  have eq : F = (c-p)*s*X := by
    unfold F X
    linear_combination (c:ℤ)*(c+1)*hq
  have xp : 0 < X := by
    have hx : X = (s-1)*(c-h-s)+(2*c-s+1)*(p+1-h-s) := by unfold X; ring
    have n1 : 0 ≤ (s : ℤ)-1 := by omega
    have n2 : 0 ≤ (c : ℤ)-h-s := by omega
    have n3 : 0 < 2*(c : ℤ)-s+1 := by omega
    have n4 : 0 < (p : ℤ)+1-h-s := by omega
    rw [hx]; positivity
  rw [eq]
  have le : 0 ≤ (c : ℤ) - p := by omega
  refine ⟨by positivity, fun hf => Or.inl ?_⟩
  by_contra! he
  have hp' : 0 < (c : ℤ)-p := by omega
  have : 0 < ((c:ℤ)-p)*s*X := by positivity
  omega

-- The prefix decomposition is that of @Zac0dev, layerWeight in the parent reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/reductions/finance-monotone-count-vector-blocks.R1.lean#L132-L149 (via LTS Wiki)
private lemma cut_totals (n c m : ℕ) (y d : ℕ → ℕ)
    (hy : ∀ v < c, y (v+1) ≤ y v)
    (hd : ∀ v < c, d v = y v - y (v+1)) (hd' : d c = y c)
    (hM : ∑ v ∈ range (c+1), y v = n*m)
    (hW : ∑ v ∈ range (c+1), v*y v = c*m) :
    (∑ p ∈ range (c+1), (d p : ℤ)*(p+1)) = (n : ℤ)*m ∧
    (∑ p ∈ range (c+1), (d p : ℤ)*(p+1)*p) = 2*(c : ℤ)*m := by
  have ma := layerWeight c y d (fun _ => 1) hy hd hd'
  have wt := layerWeight c y d (fun v => v) hy hd hd'
  simp only [sum_const, card_range, smul_eq_mul, mul_one, one_mul, hM] at ma
  rw [hW] at wt
  refine ⟨by exact_mod_cast ma, ?_⟩
  have w : (∑ p ∈ range (c+1), d p * (p+1)*p) = 2*c*m := by
    rw [mul_assoc, ← wt, mul_sum]
    apply sum_congr rfl
    intro p _
    have ht := sum_range_id_mul_two (p+1)
    rw [Nat.add_sub_cancel] at ht
    rw [mul_assoc, ← ht]
    ring
  exact_mod_cast w

private lemma cut_expansion (n c m h s : ℕ) (y d : ℕ → ℕ)
    (hc : c = n*h+s)
    (hy : ∀ v < c, y (v+1) ≤ y v)
    (hd : ∀ v < c, d v = y v - y (v+1)) (hd' : d c = y c)
    (ma : (∑ p ∈ range (c+1), (d p : ℤ)*(p+1)) = (n : ℤ)*m)
    (wt : (∑ p ∈ range (c+1), (d p : ℤ)*(p+1)*p) = 2*(c : ℤ)*m) :
    let Q := fun p => (↑(∑ v ∈ range (p+1), min (v-h) s) : ℤ)
    let F := fun p : ℕ => 2*(c : ℤ)*(c+1)*Q p + (p+1)*(2*h*s*c - s*(2*c-s+1)*p)
    ∑ p ∈ range (c+1), (d p : ℤ)*F p =
      2*(c : ℤ)*(c+1)*((↑(∑ v ∈ range (c+1), min (v-h) s*y v) : ℤ)-s*m) := by
  intro Q F
  have ec : (c : ℤ) = n*h+s := by exact_mod_cast hc
  have qm : (∑ p ∈ range (c+1), (d p : ℤ)*Q p) =
      ↑(∑ v ∈ range (c+1), min (v-h) s*y v) := by
    unfold Q
    exact_mod_cast layerWeight c y d (fun v => min (v-h) s) hy hd hd'
  calc
    _ = 2*(c : ℤ)*(c+1)*(∑ p ∈ range (c+1), (d p : ℤ)*Q p) +
        2*h*s*(c:ℤ)*(∑ p ∈ range (c+1), (d p : ℤ)*(p+1)) -
        s*(2*(c:ℤ)-s+1)*(∑ p ∈ range (c+1), (d p : ℤ)*(p+1)*p) := by
      rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      apply sum_congr rfl
      intro p _
      unfold F
      ring
    _ = _ := by rw [ma,wt,qm]; linear_combination -2*(s:ℤ)*c*m*ec

private lemma cut_flat (n c m h s : ℕ) (y : ℕ → ℕ)
    (hn : 3 ≤ n) (hm : 1 ≤ m) (hh : 1 ≤ h) (hs : 1 ≤ s) (hc : c = n*h+s)
    (hy : ∀ v < c, y (v+1) ≤ y v)
    (hM : ∑ v ∈ range (c+1), y v = n*m)
    (hW : ∑ v ∈ range (c+1), v*y v = c*m)
    (hbad : ∑ v ∈ range (c+1), min (v-h) s*y v ≤ s*m) :
    s = 1 ∧ (∑ v ∈ range (c+1), min (v-h) s*y v) = s*m ∧
    ∀ v < c, v ≠ h → y (v+1) = y v := by
  let d := fun p => if p = c then y p else y p - y (p+1)
  have hd : ∀ v < c, d v = y v - y (v+1) := fun v hv => if_neg hv.ne
  have hd' : d c = y c := if_pos rfl
  obtain ⟨ma,wt⟩ := cut_totals n c m y d hy hd hd' hM hW
  let Q := fun p => (↑(∑ v ∈ range (p+1), min (v-h) s) : ℤ)
  let F := fun p : ℕ => 2*(c : ℤ)*(c+1)*Q p + (p+1)*(2*h*s*c - s*(2*c-s+1)*p)
  have ex : ∑ p ∈ range (c+1), (d p : ℤ)*F p =
      2*(c : ℤ)*(c+1)*((↑(∑ v ∈ range (c+1), min (v-h) s*y v) : ℤ)-s*m) :=
    cut_expansion n c m h s y d hc hy hd hd' ma wt
  have nn : ∀ p ∈ range (c+1), 0 ≤ (d p : ℤ)*F p := by
    intro p hp
    exact mul_nonneg (by positivity)
      (cut_prefix_factor n h s c p hn hh hs hc (Nat.le_of_lt_succ (mem_range.mp hp))).1
  have nc : 0 < (c : ℤ) := by omega
  have zero : (∑ p ∈ range (c+1), (d p : ℤ)*F p) = 0 := by
    refine le_antisymm ?_ (sum_nonneg nn)
    rw [ex]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (sub_nonpos.mpr (by exact_mod_cast hbad))
  have flat : ∀ p < c, d p ≠ 0 → s = 1 ∧ p = h := by
    intro p hp hd0
    have zh := (sum_eq_zero_iff_of_nonneg nn).mp zero p (mem_range.mpr (by omega))
    have zf := (mul_eq_zero.mp zh).resolve_left (by exact_mod_cast hd0)
    exact ((cut_prefix_factor n h s c p hn hh hs hc hp.le).2 zf).resolve_left hp.ne
  have jump : ∃ p < c, d p ≠ 0 := by
    by_contra! hj
    have rel : (∑ p ∈ range (c+1), (d p : ℤ)*(p+1)*p) =
        (∑ p ∈ range (c+1), (d p : ℤ)*(p+1)) * c := by
      rw [sum_mul]
      apply sum_congr rfl
      intro p hp
      rcases (Nat.le_of_lt_succ (mem_range.mp hp)).eq_or_lt with rfl | he
      · rfl
      · simp [hj p he]
    rw [ma,wt] at rel
    have hn' : 0 < (n : ℤ) - 2 := by omega
    have hm' : 0 < (m : ℤ) := by omega
    have pos : 0 < ((n:ℤ)-2)*m*c := by positivity
    linarith only [pos, rel]
  obtain ⟨p,hp,hp'⟩ := jump
  refine ⟨(flat p hp hp').1, ?_, ?_⟩
  · rw [ex] at zero
    have hz := (mul_eq_zero.mp zero).resolve_left (by positivity)
    exact_mod_cast sub_eq_zero.mp hz
  · intro v hv vh
    have dv := hd v hv
    have vy := hy v hv
    by_contra! hz
    exact vh (flat v hv (by omega)).2

private lemma equality_histogram (n c m h : ℕ) (y : ℕ → ℕ)
    (hn : 3 ≤ n) (hm : 1 ≤ m) (hh : 1 ≤ h) (hc : n*h < c)
    (hy : ∀ v < c, y (v+1) ≤ y v)
    (hM : ∑ v ∈ range (c+1), y v = n*m)
    (hW : ∑ v ∈ range (c+1), v*y v = c*m)
    (hbad : ∑ v ∈ range (c+1), min (v-h) (c-n*h)*y v ≤ (c-n*h)*m) :
    c = n*h+1 ∧ m = ((n-1)*h+1)*y c ∧ (h+1)*y 0 = (n-1)*m ∧
    ∀ v ≤ c, y v = if v ≤ h then y 0 else y c := by
  obtain ⟨e,w,f⟩ := cut_flat n c m h (c-n*h) y hn hm hh (by omega)
    (by omega) hy hM hW hbad
  have hn1 : n-1+1 = n := by omega
  have ce : c = n*h+1 := by omega
  have ch : c = h + ((n-1)*h+1) := by
    have := congrArg (fun t => t*h) hn1
    simp only [add_mul, one_mul] at this
    omega
  have fst : ∀ v ≤ h, y v = y 0 := by
    intro v hv
    induction v with
    | zero => rfl
    | succ v ih => exact (f v (by omega) (by omega)).trans (ih (by omega))
  have snd : ∀ v ≤ c, h < v → y v = y c := by
    intro v hv
    induction hv using Nat.decreasingInduction with
    | self => intro _; rfl
    | of_succ v hv ih =>
      intro hv'
      exact (f v hv (by omega)).symm.trans (ih (by omega))
  have sc : c+1 = h+1 + ((n-1)*h+1) := by omega
  have sm : ∑ v ∈ range ((n-1)*h+1), y (h+1+v) = ((n-1)*h+1)*y c := by
    exact (sum_congr rfl (g := fun _ => y c) (fun v hv =>
      snd (h+1+v) (by have := mem_range.mp hv; omega) (by omega))).trans (by simp)
  have ml : m = ((n-1)*h+1)*y c := by
    rw [e, one_mul, sc, sum_range_add] at w
    have sz : ∑ v ∈ range (h+1), min (v-h) 1*y v = 0 := by
      apply sum_eq_zero
      intro v hv
      have := mem_range.mp hv
      simp [show v-h=0 by omega]
    rw [sz,zero_add] at w
    rw [← w, ← sm]
    exact sum_congr rfl fun v _ => by rw [show min (h+1+v-h) 1 = 1 by omega,one_mul]
  refine ⟨ce,ml,?_,fun v hv => ?_⟩
  · have sf : ∑ v ∈ range (h+1), y v = (h+1)*y 0 :=
      (sum_congr rfl (g := fun _ => y 0) (fun v hv =>
        fst v (Nat.le_of_lt_succ (mem_range.mp hv)))).trans (by simp)
    rw [sc, sum_range_add, sf, sm, ← ml] at hM
    rw [Nat.sub_mul,one_mul]
    omega
  · split
    · exact fst v (by assumption)
    · exact snd v hv (by omega)

private lemma ticket_counts (r h A B : ℕ) (hr : 2 ≤ r) (hh : 1 ≤ h)
    (hA : (h+1)*A = r*((r*h+1)*B)) :
    ∃ a b : ℕ, r*r*B = A+a+b ∧ (h%2 = 0 → a = b) ∧
      2*(a+2*b) ≤ r*(r-1)*B ∧ 6*b ≤ r*(r-1)*B := by
  have he : (h+1)*(r*r*B) = (h+1)*A + r*(r-1)*B := by
    rw [hA]
    cases r with
    | zero => simp
    | succ r => rw [Nat.add_sub_cancel]; ring
  let d := r*r*B - A
  have da : A ≤ r*r*B := Nat.le_of_mul_le_mul_left
    (show (h+1)*A ≤ (h+1)*(r*r*B) by omega) (by omega)
  have ed : (h+1)*d = r*(r-1)*B := by
    unfold d; rw [Nat.mul_sub, he, Nat.add_sub_cancel_left]
  have e0 : r*r*B = A+d := by unfold d; omega
  by_cases hv : h%2 = 0
  · have ev : d%2 = 0 := by
      have e := congrArg (fun t => t%2) ed
      rw [Nat.mul_mod (h+1) d 2, Nat.mul_mod (r*(r-1)) B 2,
        Nat.mul_mod r (r-1) 2] at e
      have hd : (h+1)%2 = 1 := by omega
      have em : (r%2*((r-1)%2))%2 = 0 := by
        rcases (show r%2 = 0 ∨ (r-1)%2 = 0 by omega) with e | e <;> simp [e]
      simpa [hd,em] using e
    have le : 3*d ≤ r*(r-1)*B := by rw [← ed]; exact Nat.mul_le_mul_right d (by omega)
    exact ⟨d/2,d/2,by omega,fun _ => rfl,by omega,by omega⟩
  · have le : 2*d ≤ r*(r-1)*B := by rw [← ed]; exact Nat.mul_le_mul_right d (by omega)
    exact ⟨d,0,by omega,fun hz => (hv hz).elim,by omega,by omega⟩

private lemma cross_stock (r : ℕ) :
    r*(r-1) ≤ 6 * ∑ k ∈ range r, min k (r-k) := by
  let t := r/2
  have hl : t+t ≤ r := by unfold t; omega
  have hu : r ≤ t+t+1 := by unfold t; omega
  have st : t*t ≤ ∑ k ∈ range (t+t), min k (r-k) := by
    rw [sum_range_add, ← sum_add_distrib]
    calc
      _ = ∑ _ ∈ range t, t := by simp
      _ ≤ _ := sum_le_sum fun k hk => by have := mem_range.mp hk; omega
  have su := sum_le_sum_of_subset_of_nonneg (range_mono hl)
    (f := fun k => min k (r-k)) (by intros; omega)
  have ub := Nat.mul_le_mul hu (show r-1 ≤ t+t by omega)
  have tl : t ≤ t*t := Nat.le_mul_self t
  nlinarith

private lemma half_stock (r : ℕ) :
    2*(∑ k ∈ range r, ((r-k)/2 + k/2)) = r*(r-1) := by
  have eq : (∑ k ∈ range r, (r-k)/2) = ∑ k ∈ range r, (k+1)/2 := by
    rw [← sum_range_reflect (fun k => (k+1)/2) r]
    exact sum_congr rfl fun k hk => by have := mem_range.mp hk; omega
  rw [sum_add_distrib,eq,← sum_add_distrib]
  have t : (∑ k ∈ range r, ((k+1)/2+k/2)) = ∑ k ∈ range r, k :=
    sum_congr rfl fun k _ => by omega
  rw [t, mul_comm, sum_range_id_mul_two]
private lemma sum_bounds_pick {ι : Type} (s : Finset ι) (l u : ι → ℕ) (t : ℕ)
    (h : ∀ i ∈ s, l i ≤ u i)
    (hl : ∑ i ∈ s, l i ≤ t) (hu : t ≤ ∑ i ∈ s, u i) :
    ∃ d : ι → ℕ, (∀ i ∈ s, l i ≤ d i ∧ d i ≤ u i) ∧ ∑ i ∈ s, d i = t := by
  classical
  induction s using Finset.induction_on generalizing t with
  | empty =>
    simp at hu
    exact ⟨l, by simp, by simp [hu]⟩
  | @insert i s hi ih =>
    rw [sum_insert hi] at hl hu
    have h0 := h i (mem_insert_self i s)
    have hv : ∀ j ∈ s, l j ≤ u j := fun j hj => h j (mem_insert_of_mem hj)
    have h1 := sum_le_sum hv
    let x := min (u i) (t - ∑ j ∈ s, l j)
    have hx : l i ≤ x ∧ x ≤ u i ∧ x ≤ t := by unfold x; omega
    obtain ⟨d, hd, he⟩ := ih (t - x) hv (by unfold x; omega) (by unfold x; omega)
    refine ⟨fun j => if j = i then x else d j, ?_, ?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · simp [hx]
      · simpa only [if_neg (ne_of_mem_of_not_mem hj hi)] using hd j hj
    · rw [sum_insert hi, if_pos rfl]
      have heq : (∑ j ∈ s, if j = i then x else d j) = ∑ j ∈ s, d j :=
        sum_congr rfl fun j hj => if_neg (ne_of_mem_of_not_mem hj hi)
      rw [heq, he]
      omega


private lemma copies_sum (r B : ℕ) (f : ℕ → ℕ) :
    (∑ g : Fin r × Fin B, f g.1.val) = (∑ k ∈ range r, f k)*B := by
  rw [Fintype.sum_prod_type]
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  rw [← mul_sum, Fin.sum_univ_eq_sum_range f, mul_comm]

private lemma paired_stock (r B a b : ℕ) (ha : 2*(a+2*b) ≤ r*(r-1)*B)
    (hb : 6*b ≤ r*(r-1)*B) :
    ∃ W U V : Fin r × Fin B → ℕ,
      (∀ g, 2*W g + V g ≤ r-g.1.val ∧ 2*U g + V g ≤ g.1.val) ∧
      (∑ g, (W g + U g)) = a ∧ ∑ g, V g = b := by
  let M := fun g : Fin r × Fin B => min g.1.val (r-g.1.val)
  have mx : b ≤ ∑ g, M g := by
    unfold M
    rw [copies_sum r B (fun k => min k (r-k))]
    have ee := Nat.mul_le_mul_right B (cross_stock r)
    rw [mul_assoc 6] at ee
    omega
  obtain ⟨V,hV,ev⟩ := sum_bounds_pick univ (fun _ => 0) M b
    (fun _ _ => Nat.zero_le _) (by simp) mx
  let L := fun g : Fin r × Fin B => (r-g.1.val-V g)/2
  let R := fun g : Fin r × Fin B => (g.1.val-V g)/2
  have hcap : a ≤ ∑ g, (L g+R g) := by
    have st : 2*(∑ g : Fin r × Fin B, ((r-g.1.val)/2 + g.1.val/2)) = r*(r-1)*B := by
      rw [copies_sum r B (fun k => (r-k)/2 + k/2), ← mul_assoc, half_stock]
    have el : (∑ g : Fin r × Fin B, ((r-g.1.val)/2 + g.1.val/2)) ≤
        ∑ g, (L g + R g + 2*V g) :=
      sum_le_sum fun g _ => by dsimp [L,R]; omega
    rw [sum_add_distrib (g := fun g => 2*V g), ← mul_sum, ev] at el
    omega
  obtain ⟨P,hP,ep⟩ := sum_bounds_pick univ (fun _ => 0) (fun g => L g + R g) a
    (fun _ _ => Nat.zero_le _) (by simp) hcap
  let W := fun g => min (L g) (P g)
  let U := fun g => P g - W g
  refine ⟨W,U,V,?_,?_,ev⟩
  · intro g
    have hv : V g ≤ min g.1.val (r-g.1.val) := (hV g (mem_univ _)).2
    have hp := (hP g (mem_univ _)).2
    dsimp [U,W,L,R] at hp ⊢
    omega
  · rw [← ep]
    exact sum_congr rfl fun g _ => by dsimp [U,W]; omega

private lemma level_pair_hit (h j e a : ℕ) (hj : 1 ≤ j) (hj' : j < 2*h) (he : e ≤ 2) :
    (∑ i ∈ range h, if 2*i+e = j then a else 0) =
      if j%2 = e%2 then a else 0 := by
  split
  · calc
      _ = ∑ i ∈ range h, if i = (j-e)/2 then a else 0 := by
        exact sum_congr rfl fun i _ => by split <;> split <;> omega
      _ = a := by rw [sum_ite_eq', if_pos (mem_range.mpr (by omega))]
  · exact sum_eq_zero fun i _ => if_neg (by omega)

private lemma spread_hits (h j e a : ℕ) (hj : 1 ≤ j) (hj' : j < h) (he : e ≤ 2) :
    (∑ i ∈ range h, Multiset.count j (Multiset.replicate a (min (2*i+e) h) +
        Multiset.replicate a (2*i+e-h))) =
      (if j%2 = e%2 then a else 0) + (if (j+h)%2 = e%2 then a else 0) := by
  rw [← level_pair_hit h j e a hj (by omega) he,
      ← level_pair_hit h (j+h) e a (by omega) (by omega) he, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [Multiset.count_add, Multiset.count_replicate,
    show (min (2*i+e) h = j) ↔ (2*i+e = j) by omega,
    show (2*i+e-h = j) ↔ (2*i+e = j+h) by omega]

private lemma base_hits (h j a b : ℕ) (hj : 1 ≤ j) (hj' : j < h) :
    (∑ i ∈ range h, Multiset.count j (Multiset.replicate a i + Multiset.replicate b (i+1))) =
      a+b := by
  simp only [Multiset.count_add, Multiset.count_replicate, sum_add_distrib]
  rw [sum_ite_eq', if_pos (mem_range.mpr hj')]
  have ht : (∑ i ∈ range h, if i+1 = j then b else 0) =
      ∑ i ∈ range h, if i = j-1 then b else 0 :=
    sum_congr rfl fun i _ => by split <;> split <;> omega
  rw [ht, sum_ite_eq', if_pos (mem_range.mpr (by omega))]

private lemma make_piece (r h k w u q : ℕ) (h1 : 2*w+q ≤ r-k) (h2 : 2*u+q ≤ k)
    (hk : k < r) :
    ∃ L : Fin h → Multiset ℕ,
      (∀ i, (L i).card = r ∧ (L i).sum = r*i.val+k ∧ ∀ x ∈ L i, x ≤ h) ∧
      ∀ j, 1 ≤ j → j < h → (∑ i, Multiset.count j (L i)) +
        (if h%2 = 0 then (if j%2 = 0 then 2*q else 2*(w+u)) else w+u+q) = r := by
  let l := r-k-(2*w+q)
  let d := k-(2*u+q)
  let P := fun x b : ℕ => Multiset.replicate b (min x h) + Multiset.replicate b (x-h)
  let L := fun i : ℕ => (Multiset.replicate l i + Multiset.replicate d (i+1)) +
    P (2*i+0) w + P (2*i+2) u + P (2*i+1) q
  have cl : l+2*w+q = r-k := by unfold l; omega
  have cd : d+2*u+q = k := by unfold d; omega
  have cp (x b : ℕ) : (P x b).sum = b*x := by
    simp only [P,Multiset.sum_add,Multiset.sum_replicate,smul_eq_mul]
    rw [← mul_add,show min x h+(x-h)=x by omega]
  refine ⟨fun i => L i.val,?_,?_⟩
  · intro i
    refine ⟨?_,?_,?_⟩
    · simp only [L,P,Multiset.card_add,Multiset.card_replicate]
      omega
    · simp only [L,Multiset.sum_add,cp,Multiset.sum_replicate,smul_eq_mul]
      have t : l+d+2*w+2*u+2*q = r := by omega
      linear_combination i.val*t + cd
    · intro x hx
      have hi := i.isLt
      simp only [L,P,Multiset.mem_add,Multiset.mem_replicate] at hx
      omega
  · intro j hj hj'
    rw [Fin.sum_univ_eq_sum_range (fun i => Multiset.count j (L i))]
    have em := base_hits h j l d hj hj'
    have ew : (∑ i ∈ range h, Multiset.count j (P (2*i+0) w)) = _ :=
      spread_hits h j 0 w hj hj' (by decide)
    have eu : (∑ i ∈ range h, Multiset.count j (P (2*i+2) u)) = _ :=
      spread_hits h j 2 u hj hj' (by decide)
    have eq : (∑ i ∈ range h, Multiset.count j (P (2*i+1) q)) = _ :=
      spread_hits h j 1 q hj hj' (by decide)
    unfold L
    simp only [Multiset.count_add, sum_add_distrib] at em ⊢
    rw [em,ew,eu,eq]
    split_ifs <;> omega

private lemma low_array (r h A B : ℕ) (hr : 2 ≤ r) (hh : 1 ≤ h)
    (hA : (h+1)*A = r*((r*h+1)*B)) :
    ∃ L : Fin r × Fin B → Fin h → Multiset ℕ,
      (∀ g i, (L g i).card = r ∧ (L g i).sum = r*i.val+g.1.val ∧ ∀ x ∈ L g i, x ≤ h) ∧
      ∀ j, 1 ≤ j → j < h → (∑ g, ∑ i, Multiset.count j (L g i)) = A := by
  obtain ⟨a,b,ha,he,sa,sb⟩ := ticket_counts r h A B hr hh hA
  obtain ⟨W,U,V,hp,ep,ev⟩ := paired_stock r B a b sa sb
  choose L hl hd using (fun g : Fin r × Fin B =>
    make_piece r h g.1.val (W g) (U g) (V g) (hp g).1 (hp g).2 g.1.isLt)
  refine ⟨L,hl,?_⟩
  intro j hj hj'
  have ce := sum_congr (s₁ := univ) (s₂ := univ) rfl (fun g _ => hd g j hj hj')
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_fin,smul_eq_mul,show r*B*r = r*r*B by ring,ha] at ce
  by_cases hv : h%2 = 0
  · have hh' := he hv
    by_cases jv : j%2 = 0
    · simp only [if_pos hv,if_pos jv,← mul_sum,ev] at ce
      omega
    · simp only [if_pos hv,if_neg jv,← mul_sum,ep] at ce
      omega
  · simp only [if_neg hv] at ce
    rw [sum_add_distrib (g := V),ep,ev] at ce
    omega

private lemma high_counts (r h B c j : ℕ) (hc : c = (r+1)*h+1) (hj : h < j) (hu : j ≤ c) :
    (∑ _ : Fin B, if j = h+1 then 1 else 0) +
      (∑ g : Fin r × Fin B, ∑ i : Fin h, if j = c-(r*i.val+g.1.val) then 1 else 0) = B := by
  have flatten (f : ℕ → ℕ) (l : ℕ) :
      (∑ i ∈ range l, ∑ k ∈ range r, f (r*i+k)) = ∑ t ∈ range (r*l), f t := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [sum_range_succ,ih,Nat.mul_succ,sum_range_add]
  let f := fun t => if j = c-t then 1 else (0 : ℕ)
  have last : f (r*h) = (if j = h+1 then 1 else 0) := by
    rw [add_mul,one_mul] at hc
    simp only [f,show c-r*h = h+1 by omega]
  have hit : ∑ t ∈ range (r*h+1), f t = 1 := by
    have eq : (∑ t ∈ range (r*h+1), f t) =
        ∑ t ∈ range (r*h+1), if t = c-j then 1 else (0:ℕ) := by
      rw [add_mul,one_mul] at hc
      apply sum_congr rfl
      intro t ht
      have := mem_range.mp ht
      dsimp [f]
      split <;> split <;> omega
    rw [eq, sum_ite_eq', if_pos (mem_range.mpr (by rw [add_mul,one_mul] at hc; omega))]
  rw [sum_range_succ, ← flatten f h, last] at hit
  rw [sum_comm (s := univ (α := Fin r × Fin B)), sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  have label (i : Fin h) : (∑ g : Fin r × Fin B, if j = c-(r*i.val+g.1.val) then 1 else (0:ℕ)) =
      (∑ k ∈ range r, f (r*i.val+k))*B := copies_sum r B (fun k => f (r*i.val+k))
  simp_rw [label]
  rw [← sum_mul, Fin.sum_univ_eq_sum_range (fun i => ∑ k ∈ range r, f (r*i+k))]
  rw [add_comm,mul_comm B,← add_mul,hit,one_mul]

private lemma inventory_from_interior (X : Type) [Fintype X] (n c m h : ℕ) (y : ℕ → ℕ)
    (hh : 1 ≤ h) (hc : h ≤ c) (hm : Fintype.card X = m)
    (hM : ∑ v ∈ range (c+1), y v = n*m)
    (hW : ∑ v ∈ range (c+1), v*y v = c*m)
    (T : X → Multiset ℕ) (ok : ∀ i, IsBlock n c c (T i))
    (hit : ∀ j, 1 ≤ j → j ≤ c → j ≠ h → ∑ i, Multiset.count j (T i) = y j) :
    ∃ blocks : Fin m → Multiset ℕ, (∀ i, IsBlock n c c (blocks i)) ∧
        ∑ i, blocks i = countMultiset c y := by
  let e := Fintype.equivFinOfCardEq hm
  refine ⟨fun i => T (e.symm i),fun i => ok _,?_⟩
  rw [Equiv.sum_comp e.symm T]
  let M := ∑ i, T i
  have mb : ∀ v ∈ M, v ∈ range (c+1) := by
    intro v hv
    obtain ⟨i,_,hi⟩ := Multiset.mem_sum.mp hv
    exact mem_range.mpr (Nat.lt_succ_of_le ((ok i).2.1 v hi))
  have hm1 : ∑ v ∈ range (c+1), Multiset.count v M = ∑ v ∈ range (c+1), y v := by
    rw [Multiset.sum_count_eq_card mb, hM]
    unfold M
    rw [Multiset.card_sum]
    simp only [fun i => (ok i).1, sum_const, card_univ, hm, smul_eq_mul, mul_comm m]
  have hw1 : ∑ v ∈ range (c+1), v*Multiset.count v M = ∑ v ∈ range (c+1), v*y v := by
    rw [hW]
    have hu : M.sum = c*m := by
      unfold M
      rw [Multiset.sum_sum]
      simp only [fun i => (ok i).2.2, sum_const, card_univ, hm, smul_eq_mul, mul_comm m]
    have hs : M.toFinset ⊆ range (c+1) := fun v hv => mb v (Multiset.mem_toFinset.mp hv)
    rw [← hu, sum_multiset_count]
    simp only [smul_eq_mul, mul_comm (Multiset.count _ _)]
    symm
    apply sum_subset hs
    intro v _ hv
    rw [Multiset.count_eq_zero_of_notMem (fun h => hv (Multiset.mem_toFinset.mpr h)),mul_zero]
  have rim : ∀ j, 1 ≤ j → j ≤ c → j ≠ h → Multiset.count j M = y j := by
    intro j hj hj' ne
    unfold M
    rw [Multiset.count_sum', hit j hj hj' ne]
  have allpos : ∀ j, 1 ≤ j → j ≤ c → Multiset.count j M = y j := by
    intro j hj hj'
    by_cases jne : j = h
    · subst j
      have mem := mem_range.mpr (Nat.lt_succ_of_le hc)
      let S := (range (c+1)).erase h
      have er : ∑ v ∈ S, v*Multiset.count v M = ∑ v ∈ S, v*y v := by
        apply sum_congr rfl
        intro v hv
        obtain ⟨ne,hv⟩ := mem_erase.mp hv
        by_cases e0 : v = 0
        · rw [e0,zero_mul,zero_mul]
        · rw [rim v (by omega) (Nat.le_of_lt_succ (mem_range.mp hv)) ne]
      rw [← sum_erase_add _ _ mem, ← sum_erase_add _ (fun v => v*y v) mem, er] at hw1
      exact Nat.eq_of_mul_eq_mul_left hh (Nat.add_left_cancel hw1)
    · exact rim j hj hj' jne
  have at0 : Multiset.count 0 M = y 0 := by
    have mem := mem_range.mpr (show 0 < c+1 by omega)
    let S := (range (c+1)).erase 0
    have er : ∑ v ∈ S, Multiset.count v M = ∑ v ∈ S, y v := by
      apply sum_congr rfl
      intro v hv
      obtain ⟨ne,hv⟩ := mem_erase.mp hv
      exact allpos v (by omega) (Nat.le_of_lt_succ (mem_range.mp hv))
    rw [← sum_erase_add _ _ mem, ← sum_erase_add _ y mem, er] at hm1
    exact Nat.add_left_cancel hm1
  apply Multiset.ext.mpr
  intro j
  change Multiset.count j M = _
  simp only [countMultiset,Multiset.count_sum',Multiset.count_replicate,sum_ite_eq']
  split
  · next hv =>
      rcases j with _ | j
      · exact at0
      · exact allpos _ (by omega) (Nat.le_of_lt_succ (mem_range.mp hv))
  · next hv => exact Multiset.count_eq_zero_of_notMem (fun h => hv (mb j h))

private lemma balanced_pair_replace (r c m h : ℕ) (y : ℕ → ℕ) (hr : 2 ≤ r)
    (hh : 1 ≤ h) (hc : c = (r+1)*h+1) (hm : m = (r*h+1)*y c)
    (ha : (h+1)*y 0 = r*m) (hy : ∀ v ≤ c, y v = if v ≤ h then y 0 else y c)
    (hM : ∑ v ∈ range (c+1), y v = (r+1)*m)
    (hW : ∑ v ∈ range (c+1), v*y v = c*m) :
    ∃ blocks : Fin m → Multiset ℕ, (∀ i, IsBlock (r+1) c c (blocks i)) ∧
        ∑ i, blocks i = countMultiset c y := by
  let B := y c
  have ce : c = r*h+h+1 := by rw [hc,add_mul,one_mul]
  obtain ⟨L,hl,hd⟩ := low_array r h (y 0) B hr hh (by rw [hm] at ha; exact ha)
  let X := Fin B ⊕ (Fin r × Fin B) × Fin h
  let T : X → Multiset ℕ := Sum.elim (fun _ => Multiset.replicate r h + {h+1})
    (fun gi => L gi.1 gi.2 + {c-(r*gi.2.val+gi.1.1.val)})
  have tlt (g : Fin r × Fin B) (i : Fin h) : r*i.val+g.1.val < r*h := by
    have hh' := Nat.mul_le_mul_left r i.isLt
    rw [Nat.mul_succ] at hh'
    have := g.1.isLt
    omega
  have card : Fintype.card X = m := by
    simp only [X,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    unfold B; rw [hm]; ring
  apply inventory_from_interior X (r+1) c m h y hh (by omega) card hM hW T
  · rintro (b | ⟨g,i⟩)
    · simp only [T,Sum.elim_inl,IsBlock,Multiset.card_add,Multiset.card_replicate,
        Multiset.card_singleton,Multiset.sum_add,Multiset.sum_replicate,smul_eq_mul,
        Multiset.sum_singleton]
      refine ⟨trivial,?_,by omega⟩
      intro v hv
      simp only [Multiset.mem_add,Multiset.mem_replicate,Multiset.mem_singleton] at hv
      omega
    · obtain ⟨len,wt,rng⟩ := hl g i
      have := tlt g i
      simp only [T,Sum.elim_inr,IsBlock,Multiset.card_add,len,Multiset.card_singleton,
        Multiset.sum_add,wt,Multiset.sum_singleton]
      refine ⟨trivial,?_,by omega⟩
      intro v hv
      simp only [Multiset.mem_add,Multiset.mem_singleton] at hv
      rcases hv with hv | hv
      · have := rng v hv; omega
      · omega
  · intro j hj hj' ne
    rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
    simp only [T,Sum.elim_inl,Sum.elim_inr,Multiset.count_add,Multiset.count_singleton,
      Multiset.count_replicate,if_neg (Ne.symm ne),zero_add]
    rw [hy j hj']
    by_cases jle : j ≤ h
    · rw [if_pos jle]
      have eh : j < h := by omega
      have ez (g : Fin r × Fin B) (i : Fin h) : j ≠ c-(r*i.val+g.1.val) := by
          have := tlt g i; omega
      simp only [if_neg (show j ≠ h+1 by omega),sum_const_zero,zero_add,if_neg (ez _ _),
          add_zero]
      exact hd j hj eh
    · rw [if_neg jle]
      have ez (g : Fin r × Fin B) (i : Fin h) : Multiset.count j (L g i) = 0 := by
          apply Multiset.count_eq_zero_of_notMem
          exact fun hv => jle ((hl g i).2.2 _ hv)
      simp only [ez,zero_add]
      exact high_counts r h B c j hc (by omega) hj'

/-- A nonpositive hinge slack forces the two constant levels, and they can always be dealt. -/
private lemma tight_cut_solution (n c m h : ℕ) (y : ℕ → ℕ)
    (hn : 3 ≤ n) (hm : 1 ≤ m) (hh : 1 ≤ h) (hc : n*h < c)
    (hy : ∀ v < c, y (v+1) ≤ y v)
    (hM : ∑ v ∈ range (c+1), y v = n*m)
    (hW : ∑ v ∈ range (c+1), v*y v = c*m)
    (hbad : ∑ v ∈ range (c+1), min (v-h) (c-n*h)*y v ≤ (c-n*h)*m) :
    ∃ blocks : Fin m → Multiset ℕ, (∀ i, IsBlock n c c (blocks i)) ∧
        ∑ i, blocks i = countMultiset c y := by
  obtain ⟨e,b,a,f⟩ := equality_histogram n c m h y hn hm hh hc hy hM hW hbad
  cases n with
  | zero => omega
  | succ r =>
    rw [Nat.add_sub_cancel] at b a
    exact balanced_pair_replace r c m h y (by omega) hh e b a f hM hW

private lemma fill012_iff {X : Type} [Fintype X] (h f : X → ℕ) (a b e : ℕ)
    (hh : ∑ i, h i = a + b + e) (hf : ∑ i, f i = b + 2*e) :
    (∃ A B D : X → ℕ, (∑ i, A i) = a ∧ (∑ i, B i) = b ∧ (∑ i, D i) = e ∧
       ∀ i, A i + B i + D i = h i ∧ B i + 2*D i = f i) ↔
    (∀ i, f i ≤ 2*h i) ∧ (∑ i, (f i - h i)) ≤ e ∧ e ≤ ∑ i, f i / 2 := by
  constructor
  · rintro ⟨A, B, D, ha, hb, hd, hr⟩
    refine ⟨fun i => by have := hr i; omega, ?_, ?_⟩
    · rw [← hd]
      exact sum_le_sum fun i _ => by have := hr i; omega
    · rw [← hd]
      exact sum_le_sum fun i _ => by have := hr i; omega
  · rintro ⟨h2, hlo, hhi⟩
    obtain ⟨D, hD, hd⟩ := sum_bounds_pick univ (fun i => f i - h i) (fun i => f i / 2) e
      (fun i _ => by have := h2 i; omega) hlo hhi
    let A := fun i => h i + D i - f i
    let B := fun i => f i - 2*D i
    have hr : ∀ i, A i + B i + D i = h i ∧ B i + 2*D i = f i := by
      intro i
      have := hD i (mem_univ _)
      dsimp [A, B] at *
      omega
    have hs := sum_congr (s₁ := univ) (s₂ := univ) rfl (fun i _ => (hr i).2)
    have ht := sum_congr (s₁ := univ) (s₂ := univ) rfl (fun i _ => (hr i).1)
    rw [sum_add_distrib, ← mul_sum, hd, hf] at hs
    rw [sum_add_distrib, sum_add_distrib, hd, hh] at ht
    exact ⟨A, B, D, by omega, by omega, hd, hr⟩

private lemma finish_rows {X : Type} [Fintype X] (n c m a b e : ℕ)
    (Y : Multiset ℕ) (hcard : Y.card = n*m) (hsum : Y.sum = c*m)
    (T : X → Multiset ℕ) (hm : Fintype.card X = m)
    (inv : Y = (∑ i, T i) + Multiset.replicate a 0 + Multiset.replicate b 1 + Multiset.replicate e 2)
    (small : ∀ i, (T i).card ≤ n ∧ (T i).sum ≤ c ∧ c-(T i).sum ≤ 2*(n-(T i).card))
    (lower : (∑ i, (c-(T i).sum - (n-(T i).card))) ≤ e)
    (odd : (∑ i, (c-(T i).sum)%2) ≤ b) :
    ∃ blocks : Fin m → Multiset ℕ, (∀ i, IsBlock n c c (blocks i)) ∧ ∑ i, blocks i = Y := by
  let h := fun i => n-(T i).card
  let f := fun i => c-(T i).sum
  have htot : ∑ i, h i = a+b+e := by
    have eq : (∑ i, (h i + (T i).card)) = ∑ _ : X, n :=
      sum_congr rfl fun i _ => Nat.sub_add_cancel (small i).1
    rw [sum_add_distrib,sum_const,card_univ,hm,smul_eq_mul,mul_comm] at eq
    rw [inv] at hcard
    simp only [Multiset.card_add,Multiset.card_replicate,Multiset.card_sum] at hcard
    omega
  have ftot : ∑ i, f i = b+2*e := by
    have eq : (∑ i, (f i + (T i).sum)) = ∑ _ : X, c :=
      sum_congr rfl fun i _ => Nat.sub_add_cancel (small i).2.1
    rw [sum_add_distrib,sum_const,card_univ,hm,smul_eq_mul,mul_comm] at eq
    rw [inv] at hsum
    simp only [Multiset.sum_add,Multiset.sum_replicate,smul_eq_mul,Multiset.sum_sum,
      mul_zero,mul_one,add_zero] at hsum
    omega
  have upper : e ≤ ∑ i, f i / 2 := by
    have div : (∑ i, (f i % 2 + 2 * (f i / 2))) = ∑ i, f i :=
      sum_congr rfl fun i _ => Nat.mod_add_div _ _
    rw [sum_add_distrib, ← mul_sum, ftot] at div
    change (∑ i, f i % 2) ≤ b at odd
    omega
  obtain ⟨A,B,D,ha,hb,hd,hr⟩ := (fill012_iff h f a b e htot ftot).mpr
    ⟨fun i => (small i).2.2,lower,upper⟩
  let blocks := fun i => T i + Multiset.replicate (A i) 0 + Multiset.replicate (B i) 1 +
    Multiset.replicate (D i) 2
  let eqv := Fintype.equivFinOfCardEq hm
  refine ⟨fun j => blocks (eqv.symm j),?_,?_⟩
  · intro j
    let i := eqv.symm j
    have sm := small i
    have pr := hr i
    dsimp [h,f] at pr
    have w : (blocks i).sum = c := by
      simp only [blocks,Multiset.sum_add,Multiset.sum_replicate,smul_eq_mul,mul_zero,mul_one]
      omega
    change IsBlock n c c (blocks i)
    refine ⟨?_,?_,w⟩
    · simp only [blocks,Multiset.card_add,Multiset.card_replicate]
      omega
    · intro x hx
      rw [← w]
      obtain ⟨t,ht⟩ := Multiset.exists_cons_of_mem hx
      rw [ht,Multiset.sum_cons]
      omega
  · rw [Equiv.sum_comp eqv.symm blocks,inv]
    have rot (p : X → ℕ) (v : ℕ) :
        ∑ i, Multiset.replicate (p i) v = Multiset.replicate (∑ i, p i) v := by
      apply Multiset.ext.mpr
      intro j
      simp only [Multiset.count_sum',Multiset.count_replicate]
      by_cases e : v = j <;> simp [e]
    simp only [blocks,sum_add_distrib,rot,ha,hb,hd]

private lemma count_totals (n c m : ℕ) (y : ℕ → ℕ)
    (hM : ∑ v ∈ range (c+1), y v = n*m)
    (hW : ∑ v ∈ range (c+1), v*y v = c*m) :
    (countMultiset c y).card = n*m ∧ (countMultiset c y).sum = c*m := by
  unfold countMultiset
  rw [Multiset.card_sum, Multiset.sum_sum]
  simp only [Multiset.card_replicate,hM,Multiset.sum_replicate,smul_eq_mul]
  simpa only [mul_comm (y _) _, true_and] using hW

private lemma peel_two (n c m : ℕ) (y : ℕ → ℕ) (hn : 3 ≤ n) (hc : 4 ≤ c)
    (hy : ∀ v < c, y (v+1) ≤ y v)
    (hM : ∑ v ∈ range (c+1), y v = n*m)
    (hW : ∑ v ∈ range (c+1), v*y v = c*m)
    (p : ℕ) (hp : p = m-y c-y (c-1))
    (D : Fin p → Multiset ℕ)
    (hd : ∑ i, D i = ∑ v ∈ Ico 3 (c-1), Multiset.replicate (y v) v)
    (small : ∀ i, (D i).card ≤ n ∧ (D i).sum ≤ c ∧ c-(D i).sum ≤ 2*(n-(D i).card))
    (lo : (∑ i, (c-(D i).sum-(n-(D i).card))) ≤ y 2)
    (od : (∑ i, (c-(D i).sum)%2) ≤ y 1-y (c-1)) :
    ∃ blocks : Fin m → Multiset ℕ, (∀ i, IsBlock n c c (blocks i)) ∧
        ∑ i, blocks i = countMultiset c y := by
  have mono : ∀ j, 1 ≤ j → j ≤ c → y j ≤ y 1 := by
    intro j h hj
    induction j, h using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj' ih => exact (hy j hj).trans (ih (by omega))
  have h1 := mono (c-1) (by omega) (by omega)
  have aux {M : Type} [AddCommMonoid M] (f : ℕ → M) :
      (∑ v ∈ range (c+1), f v) =
        (∑ v ∈ range (c-1), f v) + f (c-1) + f c := by
    rw [sum_range_succ, ← sum_range_succ f (c-1),Nat.sub_add_cancel (by omega)]
  have slots : y c + y (c-1) ≤ m := by
    have w := hW
    rw [aux] at w
    have gt : 1*y 1 ≤ ∑ v ∈ range (c-1), v*y v :=
      single_le_sum (f := fun v => v*y v) (fun v _ => Nat.zero_le _) (mem_range.mpr (by omega))
    apply Nat.le_of_mul_le_mul_left (c := c) _ (by omega)
    have he : c*y (c-1) = (c-1)*y (c-1)+y (c-1) := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    rw [mul_add,he]
    omega
  let X := Fin (y c) ⊕ Fin (y (c-1)) ⊕ Fin p
  let T : X → Multiset ℕ :=
    Sum.elim (fun _ => {c}) (Sum.elim (fun _ => {c-1}) D)
  have card : Fintype.card X = m := by
    simp only [X,Fintype.card_sum,Fintype.card_fin]
    omega
  obtain ⟨cc,cw⟩ := count_totals n c m y hM hW
  refine finish_rows n c m (y 0) (y 1) (y 2) _ cc cw T card ?_ ?_ ?_ ?_
  · unfold countMultiset
    rw [aux, ← sum_range_add_sum_Ico _ (show 3 ≤ c-1 by omega)]
    simp only [X,Fintype.sum_sum_type,T,Sum.elim_inl,Sum.elim_inr,sum_const,card_univ,
      Fintype.card_fin,Multiset.nsmul_singleton, hd]
    rw [sum_range_succ,sum_range_succ,sum_range_one]
    ac_rfl
  · rintro (i|i|i)
    · simp only [T,Sum.elim_inl,Multiset.card_singleton,Multiset.sum_singleton]; omega
    · simp only [T,Sum.elim_inr,Sum.elim_inl,Multiset.card_singleton,Multiset.sum_singleton]; omega
    · exact small i
  · simp only [X,Fintype.sum_sum_type,T,Sum.elim_inl,Sum.elim_inr,Multiset.card_singleton,
      Multiset.sum_singleton,show c-c-(n-1) = 0 by omega,show c-(c-1)-(n-1) = 0 by omega,
      sum_const_zero,zero_add]
    exact lo
  · simp only [X,Fintype.sum_sum_type,T,Sum.elim_inl,Sum.elim_inr,Multiset.sum_singleton,
      show (c-c)%2 = 0 by omega,show (c-(c-1))%2 = 1 by omega,sum_const_zero,zero_add,
      sum_const, card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
    omega

private lemma small_support (n c m : ℕ) (y : ℕ → ℕ)
    (hn : 3 ≤ n) (h1 : 1 ≤ c) (hc : c ≤ 3)
    (hy : ∀ v < c, y (v+1) ≤ y v)
    (hM : ∑ v ∈ range (c+1), y v = n*m)
    (hW : ∑ v ∈ range (c+1), v*y v = c*m) :
    ∃ blocks : Fin m → Multiset ℕ, (∀ i, IsBlock n c c (blocks i)) ∧
        ∑ i, blocks i = countMultiset c y := by
  obtain ⟨cc,cw⟩ := count_totals n c m y hM hW
  interval_cases c
  · simp [sum_range_succ] at hW
    refine finish_rows n 1 m (y 0) (y 1) 0 _ cc cw (fun _ : Fin m => 0)
      (Fintype.card_fin _) ?_ ?_ ?_ ?_
    · simp [countMultiset,sum_range_succ]
    · intro i; simp; omega
    · simp [show 1-n = 0 by omega]
    · simpa using hW.ge
  · refine finish_rows n 2 m (y 0) (y 1) (y 2) _ cc cw (fun _ : Fin m => 0)
      (Fintype.card_fin _) ?_ ?_ ?_ ?_
    · simp [countMultiset,sum_range_succ]
    · intro i; simp; omega
    · simp [show 2-n = 0 by omega]
    · simp
  · have e : y 2 ≤ y 1 := hy 1 (by omega)
    simp only [sum_range_succ, sum_range_zero, zero_mul, zero_add, one_mul] at hW
    let X := Fin (y 3) ⊕ Fin (m-y 3)
    let T : X → Multiset ℕ := Sum.elim (fun _ => {3}) (fun _ => 0)
    have card : Fintype.card X = m := by simp [X]; omega
    refine finish_rows n 3 m (y 0) (y 1) (y 2) _ cc cw T card ?_ ?_ ?_ ?_
    · simp [countMultiset,sum_range_succ,T,X,Fintype.sum_sum_type,Multiset.nsmul_singleton]
      ac_rfl
    · rintro (i|i) <;> simp [T] <;> omega
    · simp [X,T,Fintype.sum_sum_type,show 3-n = 0 by omega]
    · simp [X,T,Fintype.sum_sum_type]
      omega

private lemma support_four (n m : ℕ) (y : ℕ → ℕ) (hn : 3 ≤ n) (hm : 1 ≤ m)
    (hy : ∀ v < 4, y (v+1) ≤ y v)
    (hM : ∑ v ∈ range (4+1), y v = n*m)
    (hW : ∑ v ∈ range (4+1), v*y v = 4*m) :
    ∃ blocks : Fin m → Multiset ℕ, (∀ i, IsBlock n 4 4 (blocks i)) ∧
        ∑ i, blocks i = countMultiset 4 y := by
  by_cases e : n = 3 ∧ y 2 + y 3 + y 4 ≤ m
  · obtain ⟨rfl,h⟩ := e
    apply tight_cut_solution 3 4 m 1 y (by decide) hm (by decide) (by decide) hy hM hW
    simp [sum_range_succ]
    omega
  · let p := m - y 4 - y 3
    apply peel_two n 4 m y hn (by decide) hy hM hW p rfl (fun _ => 0)
    · simp
    · intro i; simp; omega
    · simp [p]
      by_cases he : n = 3
      · rw [he]; simp; omega
      · rw [show 4-n=0 by omega]; simp
    · simp

/-- Enough remaining ones to cover all odd deficits. Only the lower bound for twos matters. -/
def H1 : Prop :=
  ∀ n c m : ℕ, 3 ≤ n → n ≤ (c+2)^2 → 5 ≤ c → 3 ≤ m → m ≤ (c+1)^5 →
  ∀ y : ℕ → ℕ, 0 < y c → (∀ v < c, y (v+1) ≤ y v) →
    (∑ v ∈ range (c+1), y v) = n*m →
    (∑ v ∈ range (c+1), v*y v) = c*m →
    y 0 < y 1+m →
    (¬ ∃ (k : ℕ) (x z : ℕ → ℕ), 0 < k ∧ k < m ∧
      (∀ v ≤ c, y v = x v + z v) ∧ (∀ v < c, x (v+1) ≤ x v) ∧
      (∀ v < c, z (v+1) ≤ z v) ∧
      ∑ v ∈ range (c+1), x v = n*k ∧ ∑ v ∈ range (c+1), v*x v = c*k) →
    (∀ h, 1 ≤ h → n*h < c →
      (c-n*h)*m < ∑ v ∈ range (c+1), min (v-h) (c-n*h)*y v) →
    let p := m-y c-y (c-1)
    p ≤ y 1-y (c-1) →
    ∃ D : Fin p → Multiset ℕ,
      (∑ i, D i) = (∑ v ∈ Ico 3 (c-1), Multiset.replicate (y v) v) ∧
      (∀ i, (D i).card ≤ n ∧ (D i).sum ≤ c ∧ c-(D i).sum ≤ 2*(n-(D i).card)) ∧
      (∑ i, (c-(D i).sum-(n-(D i).card))) ≤ y 2

/-- Fewer remaining ones than rows. The number of odd deficits is also constrained. -/
def H2 : Prop :=
  ∀ n c m : ℕ, 3 ≤ n → n ≤ (c+2)^2 → 5 ≤ c → 3 ≤ m → m ≤ (c+1)^5 →
  ∀ y : ℕ → ℕ, 0 < y c → (∀ v < c, y (v+1) ≤ y v) →
    (∑ v ∈ range (c+1), y v) = n*m →
    (∑ v ∈ range (c+1), v*y v) = c*m →
    y 0 < y 1+m →
    (¬ ∃ (k : ℕ) (x z : ℕ → ℕ), 0 < k ∧ k < m ∧
      (∀ v ≤ c, y v = x v + z v) ∧ (∀ v < c, x (v+1) ≤ x v) ∧
      (∀ v < c, z (v+1) ≤ z v) ∧
      ∑ v ∈ range (c+1), x v = n*k ∧ ∑ v ∈ range (c+1), v*x v = c*k) →
    (∀ h, 1 ≤ h → n*h < c →
      (c-n*h)*m < ∑ v ∈ range (c+1), min (v-h) (c-n*h)*y v) →
    let p := m-y c-y (c-1)
    y 1-y (c-1) < p →
    ∃ D : Fin p → Multiset ℕ,
      (∑ i, D i) = (∑ v ∈ Ico 3 (c-1), Multiset.replicate (y v) v) ∧
      (∀ i, (D i).card ≤ n ∧ (D i).sum ≤ c ∧ c-(D i).sum ≤ 2*(n-(D i).card)) ∧
      (∑ i, (c-(D i).sum-(n-(D i).card))) ≤ y 2 ∧
      (∑ i, (c-(D i).sum)%2) ≤ y 1-y (c-1)

theorem main : H1 → H2 → OMA.R_finance_monotone_count_vector_blocks_R1.H1 := by
  intro abundant scarce n c m c' hn nu c1 hm mu heq y top hy hM hW noCol prim
  subst c'
  by_cases small : c ≤ 3
  · exact small_support n c m y hn c1 small hy hM hW
  by_cases ce : c = 4
  · subst c; exact support_four n m y hn (by omega) hy hM hW
  by_cases cuts : ∀ h, 1 ≤ h → n*h < c →
      (c-n*h)*m < ∑ v ∈ range (c+1), min (v-h) (c-n*h)*y v
  · have col : y 0 < y 1+m := by
      by_cases x : m ≤ y 0
      · exact (noCol 0 (by omega) (by omega) x).2
      · omega
    let p := m-y c-y (c-1)
    by_cases ed : p ≤ y 1-y (c-1)
    · obtain ⟨D,inv,sm,lo⟩ := abundant n c m hn nu (by omega) hm mu y top hy hM hW col prim cuts ed
      apply peel_two n c m y hn (by omega) hy hM hW p rfl D inv sm lo
      refine le_trans ?_ ed
      calc
        _ ≤ ∑ _ : Fin p, 1 := sum_le_sum fun _ _ => by omega
        _ = p := by simp
    · obtain ⟨D,inv,sm,lo,od⟩ := scarce n c m hn nu (by omega) hm mu y top hy hM hW
        col prim cuts (lt_of_not_ge ed)
      exact peel_two n c m y hn (by omega) hy hM hW p rfl D inv sm lo od
  · push Not at cuts
    obtain ⟨h,hh,hc,bad⟩ := cuts
    exact tight_cut_solution n c m h y hn (by omega) hh hc hy hM hW bad

end OMA.R_finance_monotone_count_vector_blocks_R1_H1_R1
