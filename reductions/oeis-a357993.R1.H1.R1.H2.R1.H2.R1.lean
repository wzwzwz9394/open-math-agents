import OMAReductions.R_oeis_a357993_R1_H1_R1_H2_R1

-- Reduction oeis-a357993.R1.H1.R1.H2.R1.H2.R1 of step oeis-a357993.R1.H1.R1.H2.R1.H2
-- Credit: @billylubanski
-- Source: https://oeis.org/A357993 and https://oeis.org/A357961
-- Written with Codex (GPT-6), using the rank bounds of @thehalvo,
-- the charging argument of @minimumnz and the previous cut of @billylubanski.

/-!
# Two bands of strict rank crossings

Let T = 2^e - e and K = 2(e-b). Write U(n,v) for the number of unused
positive labels at most v at time n. Shifting the boundary to 2^e+b gives
2 U(T+K,2^e+b) ≤ 3b without any assumptions on the shape at the cut.
Counting all initially available light labels now suffices for 16 ≤ e ≤ 53.

For larger e, each offset j starts with a marker at level e+j at time i=j.
At each i<K compare the signal i + weight(a(T+i)) with the marker.
A higher signal raises the marker one unit. A lower one leaves it
stationary. Equality kills the path. S records just the raising times,
so its intersection with [j,K) is forced and can be found in a single scan.

The invariant is that the marker is i + U(T+i,2^e+j). Every strict path
therefore certifies a distinct survivor. The hypotheses count paths in
disjoint bands of offsets, using only the digit sums of requests. In
the upper band all requests of weight at most 2b may be erased.
-/

namespace OMA.R_oeis_a357993_R1_H1_R1_H2_R1_H2_R1
open Finset OMA.S_oeis_a357993 OMA.R_oeis_a357993_R1 OMA.R_oeis_a357993_R1_H1_R1_H2_R1
open scoped Classical

-- This shifts @thehalvo's window argument to the boundary x+b. The
-- all-ones exception and initial-count method follow @billylubanski's
-- parent reduction, with the charge idea of @minimumnz.
private lemma b_room {e : ℕ} (he : 16 ≤ e) :
    2 * ((Nat.digits 2 (3*e)).length + 1) ≤ e := by
  have aux (n : ℕ) (hn : 7 ≤ n) : 6*n + 9 < 2^n := by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n hn ih => rw [pow_succ]; omega
  have h := aux (e/2-1) (by omega)
  have len := (Nat.digits_length_le_iff (by decide : 1 < 2) (3*e)).mpr
    (show 3*e < 2^(e/2-1) by omega)
  omega

lemma shifted_window {a : ℕ → ℕ} (first : a 1 = 1)
    (rule : ∀ n : ℕ, 0 < n → Unused a n (a (n+1)) ∧
      unusedBelow a n (a (n+1)) + 1 = (Nat.digits 2 (a n)).sum)
    {e : ℕ} (he : 16 ≤ e) :
    let x := 2^e
    let b := (Nat.digits 2 (3*e)).length+1
    let c := x-e+2*(e-b)
    2 * unusedBelow a c (x+b+1) ≤ 3*b := by
  intro x b c
  let z := x+b
  let t := z-e+1
  have room : 3*e+1 ≤ x := exponent_room (by omega)
  have br : 2*b ≤ e := b_room he
  have tc : t ≤ c := by unfold c t z; omega
  have pt : 0 < t := by unfold t; omega
  have initial : unusedBelow a t (z+1) + t = z := by
    apply confined_count first rule
    intro i pi hit
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pi.ne'
    change a (j+1) ≤ z
    rcases Nat.eq_zero_or_pos j with rfl | pj
    · rw [Nat.zero_add,first]
      unfold z; omega
    have lim : j ≤ 2^e+2*e := by change j ≤ x+2*e; unfold t z at hit; omega
    have huge : 3*e+2 ≤ x := by
      have prior := exponent_room (e:=e-1) (by omega)
      have eq : x = 2^(e-1)*2 := by
        rw [← pow_succ,Nat.sub_add_cancel (show 1 ≤ e by omega)]
      omega
    have bound : a j ≤ x + 3*e :=
      (in_window first rule (by omega : 5 ≤ e) pj lim).2
    have hw := below_all_ones (m := a j) (k := e+1)
      (by rw [pow_succ]; change a j + 1 < x * 2; omega)
    have hj := index_bound rule pj
    unfold t at hit
    unfold z at *
    omega
  have next (n : ℕ) (hn : t ≤ n) (hnc : n < c) (h : z < a n) :
      (Nat.digits 2 (a n)).sum ≤ b := by
    have hu : a n ≤ x + 3*e := (in_window first rule (by omega : 5 ≤ e)
      (by omega : 0 < n) (by change n ≤ x+2*e; unfold c at hnc; omega)).2
    let j := a n - x
    have hj : j ≤ 3*e := by unfold j; omega
    have hjlen := Nat.le_length_digits_le 2 j (3*e) hj
    have hw := binary_weight_bound j _ ((Nat.digits_length_le_iff (by decide) j).1 hjlen)
    have eq := weight_offset (e := e) (j := j) (by change j < x; omega)
    change (Nat.digits 2 (x+j)).sum = _ at eq
    rw [show x+j=a n by unfold j; unfold z at h; omega] at eq
    unfold b; omega
  change 2 * unusedBelow a c (z+1) ≤ 3*b
  by_contra! bad
  let low := fun n => if a n ≤ z then (1:ℕ) else 0
  have aux (n : ℕ) (hn : t ≤ n) (hnc : n ≤ c) :
      2 * unusedBelow a n (z+1) + n + low n ≤ 2*z - t + 1 := by
    induction n,hn using Nat.le_induction with
    | base => unfold low; split <;> omega
    | succ n hn ih =>
      have ih' := ih (by omega)
      have step := hole_step a n z (rule n (by omega)).1
      have upper (ha : z < a n) : a (n+1) ≤ z := by
        have ht := holes_mono_time a (z+1) (show n ≤ c by omega)
        change unusedBelow a c (z+1) ≤ unusedBelow a n (z+1) at ht
        have hw := next n hn hnc ha
        exact pick_low rule (by omega) (by omega)
      unfold low at *
      split_ifs at * <;> omega
  have := aux c tc le_rfl
  have ht : t = z-e+1 := rfl
  have hcz : c = x-e+2*(e-b) := rfl
  have hz : z = x+b := rfl
  omega

private lemma initial_four (a : ℕ → ℕ) (c x F : ℕ) :
    x + ((Ioc x F).filter (fun v => (Nat.digits 2 v).sum ≤ 4)).card ≤
    c + unusedBelow a c (x+1) +
      ((Ioc x F).filter (fun v => Unused a c v ∧ (Nat.digits 2 v).sum ≤ 4)).card := by
  let A := Icc 1 x
  let B := (Ioc x F).filter (fun v => (Nat.digits 2 v).sum ≤ 4)
  let D := (Icc 1 c).image a
  let U := (range (x+1)).filter (Unused a c)
  let V := (Ioc x F).filter (fun v => Unused a c v ∧ (Nat.digits 2 v).sum ≤ 4)
  have dis : Disjoint A B := by
    refine disjoint_left.mpr ?_
    intro v ha hb
    exact ((mem_Ioc.mp (mem_filter.mp hb).1).1).not_ge (mem_Icc.mp ha).2
  have ub : (A ∪ B) ⊆ D ∪ U ∪ V := by
    intro v hv
    by_cases hd : v ∈ D
    · exact mem_union.mpr (.inl (mem_union.mpr (.inl hd)))
    have free (pos : 0 < v) : Unused a c v := by
      refine ⟨pos,?_⟩
      intro i hi eq
      exact hd (mem_image.mpr ⟨i,hi,eq⟩)
    rcases mem_union.mp hv with hl|hr
    · have l := mem_Icc.mp hl
      exact mem_union.mpr (.inl (mem_union.mpr (.inr
        (mem_filter.mpr ⟨mem_range.mpr (by omega),free l.1⟩))))
    · obtain ⟨m,w⟩ := mem_filter.mp hr
      exact mem_union.mpr (.inr
        (mem_filter.mpr ⟨m,free (by have := (mem_Ioc.mp m).1; omega),w⟩))
  have hx : A.card = x := by simp [A]
  have hc : D.card ≤ c := by
    unfold D
    exact card_image_le.trans (by simp)
  have h := card_le_card ub
  rw [card_union_of_disjoint dis, hx] at h
  have u := card_union_le (D ∪ U) V
  have v := card_union_le D U
  change x + B.card ≤ c + U.card + V.card
  omega

private lemma count_table {e : ℕ} (he : 16 ≤ e) (hs : e ≤ 53) :
    let b := (Nat.digits 2 (3*e)).length+1
    e + 2*(3*b/2) ≤ 2*b + 8 +
      ((Ioc b (2*e-2)).filter (fun j => (Nat.digits 2 j).sum ≤ 3)).card := by
  have tab : ∀ d ∈ Icc 16 53,
      let b := (Nat.digits 2 (3*d)).length+1
      d + 2*(3*b/2) ≤ 2*b + 8 +
        ((Ioc b (2*d-2)).filter (fun j => (Nat.digits 2 j).sum ≤ 3)).card := by
    decide +kernel
  exact tab e (mem_Icc.mpr ⟨he,hs⟩)

lemma small_dense {a : ℕ → ℕ} (first : a 1 = 1)
    (rule : ∀ n : ℕ, 0 < n → Unused a n (a (n+1)) ∧
      unusedBelow a n (a (n+1)) + 1 = (Nat.digits 2 (a n)).sum)
    {e : ℕ} (he : 16 ≤ e) (hs : e ≤ 53) :
    let x := 2^e
    let b := (Nat.digits 2 (3*e)).length+1
    let c := x-e+2*(e-b)
    let F := x+2*e-2
    unusedBelow a c (x+b+1) + b <
      ((Ioc (x+b) F).filter (fun v => Unused a c v ∧ (Nat.digits 2 v).sum ≤ 4)).card + 9 := by
  intro x b c F
  have room : 3*e+1 ≤ x := exponent_room (by omega)
  have br : 2*b ≤ e := b_room he
  let I := (Ioc b (2*e-2)).filter (fun j => (Nat.digits 2 j).sum ≤ 3)
  let J := (Ioc (x+b) F).filter (fun v => (Nat.digits 2 v).sum ≤ 4)
  have sub : I.image (fun j => x+j) ⊆ J := by
    intro v hv
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    obtain ⟨m,w⟩ := mem_filter.mp hj
    obtain ⟨hj0,hje⟩ := mem_Ioc.mp m
    have off := weight_offset (e:=e) (j:=j) (by change j < x; omega)
    change (Nat.digits 2 (x+j)).sum = _ at off
    exact mem_filter.mpr ⟨mem_Ioc.mpr (by unfold F; omega),by omega⟩
  have card : I.card ≤ J.card := by
    have h := card_le_card sub
    rwa [card_image_of_injective _ (fun _ _ => Nat.add_left_cancel)] at h
  have a0 := initial_four a c (x+b) F
  have a1 : 2 * unusedBelow a c (x+b+1) ≤ 3*b := shifted_window first rule he
  have a2 : e + 2*(3*b/2) ≤ 2*b + 8 + I.card := count_table he hs
  unfold J at card
  have eq : c = x-e+2*(e-b) := rfl
  omega

/-- A marker for offset j is intact through time T+j. -/
lemma untouched {a : ℕ → ℕ} (first : a 1 = 1)
    (rule : ∀ n : ℕ, 0 < n → Unused a n (a (n+1)) ∧
      unusedBelow a n (a (n+1))+1=(Nat.digits 2 (a n)).sum) {e j : ℕ} (he : 16 ≤ e) (hj : j ≤ 2*e-2) :
    ∀ k : ℕ, 0 < k → k ≤ 2^e-e+j → a k < 2^e + j := by
  intro k hk hk'
  let x := 2^e
  have huge : 3*e+2 ≤ x := by
    have prior := exponent_room (e:=e-1) (by omega)
    have eq : x = 2^(e-1)*2 := by
      rw [← pow_succ,Nat.sub_add_cancel (show 1 ≤ e by omega)]
    omega
  change k ≤ x-e+j at hk'
  change a k < x+j
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  change a (i+1) < x+j
  rcases Nat.eq_zero_or_pos i with rfl | pi
  · rw [Nat.zero_add,first]; omega
  have lim : i ≤ 2^e+2*e := by change i ≤ x+2*e; omega
  have ai : a i ≤ x+3*e := (in_window first rule (by omega : 5 ≤ e) pi lim).2
  have wi := below_all_ones (m := a i) (k := e+1)
    (by rw [pow_succ]; change a i + 1 < x*2; omega)
  have step := index_bound rule pi
  omega

/-- A finite set of strict crossings certifies the survival of one marker.
    The comparison signal d can discard requests below the initial level. -/
lemma marker {a : ℕ → ℕ} (first : a 1 = 1)
    (rule : ∀ n : ℕ, 0 < n → Unused a n (a (n+1)) ∧
      unusedBelow a n (a (n+1))+1=(Nat.digits 2 (a n)).sum) {e j K : ℕ} (he : 16 ≤ e) (hj : j ≤ 2*e-2)
    (d : ℕ → ℕ) (S : Finset ℕ)
    (agree : ∀ i ∈ Ico j K, let h := i + (Nat.digits 2 (a (2^e-e+i))).sum
      d i = h ∨ (d i < e+j ∧ h < e+j))
    (strict : ∀ i ∈ Ico j K,
      let m := e+j + (Ico j i ∩ S).card
      if i ∈ S then m < d i else d i < m) :
    Unused a (2^e-e+K) (2^e+j) := by
  let T := 2^e-e
  let y := 2^e+j
  have room := exponent_room (by omega : 4 ≤ e)
  have pt : 0 < T := by unfold T; omega
  have eq : y = T + (e+j) := by unfold T y; omega
  have init (n : ℕ) (nj : n ≤ j) : Unused a (T+n) y := by
    refine ⟨by omega,fun k hk => ?_⟩
    obtain ⟨pk,kn⟩ := mem_Icc.mp hk
    exact (untouched first rule he hj k pk (by change k ≤ T+j; omega)).ne
  by_cases early : K ≤ j
  · exact init K early
  have walk (i : ℕ) (ji : j ≤ i) (ik : i ≤ K) :
      Unused a (T+i) y ∧
      unusedBelow a (T+i) (y+1) + i = e+j + (Ico j i ∩ S).card := by
    induction i,ji using Nat.le_induction with
    | base =>
      have count := confined_count first rule (T+j) y
        (fun k pk kt => (untouched first rule he hj k pk kt).le)
      refine ⟨init j le_rfl, ?_⟩
      simp only [Ico_self, empty_inter, card_empty]
      omega
    | succ i ji ih =>
      obtain ⟨hu,hm⟩ := ih (by omega)
      have mem : i ∈ Ico j K := mem_Ico.mpr ⟨ji,ik⟩
      have cmp := strict i mem
      have ag := agree i mem
      let w := (Nat.digits 2 (a (T+i))).sum
      change d i = i+w ∨ d i < e+j ∧ i+w < e+j at ag
      change (if i ∈ S then e+j+(Ico j i ∩ S).card < d i
        else d i < e+j+(Ico j i ∩ S).card) at cmp
      have ip : 0 < T+i := by omega
      have step := hole_step a (T+i) y (rule _ ip).1
      have boundary : unusedBelow a (T+i) (a (T+i+1)+1) = w := by
        obtain ⟨free,rk⟩ := rule _ ip
        unfold w
        rw [← rk]
        unfold unusedBelow
        rw [range_add_one, filter_insert]
        simp [free]
      rw [show T + i.succ = T+i+1 from rfl, unused_succ]
      by_cases hit : i ∈ S
      · rw [if_pos hit] at cmp
        have large : y < a (T+i+1) := by
          by_contra! small
          have := holes_mono_value a (T+i) (show a (T+i+1)+1 ≤ y+1 by omega)
          omega
        have inc : Ico j (i+1) ∩ S = insert i (Ico j i ∩ S) := by
          ext r
          simp only [mem_inter,mem_insert,mem_Ico]
          by_cases ri : r = i
          · subst r; simp [hit,ji]
          · simp only [ri, false_or, show r < i+1 ↔ r < i by omega]
        have outside : i ∉ Ico j i ∩ S := by simp
        rw [if_neg large.not_ge] at step
        rw [inc,card_insert_of_notMem outside]
        exact ⟨⟨hu,large.ne'⟩,by omega⟩
      · rw [if_neg hit] at cmp
        have small := pick_low rule ip (x:=y) (show w ≤ unusedBelow a (T+i) (y+1) by omega)
        have ne : a (T+i+1) ≠ y := by
          intro h
          rw [h] at boundary
          omega
        have same : Ico j (i+1) ∩ S = Ico j i ∩ S := by
          ext r
          simp only [mem_inter,mem_Ico]
          by_cases ri : r = i
          · subst r; simp [hit]
          · rw [show r < i+1 ↔ r < i by omega]
        rw [if_pos small] at step
        rw [same]
        exact ⟨⟨hu,ne⟩,by omega⟩
  exact (walk K (by omega) le_rfl).1

/-- Lower band. Count strict paths from offsets between b and e. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, a 1=1 →
    (∀ n : ℕ, 0 < n → Unused a n (a (n+1)) ∧
      unusedBelow a n (a (n+1))+1=(Nat.digits 2 (a n)).sum) →
    ∀ e : ℕ, 54 ≤ e →
    let b := (Nat.digits 2 (3*e)).length+1
    let T := 2^e-e
    let K := 2*(e-b)
    let w := fun i => (Nat.digits 2 (a (T+i))).sum
    let d := fun i => i + w i
    3*b/2 ≤ ((Ioo b e).filter (fun j => (Nat.digits 2 j).sum ≤ 3 ∧
      ∃ S : Finset ℕ, ∀ i ∈ Ico j K,
        let m := e+j + (Ico j i ∩ S).card
        if i ∈ S then m < d i else d i < m)).card + 4

/-- Upper band. Only weights greater than 2b at indices at least 2^e can matter. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, a 1=1 →
    (∀ n : ℕ, 0 < n → Unused a n (a (n+1)) ∧
      unusedBelow a n (a (n+1))+1=(Nat.digits 2 (a n)).sum) →
    ∀ e : ℕ, 54 ≤ e →
    let b := (Nat.digits 2 (3*e)).length+1
    let T := 2^e-e
    let K := 2*(e-b)
    let w := fun i => (Nat.digits 2 (a (T+i))).sum
    let q := fun i => if 2*b < w i then i + w i else 0
    b ≤ ((Icc e (2*e-2)).filter (fun j => (Nat.digits 2 j).sum ≤ 3 ∧
      ∃ S : Finset ℕ, ∀ i ∈ Ico j K,
        let m := e+j + (Ico j i ∩ S).card
        if i ∈ S then m < q i else q i < m)).card + 4

theorem main : H1 → H2 → OMA.R_oeis_a357993_R1_H1_R1_H2_R1.H2 := by
  intro lower upper a first rule e he x b c F _ _ _ _ _ _
  by_cases hs : e ≤ 53
  · exact small_dense first rule he hs
  let T := 2^e-e
  let K := 2*(e-b)
  let w := fun i => (Nat.digits 2 (a (T+i))).sum
  let d := fun i => i + w i
  let q := fun i => if 2*b < w i then i + w i else 0
  let L := ((Ioo b e).filter (fun j => (Nat.digits 2 j).sum ≤ 3 ∧
      ∃ S : Finset ℕ, ∀ i ∈ Ico j K,
        let m := e+j + (Ico j i ∩ S).card
        if i ∈ S then m < d i else d i < m))
  let R := ((Icc e (2*e-2)).filter (fun j => (Nat.digits 2 j).sum ≤ 3 ∧
      ∃ S : Finset ℕ, ∀ i ∈ Ico j K,
        let m := e+j + (Ico j i ∩ S).card
        if i ∈ S then m < q i else q i < m))
  let V := (Ioc (x+b) F).filter (fun v => Unused a c v ∧ (Nat.digits 2 v).sum ≤ 4)
  have room : 3*e+1 ≤ x := exponent_room (by omega)
  have br : 2*b ≤ e := b_room he
  have inside (j : ℕ) (bj : b < j) (jf : j ≤ 2*e-2)
      (wt : (Nat.digits 2 j).sum ≤ 3) (free : Unused a c (x+j)) : x+j ∈ V := by
    have off := weight_offset (e:=e) (j:=j) (by change j < x; omega)
    change (Nat.digits 2 (x+j)).sum = _ at off
    exact mem_filter.mpr ⟨mem_Ioc.mpr (by unfold F; omega),free,by omega⟩
  have sub : (L ∪ R).image (fun j => x+j) ⊆ V := by
    intro v hv
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    rcases mem_union.mp hj with hl|hr
    · obtain ⟨m,wt,S,hS⟩ := mem_filter.mp hl
      obtain ⟨bj,je⟩ := mem_Ioo.mp m
      exact inside j bj (by omega) wt
        (marker first rule (j:=j) (K:=K) he (by omega) d S (fun _ _ => Or.inl rfl) hS)
    · obtain ⟨m,wt,S,hS⟩ := mem_filter.mp hr
      obtain ⟨ej,jf⟩ := mem_Icc.mp m
      apply inside j (by omega) jf wt
      refine marker first rule (K:=K) he jf q S ?_ hS
      intro i hi
      obtain ⟨_,ik⟩ := mem_Ico.mp hi
      change q i = i+w i ∨ q i < e+j ∧ i+w i < e+j
      unfold q
      split
      · exact Or.inl rfl
      · unfold K at ik
        omega
  have dis : Disjoint L R := by
    refine disjoint_left.mpr ?_
    intro j hl hr
    have je := (mem_Ioo.mp (mem_filter.mp hl).1).2
    have ej := (mem_Icc.mp (mem_filter.mp hr).1).1
    exact je.not_ge ej
  have tot := card_le_card sub
  rw [card_image_of_injective _ (fun _ _ => Nat.add_left_cancel),
    card_union_of_disjoint dis] at tot
  have lo : 3*b/2 ≤ L.card+4 := lower a first rule e (by omega)
  have hi : b ≤ R.card+4 := upper a first rule e (by omega)
  have cut : 2 * unusedBelow a c (x+b+1) ≤ 3*b := shifted_window first rule he
  change unusedBelow a c (x+b+1) + b < V.card + 9
  omega

end OMA.R_oeis_a357993_R1_H1_R1_H2_R1_H2_R1
