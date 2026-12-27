import OMAStatements.S_oeis_a249713

namespace OMA.Ties249713
open OMA.S_oeis_a249713 Finset PowerSeries

private def lower {W : ℕ} (y : Fin W → ℕ) (v : ℕ) := univ.filter (fun i => y i < v)
private def upto {W : ℕ} (y : Fin W → ℕ) (v : ℕ) := univ.filter (fun i => y i ≤ v)
private def cross {W : ℕ} (y : Fin W → ℕ) (k v : ℕ) := (lower y v).card < k ∧ k < (upto y v).card

/-- A tie at the cut means fewer than k entries are strictly below v and more than k are at most v. -/
private theorem q33 {W k v : ℕ} (y : Fin W → ℕ) :
    (∃ S : Finset (Fin W), S.card = k ∧ (∀ i ∈ S, y i ≤ v) ∧ (∃ i ∈ S, y i = v) ∧
      (∀ i ∉ S, v ≤ y i) ∧ (∃ i ∉ S, y i = v)) ↔ cross y k v := by
  have il (i) : i ∈ lower y v ↔ y i < v := by simp [lower]
  have iu (i) : i ∈ upto y v ↔ y i ≤ v := by simp [upto]
  constructor
  · rintro ⟨S,hS,hlo,⟨i,hi,ei⟩,hhi,⟨j,hj,ej⟩⟩
    have hls : lower y v ⊆ S := by
      intro a ha
      by_contra hn
      exact ((il a).mp ha).not_ge (hhi a hn)
    have hsu : S ⊆ upto y v := fun a ha => (iu a).mpr (hlo a ha)
    rw [← hS]
    refine ⟨card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hls,?_⟩),
      card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsu,?_⟩)⟩
    · intro e
      have hh := (il i).mp (e.symm ▸ hi)
      omega
    · intro e
      exact hj (e.symm ▸ (iu j).mpr ej.le)
  · rintro ⟨hl,hu⟩
    have sub : lower y v ⊆ upto y v := fun i hi => (iu i).mpr ((il i).mp hi).le
    obtain ⟨S,hls,hsu,hs⟩ := exists_subsuperset_card_eq sub hl.le hu.le
    have lo : ∃ i ∈ S, i ∉ lower y v := by
      by_contra! h
      have := card_le_card (show S ⊆ lower y v from h)
      omega
    have hi : ∃ j ∈ upto y v, j ∉ S := by
      by_contra! h
      have := card_le_card (show upto y v ⊆ S from h)
      omega
    obtain ⟨i,hi',hni⟩ := lo
    obtain ⟨j,hj,hnj⟩ := hi
    refine ⟨S,hs,fun a ha => (iu a).mp (hsu ha),⟨i,hi',?_⟩,?_,⟨j,hnj,?_⟩⟩
    · exact le_antisymm ((iu i).mp (hsu hi')) (le_of_not_gt (fun h => hni ((il i).mpr h)))
    · intro a ha
      exact le_of_not_gt (fun h => ha (hls ((il a).mpr h)))
    · exact le_antisymm ((iu j).mp hj) (le_of_not_gt (fun h => hnj (hls ((il j).mpr h))))

private def win {W : ℕ} (f : ℕ → ℕ) (i : ℕ) (t : Fin W) := f (i+t.val)
private theorem q15 {W : ℕ} (y : Fin W → ℕ) (v : ℕ) :
    (lower y v).card = ∑ t : Fin W, if y t < v then 1 else 0 := by simp [lower]
private theorem q23 {W : ℕ} (y : Fin W → ℕ) (v : ℕ) :
    (upto y v).card = ∑ t : Fin W, if y t ≤ v then 1 else 0 := by simp [upto]

/-- Sliding the window loses at most one of the entries counted at the lower threshold. -/
private theorem q9 (f : ℕ → ℕ) (i d v w : ℕ) (h : v < w) :
    (upto (win (W:=d+1) f i) v).card ≤ (lower (win (W:=d+1) f (i+1)) w).card + 1 ∧
    (upto (win (W:=d+1) f (i+1)) v).card ≤ (lower (win (W:=d+1) f i) w).card + 1 := by
  have shared : (∑ j : Fin d, if f (i+1+j.val) ≤ v then 1 else 0) ≤
      ∑ j : Fin d, if f (i+1+j.val) < w then 1 else 0 := by
    apply sum_le_sum
    intro j _
    split <;> split <;> omega
  have ind (p : Prop) [Decidable p] : (if p then 1 else 0 : ℕ) ≤ 1 := by split <;> decide
  simp only [q23,q15]
  constructor
  · rw [Fin.sum_univ_succ,Fin.sum_univ_castSucc]
    simp only [win,Fin.val_succ,Fin.val_castSucc,Fin.val_zero,Nat.add_zero,
      Nat.succ_add,Nat.add_succ] at shared ⊢
    have hh := Nat.add_le_add (ind (f i ≤ v)) shared
    exact hh.trans (by omega)
  · rw [Fin.sum_univ_castSucc,Fin.sum_univ_succ]
    simp only [win,Fin.val_succ,Fin.val_castSucc,Fin.val_zero,Nat.add_zero,
      Nat.succ_add,Nat.add_succ] at shared ⊢
    have hh := Nat.add_le_add shared (ind (f (i+(Fin.last d).val).succ ≤ v))
    exact hh.trans (Nat.succ_le_succ (Nat.le_add_left _ _))

private theorem q34 {f : ℕ → ℕ} {i d k v w : ℕ}
    (hv : cross (win (W:=d+1) f i) k v) (hw : cross (win (W:=d+1) f (i+1)) k w) :
    v=w := by
  unfold cross at hv hw
  rcases lt_trichotomy v w with h | h | h
  · have := (q9 f i d v w h).1; omega
  · exact h
  · have := (q9 f i d w v h).2; omega

private theorem q16 {W : ℕ} {y : Fin W → ℕ} {k v w : ℕ}
    (hv : cross y k v) (hw : cross y k w) : v=w := by
  have cmp (a b : ℕ) (h : a < b) : (upto y a).card ≤ (lower y b).card :=
    card_le_card (by
      intro i hi
      have hy : y i ≤ a := by simpa [upto] using hi
      simpa [lower] using (hy.trans_lt h))
  unfold cross at hv hw
  rcases lt_trichotomy v w with h | h | h
  · have := cmp _ _ h; omega
  · exact h
  · have := cmp _ _ h; omega


private abbrev Word (n : ℕ) := Fin 10 → Fin (n+1)
private abbrev Tag := Fin 3
private def tag (v x : ℕ) : Tag := if x < v then 0 else if x = v then 1 else 2
private def q10 {n : ℕ} (v : Fin (n+1)) (x : Word n) : Fin 10 → Tag :=
  fun i => tag v.val (x i).val

private def q24 (c : Fin 10 → Tag) (i : Fin 7) : Prop :=
  let y (t : Fin 4) := c ⟨i.val+t.val,by omega⟩
  (∑ t, if y t = 0 then 1 else 0 : ℕ) < 2 ∧ 2 < (∑ t, if y t ≠ 2 then 1 else 0 : ℕ)

private def q4 (c : Fin 10 → Tag) := ∀ i, q24 c i
private instance (c : Fin 10 → Tag) : Decidable (q4 c) := by unfold q4 q24; infer_instance

private theorem q17 {n : ℕ} (v : Fin (n+1)) (x : Word n) (i : Fin 7) :
    q24 (q10 v x) i ↔ cross (win (W:=4) (get x) i.val) 2 v.val := by
  have hzero (a : ℕ) : tag v.val a = 0 ↔ a < v.val := by
    unfold tag; split <;> (try split) <;> simp_all
  have htwo (a : ℕ) : tag v.val a ≠ 2 ↔ a ≤ v.val := by
    unfold tag; split <;> simp_all <;> omega
  have bound (t : Fin 4) : i.val+t.val < 10 := by omega
  simp only [q24,q10,cross,q15,q23,win,hzero,htwo,OMA.S_oeis_a249713.get,
    dif_pos (bound _)]

private theorem q32 {n : ℕ} (x : Word n) :
    good x = true ↔ ∀ i : Fin 7, ∃ v : Fin (n+1), cross (win (W:=4) (get x) i.val) 2 v.val := by
  simp only [good,decide_eq_true_eq,mem_powersetCard,subset_univ,true_and]
  constructor
  · intro h i
    obtain ⟨s,hs,v,hv,g⟩ := h i.val i.isLt
    exact ⟨⟨v,hv⟩,(q33 _).mp ⟨s,hs,g⟩⟩
  · intro h i hi
    obtain ⟨v,hv⟩ := h ⟨i,hi⟩
    obtain ⟨s,hs,g⟩ := (q33 _).mpr hv
    exact ⟨s,hs,v.val,v.isLt,g⟩

private theorem q11 {n : ℕ} (x : Word n) :
    good x = true ↔ ∃ v : Fin (n+1), q4 (q10 v x) := by
  rw [q32]
  constructor
  · intro h
    obtain ⟨v,hv⟩ := h 0
    have same : ∀ i : Fin 7, ∀ w : Fin (n+1), cross (win (W:=4) (get x) i.val) 2 w.val → v = w := by
      intro i
      induction i using Fin.induction with
      | zero => intro w hw; exact Fin.ext (q16 hv hw)
      | succ j ih =>
        intro w hw
        obtain ⟨u,hu⟩ := h j.castSucc
        exact (ih u hu).trans (Fin.ext (q34 hu hw))
    refine ⟨v,fun i => (q17 _ _ _).mpr ?_⟩
    obtain ⟨w,hw⟩ := h i
    exact same i w hw ▸ hw
  · rintro ⟨v,h⟩ i
    exact ⟨v,(q17 _ _ _).mp (h i)⟩

private theorem q18 {n : ℕ} {x : Word n} {v w : Fin (n+1)}
    (h : q4 (q10 v x)) (g : q4 (q10 w x)) : v = w :=
  Fin.ext (q16 ((q17 _ _ 0).mp (h 0)) ((q17 _ _ 0).mp (g 0)))


private def q19 (l h : ℕ) (c : Tag) := if c = 0 then l else if c = 1 then 1 else h
private theorem q25 {n : ℕ} (v : Fin (n+1)) (c : Tag) :
    Fintype.card {x : Fin (n+1) // tag v.val x.val = c} = q19 v.val (n-v.val) c := by
  rw [Fintype.card_subtype]
  fin_cases c
  · have eqset : univ.filter (fun x : Fin (n+1) => tag v.val x.val = 0) = Iio v := by
      ext x
      simp only [mem_filter,mem_univ,true_and,mem_Iio]
      change _ ↔ x.val < v.val
      unfold tag
      split <;> (try split) <;> simp_all
    exact (congrArg Finset.card eqset).trans (Fin.card_Iio _)
  · have eqset : univ.filter (fun x : Fin (n+1) => tag v.val x.val = 1) = {v} := by
      ext x
      simp only [mem_filter,mem_univ,true_and,mem_singleton,← Fin.val_inj]
      unfold tag
      split <;> (try split) <;> simp_all
      omega
    exact (congrArg Finset.card eqset).trans (card_singleton _)
  · have eqset : univ.filter (fun x : Fin (n+1) => tag v.val x.val = 2) = Ioi v := by
      ext x
      simp only [mem_filter,mem_univ,true_and,mem_Ioi]
      change _ ↔ v.val < x.val
      unfold tag
      split <;> (try split) <;> simp_all <;> omega
    exact (congrArg Finset.card eqset).trans (Fin.card_Ioi _)

private abbrev Paint (n : ℕ) (v : Fin (n+1)) (c : Fin 10 → Tag) :=
  (i : Fin 10) → {x : Fin (n+1) // tag v.val x.val = c i}

private abbrev Shape := {c : Fin 10 → Tag // q4 c}

private def q49 {n : ℕ} (z : Σ v : Fin (n+1), Σ c : Shape, Paint n v c.val) :
    {x : Word n // good x = true} :=
  let x := fun i => (z.2.2 i).val
  have hc : q10 z.1 x = z.2.1.val := funext (fun i => (z.2.2 i).property)
  ⟨x,(q11 x).mpr ⟨z.1,hc ▸ z.2.1.property⟩⟩

private theorem q26 (n : ℕ) : Function.Bijective (@q49 n) := by
  constructor
  · rintro ⟨v,⟨c,hc⟩,x⟩ ⟨w,⟨d,hd⟩,y⟩ hh
    have eqxy : (fun i => (x i).val) = (fun i => (y i).val) := congrArg Subtype.val hh
    have colx : q10 v (fun i => (x i).val) = c := funext fun i => (x i).property
    have coly : q10 w (fun i => (y i).val) = d := funext fun i => (y i).property
    have h1 : q4 (q10 v (fun i => (x i).val)) := by rw [colx]; exact hc
    have h2 : q4 (q10 w (fun i => (x i).val)) := by rw [eqxy,coly]; exact hd
    have hv : v=w := q18 h1 h2
    subst w
    have hcd : c=d := colx.symm.trans ((congrArg (q10 v) eqxy).trans coly)
    subst d
    have : x=y := funext (fun i => Subtype.ext (congrFun eqxy i))
    subst y
    rfl
  · rintro ⟨x,hx⟩
    obtain ⟨v,hv⟩ := (q11 _).mp hx
    exact ⟨⟨v,⟨q10 v x,hv⟩,fun i => ⟨x i,rfl⟩⟩,rfl⟩

private def total (l h : ℕ) : ℕ := ∑ c : Shape, ∏ i, q19 l h (c.val i)

private theorem q27 (n : ℕ) : (a n : ℚ) =
    ∑ j ∈ range (n+1), (total j (n-j) : ℚ) := by
  classical
  have e := Fintype.card_congr (Equiv.ofBijective (fun z => @q49 n z) (q26 n))
  rw [Fintype.card_subtype] at e
  unfold a
  push_cast
  rw [← e,Fintype.card_sigma,Nat.cast_sum,← Fin.sum_univ_eq_sum_range]
  apply Fintype.sum_congr
  intro v
  simp only [Fintype.card_sigma,Fintype.card_pi,q25,total]


/-- Only extend words whose shorter suffix already meets every window test. -/
private def cut {m : ℕ} (c : Fin m → Tag) (i : ℕ) (hi : i+4 ≤ m) : Prop :=
  let y (t : Fin 4) := c ⟨i+t.val,by omega⟩
  (∑ t, if y t = 0 then 1 else 0 : ℕ) < 2 ∧ 2 < (∑ t, if y t ≠ 2 then 1 else 0 : ℕ)

private def valid {m : ℕ} (c : Fin m → Tag) := ∀ i h, cut c i h
private def front {m : ℕ} (c : Fin m → Tag) : Prop :=
  if h : 0+4 ≤ m then cut c 0 h else True
private instance {m : ℕ} (c : Fin m → Tag) : Decidable (front c) := by
  unfold front cut; split <;> infer_instance

private lemma vc {m : ℕ} (a : Tag) (c : Fin m → Tag) :
    valid (Fin.cons a c : Fin (m+1) → Tag) ↔
    valid c ∧ front (Fin.cons a c : Fin (m+1) → Tag) := by
  have e (i : ℕ) (h : i+4 ≤ m) :
      cut (Fin.cons a c : Fin (m+1) → Tag) (i+1) (by omega) ↔ cut c i h := by
    have v (t : Fin 4) :
        (Fin.cons a c : Fin (m+1) → Tag) ⟨i+1+t.val,by omega⟩ =
          c ⟨i+t.val,by omega⟩ := by
      rw [show (⟨i+1+t.val,by omega⟩ : Fin (m+1)) =
        (⟨i+t.val,by omega⟩ : Fin m).succ by apply Fin.ext; simp; omega,Fin.cons_succ]
    simp only [cut,v]
  constructor
  · intro b
    refine ⟨fun i h => (e i h).mp (b _ _),?_⟩
    unfold front
    split
    · exact b _ _
    · trivial
  · rintro ⟨b,f⟩ (_|i) hi
    · simpa only [front,dif_pos hi] using f
    · exact (e i (by omega)).mpr (b i (by omega))

private def gen : (m : ℕ) → List (Fin m → Tag)
  | 0 => [Fin.elim0]
  | m+1 => ((gen m).map (Fin.cons 0) ++ (gen m).map (Fin.cons 1) ++
      (gen m).map (Fin.cons 2)).filter (fun c => decide (front c))

private theorem filt {m : ℕ} (f : (Fin m → Tag) → ℕ) (xs : List (Fin m → Tag)) :
    ((xs.filter (fun c => decide (front c))).map f).sum =
      (xs.map fun c => if front c then f c else 0).sum := by
  induction xs with
  | nil => rfl
  | cons x xs h => by_cases e : front x <;> simp [e,h]

open scoped Classical in
private theorem weighted (m : ℕ) (f : (Fin m → Tag) → ℕ) :
    (∑ c, if valid c then f c else 0) = ((gen m).map f).sum := by
  induction m with
  | zero =>
    have v (c : Fin 0 → Tag) : valid c := by intro i h; omega
    simp [gen,v,Unique.eq_default (Fin.elim0 : Fin 0 → Tag)]
  | succ m ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (m+1) => Tag)).sum_comp,Fintype.sum_prod_type]
    simp only [Fin.sum_univ_three,gen,filt,List.map_append,List.sum_append,List.map_map]
    rw [← ih,← ih,← ih]
    simp only [Fin.consEquiv,Equiv.coe_fn_mk,Function.comp_apply,vc,← ite_and]

private def cnt (c : Fin 10 → Tag) (x : Tag) : ℕ := ∑ i, if c i = x then 1 else 0
private def exps (c : Fin 10 → Tag) : ℕ × ℕ := (cnt c 0,cnt c 2)
private def eval (l h : ℕ) (p : ℕ × ℕ) := l^p.1*h^p.2

private theorem q50 (c : Fin 10 → Tag) (l h : ℕ) :
    ∏ i, q19 l h (c i) = eval l h (exps c) := by
  have w (a : Tag) : q19 l h a = l^(if a=0 then 1 else 0 : ℕ)*h^(if a=2 then 1 else 0 : ℕ) := by
    fin_cases a <;> simp [q19]
  simp only [w,prod_mul_distrib,prod_pow_eq_pow_sum,eval,exps,cnt]

private abbrev Hist := List ((ℕ × ℕ) × ℕ)
private def bump (key : ℕ × ℕ) : Hist → Hist
  | [] => [(key,1)]
  | (p,k)::xs => if key=p then (p,k+1)::xs else (p,k)::bump key xs

/-- Each exponent pair records how many positions take a lower or a higher value. -/
private def tally (xs : List (ℕ × ℕ)) : Hist := xs.foldr bump []
private def q3 (l h : ℕ) (xs : Hist) := (xs.map (fun p => p.2*eval l h p.1)).sum

private theorem q28 (key : ℕ × ℕ) (l h : ℕ) (xs : Hist) :
    q3 l h (bump key xs) = eval l h key + q3 l h xs := by
  induction xs with
  | nil => simp [q3,bump]
  | cons p xs ih =>
    rcases p with ⟨p,k⟩
    by_cases he : key=p
    · subst key
      simp [bump,q3,Nat.add_mul]
      omega
    · simp [bump,he,q3] at ih ⊢
      omega

private theorem q21 (l h : ℕ) (xs : List (ℕ × ℕ)) :
    q3 l h (tally xs) = (xs.map (eval l h)).sum := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    change q3 l h (bump p (tally xs)) = _
    rw [q28,ih,List.map_cons,List.sum_cons]


private def q12 (l h : ℕ) : ℕ :=
  2*h^3*l^3 + 38*h^3*l^2 + 28*h^3*l + 4*h^3 + 38*h^2*l^3 + 272*h^2*l^2 + 168*h^2*l + 21*h^2 + 28*h*l^3 + 168*h*l^2 + 90*h*l + 10*h + 4*l^3 + 21*l^2 + 10*l + 1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
private theorem q29 (l h : ℕ) : total l h = q12 l h := by
  classical
  have e (c : Fin 10 → Tag) : q4 c ↔ valid c := by
    constructor
    · intro g i hi
      exact g ⟨i,by omega⟩
    · intro g i
      exact g i (by omega)
  unfold total
  rw [← Finset.sum_subtype (univ.filter q4) (by simp)
    (fun c : Fin 10 → Tag => ∏ i, q19 l h (c i))]
  simp only [Finset.sum_filter,q50,e]
  rw [weighted]
  change ((gen 10).map (eval l h ∘ exps)).sum = _
  rw [← List.map_map,← q21]
  have eq : tally ((gen 10).map exps) = [((0,3),4),((1,3),28),((0,2),21),((1,2),168),((2,3),38),((2,2),272),((0,1),10),((1,1),90),((2,1),168),((3,3),2),((3,2),38),((3,1),28),((0,0),1),((1,0),10),((2,0),21),((3,0),4)] := by decide +kernel
  rw [eq]
  simp [q3,eval,q12]
  ring

private def H (n t : ℚ) : ℚ :=
  (t*(n*(n*(-770*n - 5348) - 8666) + t*(n*(n*(-945*n - 7350) - 1365) + t*(n*(n*(2450*n + 20720) + 37100) + t*(n*(n*(105*n - 3360) - 26145) + t*(n*(966 - 252*n) + t*(210*n - 60*t + 210) + 8862) - 22680) + 11830) + 5040) - 2992))/210

private def P (n : ℚ) : ℚ :=
  (n*(n*(n*(n*(n*(n*(3*n + 266) + 2492) + 6300) + 5957) + 784) - 892) + 210)/210

private theorem q30 (n b : ℕ) (hb : b ≤ n+1) :
    ∑ j ∈ range b, (total j (n-j) : ℚ) = H n b := by
  induction b with
  | zero => simp only [range_zero,sum_empty,Nat.cast_zero,H,zero_mul,zero_div]
  | succ b ih =>
    rw [sum_range_succ,ih (by omega),q29]
    unfold q12 H
    push_cast [Nat.cast_sub (show b ≤ n by omega)]
    ring

private theorem value (n : ℕ) : (a n : ℚ) = P n := by
  rw [q27,q30 n (n+1) le_rfl]
  unfold H P
  push_cast
  ring

private theorem q13 (n : ℕ) (hn : 9 ≤ n) :
    (a n : ℚ) = 8 * a (n - 1) - 28 * a (n - 2) + 56 * a (n - 3) - 70 * a (n - 4) + 56 * a (n - 5) - 28 * a (n - 6) + 8 * a (n - 7) - a (n - 8) := by
  simp (disch := omega) [value,P,Nat.cast_sub]
  ring

set_option maxHeartbeats 1200000 in
private theorem q31 :
    PowerSeries.mk (fun n => if n < 1 then 0 else (a n : ℚ)) * ((1 - X) ^ 8 : PowerSeries ℚ) = X * (72 + 601 * X - 344 * X ^ 2 - 411 * X ^ 3 + 152 * X ^ 4 - 5 * X ^ 5 + 8 * X ^ 6 - X ^ 7) := by
  ext (_|_|_|_|_|_|_|_|_|m) <;>
    simp [pow_succ,mul_add,mul_sub,sub_mul,← mul_assoc,coeff_succ_mul_X,
      coeff_X,coeff_mul_C,← map_ofNat (C : ℚ →+* _)]
  all_goals try (norm_num [value,P]; done)
  have h := q13 (m+9) (by omega)
  simp only [Nat.reduceSubDiff] at h
  linear_combination h

theorem result : type_of% @OMA.S_oeis_a249713.main := ⟨q31,q13⟩

end OMA.Ties249713

theorem OMA.solution : type_of% @OMA.S_oeis_a249713.main := OMA.Ties249713.result
