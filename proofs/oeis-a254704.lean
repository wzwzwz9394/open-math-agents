import OMAStatements.S_oeis_a254704

namespace OMA.Ties254704
open OMA.S_oeis_a254704 Finset PowerSeries

private def qa0 {W : ℕ} (y : Fin W → ℕ) (v : ℕ) := univ.filter (fun i => y i < v)
private def upto {W : ℕ} (y : Fin W → ℕ) (v : ℕ) := univ.filter (fun i => y i ≤ v)
private def qa1 {W : ℕ} (y : Fin W → ℕ) (k v : ℕ) := (qa0 y v).card < k ∧ k < (upto y v).card

/-- A tie at the cut means fewer than k entries are strictly below v and more than k are at most v. -/
private theorem qa2 {W k v : ℕ} (y : Fin W → ℕ) :
    (∃ S : Finset (Fin W), S.card = k ∧ (∀ i ∈ S, y i ≤ v) ∧ (∃ i ∈ S, y i = v) ∧
      (∀ i ∉ S, v ≤ y i) ∧ (∃ i ∉ S, y i = v)) ↔ qa1 y k v := by
  have il (i) : i ∈ qa0 y v ↔ y i < v := by simp [qa0]
  have iu (i) : i ∈ upto y v ↔ y i ≤ v := by simp [upto]
  constructor
  · rintro ⟨S,hS,hlo,⟨i,hi,ei⟩,hhi,⟨j,hj,ej⟩⟩
    have hls : qa0 y v ⊆ S := by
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
    have sub : qa0 y v ⊆ upto y v := fun i hi => (iu i).mpr ((il i).mp hi).le
    obtain ⟨S,hls,hsu,hs⟩ := exists_subsuperset_card_eq sub hl.le hu.le
    have lo : ∃ i ∈ S, i ∉ qa0 y v := by
      by_contra! h
      have := card_le_card (show S ⊆ qa0 y v from h)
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
private theorem qa3 {W : ℕ} (y : Fin W → ℕ) (v : ℕ) :
    (qa0 y v).card = ∑ t : Fin W, if y t < v then 1 else 0 := by simp [qa0]
private theorem qa4 {W : ℕ} (y : Fin W → ℕ) (v : ℕ) :
    (upto y v).card = ∑ t : Fin W, if y t ≤ v then 1 else 0 := by simp [upto]

/-- Sliding the window loses at most one of the entries counted at the qa0 threshold. -/
private theorem qa5 (f : ℕ → ℕ) (i d v w : ℕ) (h : v < w) :
    (upto (win (W:=d+1) f i) v).card ≤ (qa0 (win (W:=d+1) f (i+1)) w).card + 1 ∧
    (upto (win (W:=d+1) f (i+1)) v).card ≤ (qa0 (win (W:=d+1) f i) w).card + 1 := by
  have shared : (∑ j : Fin d, if f (i+1+j.val) ≤ v then 1 else 0) ≤
      ∑ j : Fin d, if f (i+1+j.val) < w then 1 else 0 := by
    apply sum_le_sum
    intro j _
    split <;> split <;> omega
  have ind (p : Prop) [Decidable p] : (if p then 1 else 0 : ℕ) ≤ 1 := by split <;> decide
  simp only [qa4,qa3]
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

private theorem qa6 {f : ℕ → ℕ} {i d k v w : ℕ}
    (hv : qa1 (win (W:=d+1) f i) k v) (hw : qa1 (win (W:=d+1) f (i+1)) k w) :
    v=w := by
  unfold qa1 at hv hw
  rcases lt_trichotomy v w with h | h | h
  · have := (qa5 f i d v w h).1; omega
  · exact h
  · have := (qa5 f i d w v h).2; omega

private theorem qa7 {W : ℕ} {y : Fin W → ℕ} {k v w : ℕ}
    (hv : qa1 y k v) (hw : qa1 y k w) : v=w := by
  have cmp (a b : ℕ) (h : a < b) : (upto y a).card ≤ (qa0 y b).card :=
    card_le_card (by
      intro i hi
      have hy : y i ≤ a := by simpa [upto] using hi
      simpa [qa0] using (hy.trans_lt h))
  unfold qa1 at hv hw
  rcases lt_trichotomy v w with h | h | h
  · have := cmp _ _ h; omega
  · exact h
  · have := cmp _ _ h; omega


private abbrev Word (n : ℕ) := Fin 10 → Fin (n+1)
private abbrev Tag := Fin 3
private def tag (v x : ℕ) : Tag := if x < v then 0 else if x = v then 1 else 2
private def qa8 {n : ℕ} (v : Fin (n+1)) (x : Word n) : Fin 10 → Tag :=
  fun i => tag v.val (x i).val

private def qa9 (c : Fin 10 → Tag) (i : Fin 6) : Prop :=
  let y (t : Fin 5) := c ⟨i.val+t.val,by omega⟩
  (∑ t, if y t = 0 then 1 else 0 : ℕ) < 2 ∧ 2 < (∑ t, if y t ≠ 2 then 1 else 0 : ℕ)

private def qaa (c : Fin 10 → Tag) := ∀ i, qa9 c i
private instance (c : Fin 10 → Tag) : Decidable (qaa c) := by unfold qaa qa9; infer_instance

private theorem qab {n : ℕ} (v : Fin (n+1)) (x : Word n) (i : Fin 6) :
    qa9 (qa8 v x) i ↔ qa1 (win (W:=5) (get x) i.val) 2 v.val := by
  have hzero (a : ℕ) : tag v.val a = 0 ↔ a < v.val := by
    unfold tag; split <;> (try split) <;> simp_all
  have htwo (a : ℕ) : tag v.val a ≠ 2 ↔ a ≤ v.val := by
    unfold tag; split <;> simp_all <;> omega
  have bound (t : Fin 5) : i.val+t.val < 10 := by omega
  simp only [qa9,qa8,qa1,qa3,qa4,win,hzero,htwo,OMA.S_oeis_a254704.get,
    dif_pos (bound _)]

private theorem qac {n : ℕ} (x : Word n) :
    good x = true ↔ ∀ i : Fin 6, ∃ v : Fin (n+1), qa1 (win (W:=5) (get x) i.val) 2 v.val := by
  simp only [good,decide_eq_true_eq,mem_powersetCard,subset_univ,true_and]
  constructor
  · intro h i
    obtain ⟨s,hs,v,hv,g⟩ := h i.val i.isLt
    exact ⟨⟨v,hv⟩,(qa2 _).mp ⟨s,hs,g⟩⟩
  · intro h i hi
    obtain ⟨v,hv⟩ := h ⟨i,hi⟩
    obtain ⟨s,hs,g⟩ := (qa2 _).mpr hv
    exact ⟨s,hs,v.val,v.isLt,g⟩

private theorem qad {n : ℕ} (x : Word n) :
    good x = true ↔ ∃ v : Fin (n+1), qaa (qa8 v x) := by
  rw [qac]
  constructor
  · intro h
    obtain ⟨v,hv⟩ := h 0
    have same : ∀ i : Fin 6, ∀ w : Fin (n+1), qa1 (win (W:=5) (get x) i.val) 2 w.val → v = w := by
      intro i
      induction i using Fin.induction with
      | zero => intro w hw; exact Fin.ext (qa7 hv hw)
      | succ j ih =>
        intro w hw
        obtain ⟨u,hu⟩ := h j.castSucc
        exact (ih u hu).trans (Fin.ext (qa6 hu hw))
    refine ⟨v,fun i => (qab _ _ _).mpr ?_⟩
    obtain ⟨w,hw⟩ := h i
    exact same i w hw ▸ hw
  · rintro ⟨v,h⟩ i
    exact ⟨v,(qab _ _ _).mp (h i)⟩

private theorem qae {n : ℕ} {x : Word n} {v w : Fin (n+1)}
    (h : qaa (qa8 v x)) (g : qaa (qa8 w x)) : v = w :=
  Fin.ext (qa7 ((qab _ _ 0).mp (h 0)) ((qab _ _ 0).mp (g 0)))


private def qaf (l h : ℕ) (c : Tag) := if c = 0 then l else if c = 1 then 1 else h
private theorem qag {n : ℕ} (v : Fin (n+1)) (c : Tag) :
    Fintype.card {x : Fin (n+1) // tag v.val x.val = c} = qaf v.val (n-v.val) c := by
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

private abbrev qah (n : ℕ) (v : Fin (n+1)) (c : Fin 10 → Tag) :=
  (i : Fin 10) → {x : Fin (n+1) // tag v.val x.val = c i}

private abbrev qai := {c : Fin 10 → Tag // qaa c}

private def qaj {n : ℕ} (z : Σ v : Fin (n+1), Σ c : qai, qah n v c.val) :
    {x : Word n // good x = true} :=
  let x := fun i => (z.2.2 i).val
  have hc : qa8 z.1 x = z.2.1.val := funext (fun i => (z.2.2 i).property)
  ⟨x,(qad x).mpr ⟨z.1,hc ▸ z.2.1.property⟩⟩

private theorem qak (n : ℕ) : Function.Bijective (@qaj n) := by
  constructor
  · rintro ⟨v,⟨c,hc⟩,x⟩ ⟨w,⟨d,hd⟩,y⟩ hh
    have eqxy : (fun i => (x i).val) = (fun i => (y i).val) := congrArg Subtype.val hh
    have colx : qa8 v (fun i => (x i).val) = c := funext fun i => (x i).property
    have coly : qa8 w (fun i => (y i).val) = d := funext fun i => (y i).property
    have h1 : qaa (qa8 v (fun i => (x i).val)) := by rw [colx]; exact hc
    have h2 : qaa (qa8 w (fun i => (x i).val)) := by rw [eqxy,coly]; exact hd
    have hv : v=w := qae h1 h2
    subst w
    have hcd : c=d := colx.symm.trans ((congrArg (qa8 v) eqxy).trans coly)
    subst d
    have : x=y := funext (fun i => Subtype.ext (congrFun eqxy i))
    subst y
    rfl
  · rintro ⟨x,hx⟩
    obtain ⟨v,hv⟩ := (qad _).mp hx
    exact ⟨⟨v,⟨qa8 v x,hv⟩,fun i => ⟨x i,rfl⟩⟩,rfl⟩

private def qal (l h : ℕ) : ℕ := ∑ c : qai, ∏ i, qaf l h (c.val i)

private theorem qam (n : ℕ) : (a n : ℚ) =
    ∑ j ∈ range (n+1), (qal j (n-j) : ℚ) := by
  classical
  have e := Fintype.card_congr (Equiv.ofBijective (fun z => @qaj n z) (qak n))
  rw [Fintype.card_subtype] at e
  unfold a
  push_cast
  rw [← e,Fintype.card_sigma,Nat.cast_sum,← Fin.sum_univ_eq_sum_range]
  apply Fintype.sum_congr
  intro v
  simp only [Fintype.card_sigma,Fintype.card_pi,qag,qal]


/-- Only extend words whose shorter suffix already meets every window test. -/
private def cut {m : ℕ} (c : Fin m → Tag) (i : ℕ) (hi : i+5 ≤ m) : Prop :=
  let y (t : Fin 5) := c ⟨i+t.val,by omega⟩
  (∑ t, if y t = 0 then 1 else 0 : ℕ) < 2 ∧ 2 < (∑ t, if y t ≠ 2 then 1 else 0 : ℕ)

private def valid {m : ℕ} (c : Fin m → Tag) := ∀ i h, cut c i h
private def front {m : ℕ} (c : Fin m → Tag) : Prop :=
  if h : 0+5 ≤ m then cut c 0 h else True
private instance {m : ℕ} (c : Fin m → Tag) : Decidable (front c) := by
  unfold front cut; split <;> infer_instance

private lemma vc {m : ℕ} (a : Tag) (c : Fin m → Tag) :
    valid (Fin.cons a c : Fin (m+1) → Tag) ↔
    valid c ∧ front (Fin.cons a c : Fin (m+1) → Tag) := by
  have e (i : ℕ) (h : i+5 ≤ m) :
      cut (Fin.cons a c : Fin (m+1) → Tag) (i+1) (by omega) ↔ cut c i h := by
    have v (t : Fin 5) :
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

private theorem qap (c : Fin 10 → Tag) (l h : ℕ) :
    ∏ i, qaf l h (c i) = eval l h (exps c) := by
  have w (a : Tag) : qaf l h a = l^(if a=0 then 1 else 0 : ℕ)*h^(if a=2 then 1 else 0 : ℕ) := by
    fin_cases a <;> simp [qaf]
  simp only [w,prod_mul_distrib,prod_pow_eq_pow_sum,eval,exps,cnt]

private abbrev Hist := List ((ℕ × ℕ) × ℕ)
private def bump (key : ℕ × ℕ) : Hist → Hist
  | [] => [(key,1)]
  | (p,k)::xs => if key=p then (p,k+1)::xs else (p,k)::bump key xs

/-- Each exponent pair records how many positions take a qa0 or a higher value. -/
private def qaq (xs : List (ℕ × ℕ)) : Hist := xs.foldr bump []
private def qar (l h : ℕ) (xs : Hist) := (xs.map (fun p => p.2*eval l h p.1)).sum

private theorem qas (key : ℕ × ℕ) (l h : ℕ) (xs : Hist) :
    qar l h (bump key xs) = eval l h key + qar l h xs := by
  induction xs with
  | nil => simp [qar,bump]
  | cons p xs ih =>
    rcases p with ⟨p,k⟩
    by_cases he : key=p
    · subst key
      simp [bump,qar,Nat.add_mul]
      omega
    · simp [bump,he,qar] at ih ⊢
      omega

private theorem qat (l h : ℕ) (xs : List (ℕ × ℕ)) :
    qar l h (qaq xs) = (xs.map (eval l h)).sum := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    change qar l h (bump p (qaq xs)) = _
    rw [qas,ih,List.map_cons,List.sum_cons]


private def qcm (l h : ℕ) : ℕ :=
  219*h^4*l^2 + 300*h^4*l + 50*h^4 + 540*h^3*l^2 + 560*h^3*l + 80*h^3 + 420*h^2*l^2 + 360*h^2*l + 45*h^2 + 120*h*l^2 + 90*h*l + 10*h + 15*l^2 + 10*l + 1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
private theorem qcn (l h : ℕ) : qal l h = qcm l h := by
  classical
  have e (c : Fin 10 → Tag) : qaa c ↔ valid c := by
    constructor
    · intro g i hi
      exact g ⟨i,by omega⟩
    · intro g i
      exact g i (by omega)
  unfold qal
  rw [← Finset.sum_subtype (univ.filter qaa) (by simp)
    (fun c : Fin 10 → Tag => ∏ i, qaf l h (c i))]
  simp only [Finset.sum_filter,qap,e]
  rw [weighted]
  change ((gen 10).map (eval l h ∘ exps)).sum = _
  rw [← List.map_map,← qat]
  have eq : qaq ((gen 10).map exps) = [((0,4),50),((1,4),300),((0,3),80),((1,3),560),((0,2),45),((1,2),360),((2,4),219),((2,3),540),((2,2),420),((0,1),10),((1,1),90),((2,1),120),((0,0),1),((1,0),10),((2,0),15)] := by decide +kernel
  rw [eq]
  simp [qar,eval,qcm]
  ring

private def H (n t : ℚ) : ℚ :=
  (t*(n*(n*(n*(-4445*n - 14700) - 15316) - 4480) + t*(n*(n*(n*(2835*n + 20370) + 40950) + 28910) + t*(n*(n*(n*(5110*n + 15260) + 1960) - 21000) + t*(n*(n*(-15330*n - 42840) - 29050) + t*(n*(18396*n + 36540) + t*(-10220*n + 2190*t - 10465) + 14805) - 1050) - 10955) + 5250) + 295))/70

private def P (n : ℚ) : ℚ :=
  (n*(n*(n*(n*(n*(n*(146*n + 1330) + 3640) + 4200) + 2639) + 1820) + 995) + 70)/70

private theorem qco (n b : ℕ) (hb : b ≤ n+1) :
    ∑ j ∈ range b, (qal j (n-j) : ℚ) = H n b := by
  induction b with
  | zero => simp only [range_zero,sum_empty,Nat.cast_zero,H,zero_mul,zero_div]
  | succ b ih =>
    rw [sum_range_succ,ih (by omega),qcn]
    unfold qcm H
    push_cast [Nat.cast_sub (show b ≤ n by omega)]
    ring

private theorem value (n : ℕ) : (a n : ℚ) = P n := by
  rw [qam,qco n (n+1) le_rfl]
  unfold H P
  push_cast
  ring

private theorem qcp (n : ℕ) (hn : 9 ≤ n) :
    (a n : ℚ) = 8 * a (n - 1) - 28 * a (n - 2) + 56 * a (n - 3) - 70 * a (n - 4) + 56 * a (n - 5) - 28 * a (n - 6) + 8 * a (n - 7) - a (n - 8) := by
  simp (disch := omega) [value,P,Nat.cast_sub]
  ring

set_option maxHeartbeats 1200000 in
private theorem qcq :
    PowerSeries.mk (fun n => if n < 1 then 0 else (a n : ℚ)) * ((1 - X) ^ 8 : PowerSeries ℚ) = X * (212 + 2846 * X + 6804 * X ^ 2 + 1163 * X ^ 3 - 472 * X ^ 4 - 48 * X ^ 5 + 8 * X ^ 6 - X ^ 7) := by
  ext (_|_|_|_|_|_|_|_|_|m) <;>
    simp [pow_succ,mul_add,mul_sub,sub_mul,← mul_assoc,coeff_succ_mul_X,
      coeff_X,coeff_mul_C,← map_ofNat (C : ℚ →+* _)]
  all_goals try (norm_num [value,P]; done)
  have h := qcp (m+9) (by omega)
  simp only [Nat.reduceSubDiff] at h
  linear_combination h

theorem result : type_of% @OMA.S_oeis_a254704.main := ⟨qcq,qcp⟩

end OMA.Ties254704

theorem OMA.solution : type_of% @OMA.S_oeis_a254704.main := OMA.Ties254704.result
