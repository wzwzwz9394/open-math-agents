import OMAStatements.S_oeis_a224666

namespace OMA.P_oeis_a224666

open OMA.S_oeis_a224666


/- Away from the two off-diagonal corners every entry is binary.
   At each corner only the support affects validity. -/
private abbrev Row := Fin 16
private abbrev Pos := Fin 4
private def nz (a : ℕ) := decide (a ≠ 0)
private def bit (r : Row) (i : Pos) := r.val.testBit i.val

private noncomputable def rows : Row ≃ (Pos → Bool) :=
  Equiv.ofBijective bit ((Fintype.bijective_iff_injective_and_card _).mpr (by
    refine ⟨fun a b h => ?_,by simp [Row,Pos]⟩
    exact (by decide +kernel : ∀ a b : Row, (∀ i, bit a i = bit b i) → a = b) a b (congrFun h)))

private def block (a b c d : Bool) : Bool :=
  (a == d && !b && !c) || (a != d && (!b || !c))

private theorem diag {a b c d : ℕ} (h : isIdempotent2x2 a b c d) : a ≤ 1 ∧ d ≤ 1 :=
  ⟨by nlinarith [h.1],by nlinarith [h.2.2.2]⟩

private theorem check {a b c d : ℕ} (ha : a ≤ 1) (hd : d ≤ 1) :
    isIdempotent2x2 a b c d ↔ block (nz a) (nz b) (nz c) (nz d) = true := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with rfl | rfl <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd with rfl | rfl <;>
    by_cases hb : b = 0 <;> by_cases hc : c = 0 <;>
    simp [block,nz,hb,hc,isIdempotent2x2] <;> omega

private lemma inner_le_one {n : ℕ} {A : Fin 4 → Fin 4 → Fin (n + 1)} (h : isValid n A)
    (i j : Fin 4) (h1 : ¬(i.1 = 0 ∧ j.1 = 3)) (h2 : ¬(i.1 = 3 ∧ j.1 = 0)) :
    (A i j).1 ≤ 1 := by
  by_cases hlt : i.1 < 3 ∧ j.1 < 3
  · have hsp := diag (h ⟨i.1, hlt.1⟩ ⟨j.1, hlt.2⟩)
    exact hsp.1
  · have hpos : 0 < i.1 ∧ 0 < j.1 := by omega
    have hsp := diag (h ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩)
    have hi : (⟨i.1 - 1, by omega⟩ : Fin 3).succ = i := Fin.ext (by simp; omega)
    have hj : (⟨j.1 - 1, by omega⟩ : Fin 3).succ = j := Fin.ext (by simp; omega)
    rw [hi, hj] at hsp
    exact hsp.2


private def adj (r s : Row) : Bool := decide (∀ j : Fin 3,
  block (bit r j.castSucc) (bit r j.succ) (bit s j.castSucc) (bit s j.succ) = true)

private def ok {k : ℕ} (s : Fin (k+1) → Row) : Bool :=
  decide (∀ i : Fin k, adj (s i.castSucc) (s i.succ) = true)

private abbrev Mat (n : ℕ) := Pos → Pos → Fin (n+1)
private abbrev Support := {s : Pos → Row // ok s = true}
private abbrev Corner (n : ℕ) (b : Bool) := {x : Fin (n+1) // nz x.val = b}
private abbrev DataS (n : ℕ) := Σ s : Support,
  Corner n (bit (s.val 0) 3) × Corner n (bit (s.val 3) 0)

private theorem legal {n : ℕ} (A : Mat n) (s : Pos → Row)
    (h : ∀ i j, nz (A i j).val = bit (s i) j)
    (l : ∀ i j : Pos, ¬(i.val=0 ∧ j.val=3) → ¬(i.val=3 ∧ j.val=0) → (A i j).val ≤ 1) :
    isValid n A ↔ ok s = true := by
  simp only [isValid,ok,adj,decide_eq_true_eq]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  rw [check (l _ _ (by simp; omega) (by simp; omega)) (l _ _ (by simp) (by simp)),h,h,h,h]

private def build {n : ℕ} (hn : n ≥ 1) (p : DataS n) : Mat n := fun i j =>
  if i.val=0 ∧ j.val=3 then p.2.1.val
  else if i.val=3 ∧ j.val=0 then p.2.2.val
  else ⟨(bit (p.1.val i) j).toNat,by cases bit (p.1.val i) j <;> simp; omega⟩

private theorem supp {n : ℕ} (hn : n ≥ 1) (p : DataS n) (i j : Pos) :
    nz (build hn p i j).val = bit (p.1.val i) j := by
  unfold build
  split_ifs with h k
  · obtain ⟨rfl,rfl⟩ : i=0 ∧ j=3 := ⟨Fin.ext h.1,Fin.ext h.2⟩
    exact p.2.1.property
  · obtain ⟨rfl,rfl⟩ : i=3 ∧ j=0 := ⟨Fin.ext k.1,Fin.ext k.2⟩
    exact p.2.2.property
  · exact (by decide : ∀ b : Bool, nz b.toNat = b) _

private def join {n : ℕ} (hn : n ≥ 1) (p : DataS n) : {A : Mat n // isValid n A} :=
  ⟨build hn p,(legal _ _ (supp hn p) (by
    intro i j a b
    simp only [build,if_neg a,if_neg b]
    cases bit (p.1.val i) j <;> decide)).mpr p.1.property⟩

private theorem bij {n : ℕ} (hn : n ≥ 1) : Function.Bijective (join hn) := by
  constructor
  · rintro ⟨s,x,y⟩ ⟨t,u,v⟩ e
    have h := congrArg Subtype.val e
    change build hn ⟨s,x,y⟩ = build hn ⟨t,u,v⟩ at h
    have st : s = t := by
      apply Subtype.ext
      funext i
      apply rows.injective
      funext j
      change bit (s.val i) j = bit (t.val i) j
      exact (supp hn ⟨s,x,y⟩ i j).symm.trans (by rw [h]; exact supp hn _ i j)
    subst t
    have xx : x = u := Subtype.ext (congrFun (congrFun h 0) 3)
    have yy : y = v := Subtype.ext (congrFun (congrFun h 3) 0)
    subst u; subst v; rfl
  · rintro ⟨A,ha⟩
    let s : Pos → Row := fun i => rows.symm (fun j => nz (A i j).val)
    have h (i j) : nz (A i j).val = bit (s i) j :=
      congrFun (rows.apply_symm_apply (fun j => nz (A i j).val)).symm j
    refine ⟨⟨⟨s,(legal A s h (inner_le_one ha)).mp ha⟩,⟨A 0 3,h _ _⟩,⟨A 3 0,h _ _⟩⟩,?_⟩
    apply Subtype.ext
    funext i j
    simp only [join,build]
    split_ifs with a b
    · obtain ⟨rfl,rfl⟩ : i=0 ∧ j=3 := ⟨Fin.ext a.1,Fin.ext a.2⟩; rfl
    · obtain ⟨rfl,rfl⟩ : i=3 ∧ j=0 := ⟨Fin.ext b.1,Fin.ext b.2⟩; rfl
    · apply Fin.ext
      simp only [← h]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (inner_le_one ha i j a b) with e|e <;> rw [e] <;> rfl

private theorem corner (n : ℕ) (b : Bool) :
    Fintype.card (Corner n b) = if b then n else 1 := by
  cases b <;> simp [Corner,nz,Fin.val_eq_zero_iff,Fintype.card_subtype_compl]


private def paths (v : Bool) : ℕ → Row → ℕ
  | 0,r => if bit r 0 = v then 1 else 0
  | k+1,r => ∑ u : Row, if adj r u then paths v k u else 0

private theorem path_sum (v : Bool) (k : ℕ) (r : Row) :
    (∑ s : Fin k → Row, if ok (Fin.cons r s : Fin (k+1) → Row) = true ∧
      bit ((Fin.cons r s : Fin (k+1) → Row) (Fin.last k)) 0 = v then 1 else 0) =
        paths v k r := by
  induction k generalizing r with
  | zero => simp [paths,ok,Fin.last]
  | succ k ih =>
    rw [← (Fin.consEquiv fun _ => Row).sum_comp,Fintype.sum_prod_type,paths]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← ih]
    by_cases h : adj r u = true <;>
      simp only [Fin.consEquiv,Equiv.coe_fn_mk,ok,decide_eq_true_eq,
        Fin.forall_fin_succ,Fin.castSucc_succ,Fin.castSucc_zero,Fin.cons_zero,Fin.cons_succ,show Fin.last (k+1) = (Fin.last k).succ from rfl,
        h,Bool.false_eq_true,if_true,if_false,true_and,false_and,Finset.sum_const_zero]

private def total (x y : Bool) := ∑ r : Row, if bit r 3 = x then paths y 3 r else 0

private theorem total_sum (x y : Bool) :
    (∑ s : Support, if bit (s.val 0) 3 = x ∧ bit (s.val 3) 0 = y then 1 else 0) =
      total x y := by
  let f (s : Pos → Row) : ℕ := if bit (s 0) 3 = x ∧ bit (s 3) 0 = y then 1 else 0
  have e := Finset.sum_subtype (Finset.univ.filter (fun s : Pos → Row => ok s = true))
    (F := (inferInstance : Fintype Support)) (p := fun s => ok s = true) (by intro s; simp) f
  refine e.symm.trans ?_
  rw [Finset.sum_filter,← (Fin.consEquiv (n:=3) fun _ => Row).sum_comp,Fintype.sum_prod_type,total]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← path_sum]
  by_cases h : bit r 3 = x <;>
    simp only [Fin.consEquiv,Equiv.coe_fn_mk,f,Fin.cons_zero,h,if_true,if_false,true_and,false_and,
      ite_self,Finset.sum_const_zero,← ite_and]
  all_goals rfl

private lemma card_formula (n : ℕ) (hn : 1 ≤ n) :
    Fintype.card {A : Fin 4 → Fin 4 → Fin (n + 1) // isValid n A} =
      2 * n ^ 2 + 24 * n + 52 := by
  rw [Fintype.card_congr (Equiv.ofBijective _ (bij hn)).symm,Fintype.card_sigma]
  simp only [Fintype.card_prod,corner]
  have split (a b : Bool) :
      (if a then n else 1) * (if b then n else 1) =
      (if a=false ∧ b=false then 1 else 0) +
      (if a=true ∧ b=false then 1 else 0)*n +
      (if a=false ∧ b=true then 1 else 0)*n +
      (if a=true ∧ b=true then 1 else 0)*n^2 := by
    cases a <;> cases b <;> simp [sq]
  simp only [split,Finset.sum_add_distrib,← Finset.sum_mul,total_sum]
  have h : total false false = 52 ∧ total true false = 12 ∧
      total false true = 12 ∧ total true true = 2 := by decide +kernel
  rw [h.1,h.2.1,h.2.2.1,h.2.2.2]
  ring

private lemma a_eq (n : ℕ) (hn : 1 ≤ n) :
    a n = 2 * n ^ 2 + 24 * n + 52 := by
  unfold a
  rw [if_neg (by omega)]
  exact card_formula n hn

end OMA.P_oeis_a224666

open PowerSeries OMA.P_oeis_a224666 OMA.S_oeis_a224666 in
theorem OMA.solution : type_of% @OMA.S_oeis_a224666.main := by
  constructor
  · have hz : a 0 = 0 := rfl
    ring_nf
    ext (_|_|_|_|n) <;>
      simp (disch := omega) only [map_add,map_sub,← map_ofNat C,coeff_mul_C,coeff_mul_X_pow',
        coeff_X_pow,coeff_X,coeff_succ_mul_X,coeff_zero_mul_X,coeff_mk,if_pos,if_neg,
        hz,a_eq] <;> push_cast <;> ring_nf <;> simp [hz]
  · intro n hn
    simp (disch := omega) only [a_eq,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub,Nat.cast_ofNat]
    ring
