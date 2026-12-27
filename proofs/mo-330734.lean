import OMAStatements.S_mo_330734

open Finset
namespace Grid
variable {I J K L C : Type*}

def av {A : Type*} [Field A] [Fintype I] (f : I → A) := (∑ i, f i) / Fintype.card I
lemma av_mono [Fintype I] {f g : I → ℝ} (h : ∀ i, f i ≤ g i) : av f ≤ av g := div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (by positivity)
@[simp] lemma av_const [Fintype I] [Nonempty I] (x : ℝ) : av (fun _ : I => x) = x := by simp [av, Fintype.card_ne_zero, mul_div_cancel_left₀]
lemma av_add [Fintype I] (f g : I → ℝ) : av (fun i => f i + g i) = av f + av g := by simp [av, sum_add_distrib, add_div]
lemma av_mul [Fintype I] (x : ℝ) (f : I → ℝ) : av (fun i => x * f i) = x * av f := by simp [av, ← mul_sum, mul_div_assoc]
lemma av_sum [Fintype I] [Fintype J] (f : I → J → ℝ) : av (fun i => ∑ j, f i j) = ∑ j, av (fun i => f i j) := by simp only [av, ← Finset.sum_div]; rw [sum_comm]
lemma av_pi [Fintype I] [DecidableEq I] [Fintype J] (f : I → J → ℝ) : av (fun x : I → J => ∏ i, f i (x i)) = ∏ i, av (f i) := by classical simp [av, ← Fintype.prod_sum, prod_div_distrib]
lemma av_cs [Fintype I] [Nonempty I] (f g : I → ℝ) : av (fun i => f i * g i) ^ 2 ≤ av (fun i => (f i)^2) * av (fun i => (g i)^2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset I) f g
  simp only [av, div_pow, div_mul_div_comm, pow_two (Fintype.card I : ℝ)]
  exact div_le_div_of_nonneg_right h (by positivity)
lemma small_lower (u : ℝ) (h : |u| ≤ 1/2) : Real.exp (-2*|u|) ≤ 1+u := by
  rw [show -2 * |u| = -(2*|u|) by ring, Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have hu := neg_abs_le u
  have ha := abs_nonneg u
  have H := Real.add_one_le_exp (2*|u|)
  nlinarith [mul_le_mul_of_nonneg_right H (show 0 ≤ 1+u by linarith), mul_nonneg (show 0 ≤ 1-2*|u| by linarith) ha, mul_nonneg (show 0 ≤ u+|u| by linarith) ha]
lemma small_upper (u : ℝ) (h : |u| ≤ 1/2) : 1+u ≤ Real.exp (u-u^2/16) := by
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)]
  have hu := abs_le.mp h
  have ha := Real.add_one_le_exp (u/2)
  have hb : (1+u/2)^2 ≤ Real.exp u := by
    calc
      _ ≤ (Real.exp (u/2))^2 := by gcongr <;> linarith
      _ = _ := by rw [pow_two, ← Real.exp_add]; ring_nf
  have hc := Real.add_one_le_exp (-(u^2/16))
  rw [Real.exp_neg] at hc
  have hd : Real.exp (u^2/16) * (1-u^2/16) ≤ 1 := by rw [← le_div_iff₀' (Real.exp_pos _), one_div]; linarith
  have he : (1+u) ≤ (1+u/2)^2 * (1-u^2/16) := by
    nlinarith [mul_nonneg (sq_nonneg u) (show 0 ≤ 3-u-u^2/4 by nlinarith [mul_nonneg (show 0 ≤ 1/2+u by linarith) (show 0 ≤ 1/2-u by linarith)])]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
    _ = _ := mul_right_comm _ _ _
    _ = (1+u/2)^2 * ((Real.exp (u^2/16)) * (1-u^2/16)) := by ring
    _ ≤ (1+u/2)^2 * 1 := by gcongr
    _ ≤ _ := by linarith

set_option maxHeartbeats 2000000 in
lemma row [Fintype I] [DecidableEq I] [Fintype J] [Nonempty J] (f : I → J → ℝ)
    (hf : ∀ i j, |f i j| = 1) (w : ℝ) (hw : 512 ≤ w)
    (hw' : 64 * Real.exp 67072 < w * (Real.exp (-1536))^2)
    (hn : (Fintype.card I : ℝ) = w^2) :
    16 ≤ av (fun x : I → J => max 0 (∑ i, f i (x i))) + 4 * ∑ i, av (f i)^2 := by
  classical
  let μ i := av (f i)
  let s (x : I → J) := ∑ i, f i (x i)
  let g x := max 0 (s x)
  change 16 ≤ av g + 4 * ∑ i, μ i ^ 2
  have g0 : 0 ≤ av g := by simpa using av_mono (fun x => le_max_left (0 : ℝ) (s x))
  by_cases he : 4 ≤ ∑ i, μ i ^ 2
  · linarith
  have ha : ∑ i, |μ i| ≤ 3*w := by
    have H := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset I) (fun i => |μ i|) (fun _ => (1 : ℝ))
    simp [sq_abs, hn] at H
    nlinarith [mul_nonneg (sq_nonneg w) (show 0 ≤ 4 - ∑ i, μ i ^ 2 by linarith), sum_nonneg (s := (univ : Finset I)) (fun i _ => abs_nonneg (μ i))]
  let t := 256/w
  have wp : 0 < w := by linarith
  have tp : 0 ≤ t := by dsimp [t]; positivity
  have tw : t*w = 256 := div_mul_cancel₀ _ wp.ne'
  have th : t ≤ 1/2 := by dsimp [t]; rw [div_le_iff₀ wp]; linarith
  have td : t^2 * (Fintype.card I : ℝ) = 65536 := by rw [hn, ← mul_pow, tw]; norm_num
  have ma : ∀ i, |μ i| ≤ 1 := by
    intro i
    apply abs_le.mpr
    constructor
    · simpa [μ] using av_mono (fun j => (abs_le.mp ((hf i j).le)).1)
    · simpa [μ] using av_mono (fun j => (abs_le.mp ((hf i j).le)).2)
  have ta : t * ∑ i, |μ i| ≤ 768 := by nlinarith [mul_le_mul_of_nonneg_left ha tp]
  let Z (x : I → J) := ∏ i, (1+t*f i (x i))
  have lh : Real.exp (-1536) ≤ av Z := by
    rw [show av Z = _ from av_pi (fun i j => 1+t*f i j)]
    simp only [av_add, av_mul, av_const]
    calc
      _ ≤ Real.exp (∑ i, -2*|t*μ i|) := by apply Real.exp_le_exp.mpr; simp only [abs_mul, abs_of_nonneg tp, ← mul_sum]; linarith
      _ = _ := Real.exp_sum ..
      _ ≤ _ := by
        apply prod_le_prod
        · intros; positivity
        · intro i _; apply small_lower; rw [abs_mul,abs_of_nonneg tp]; nlinarith [mul_le_mul_of_nonneg_left (ma i) tp]
  have sqf i j : (f i j)^2 = 1 := by rw [← sq_abs, hf]; norm_num
  have uh : av (fun x => (Z x)^2) ≤ Real.exp 67072 := by
    simp only [Z, ← prod_pow]
    rw [av_pi (fun i j => (1+t*f i j)^2)]
    have ex i : av (fun j => (1+t*f i j)^2) = 1 + (2*t)*μ i + t^2 := by
      convert av_add (fun j => 1 + (2*t)*f i j) (fun _ : J => t^2) using 1
      · congr 1; funext j; nlinarith [congrArg (t^2 * ·) (sqf i j)]
      · simp [av_add, av_mul, μ]
    simp only [ex]
    calc
      _ ≤ ∏ i, Real.exp ((2*t)*μ i+t^2) := by
        apply prod_le_prod
        · intro i _; rw [← ex]; simpa using av_mono (fun j => sq_nonneg (1+t*f i j))
        · intro i _; linarith [Real.add_one_le_exp ((2*t)*μ i+t^2)]
      _ = _ := (Real.exp_sum ..).symm
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
        have h := sum_le_sum (s := (univ : Finset I)) (fun i _ => le_abs_self (μ i))
        nlinarith [mul_le_mul_of_nonneg_left h tp]
  let B (x : I → J) : ℝ := if w ≤ s x then 1 else 0
  have small x (hx : s x < w) : Z x ≤ Real.exp (-3840) := by
    calc
      _ ≤ ∏ i, Real.exp (t*f i (x i) - (t*f i (x i))^2/16) := by
        apply prod_le_prod
        · intro i _; have h := (abs_le.mp (hf i (x i)).le).1; nlinarith [mul_nonneg tp (by linarith : 0 ≤ f i (x i)+1)]
        · intro i _; apply small_upper; rwa [abs_mul,abs_of_nonneg tp,hf,mul_one]
      _ = _ := (Real.exp_sum ..).symm
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        simp only [sum_sub_distrib, mul_pow, sqf, mul_one, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
        dsimp [s] at hx
        nlinarith [mul_le_mul_of_nonneg_left hx.le tp]
  have sm : Real.exp (-3840) ≤ Real.exp (-1536)/2 := by
    have h := Real.add_one_le_exp 2304
    have e : Real.exp (-1536) = Real.exp (-3840) * Real.exp 2304 := by rw [← Real.exp_add]; norm_num
    nlinarith [mul_le_mul_of_nonneg_left h (Real.exp_pos (-3840)).le, Real.exp_pos (-3840)]
  have lB := av_mono (f := Z) (g := fun x => Real.exp (-3840) + Z x * B x) (by
    intro x; by_cases h : w ≤ s x
    · simp [B,h,(Real.exp_pos _).le]
    · simpa [B,h] using small x (lt_of_not_ge h))
  rw [av_add,av_const] at lB
  have cs := av_cs Z B
  have bs x : B x ^ 2 = B x := by dsimp [B]; split <;> norm_num
  simp only [bs] at cs
  have b0 : 0 ≤ av B := by simpa using av_mono (f := fun _ => (0:ℝ)) (g := B) (by intro x; dsimp [B]; split <;> norm_num)
  have lb : (Real.exp (-1536) / 2)^2 ≤ Real.exp 67072 * av B := by calc
    _ ≤ (av (fun x => Z x * B x))^2 := by gcongr <;> first | positivity | linarith
    _ ≤ _ := cs.trans (mul_le_mul_of_nonneg_right uh b0)
  have gb := av_mono (f := fun x => w * B x) (g := g) (by intro x; by_cases h : w ≤ s x <;> simp [g,B,h])
  rw [av_mul] at gb
  have e0 : 0 ≤ ∑ i, μ i^2 := by positivity
  by_contra! hbad
  have h16 : av g < 16 := by linarith
  nlinarith [mul_le_mul_of_nonneg_left lb wp.le, mul_le_mul_of_nonneg_left gb (Real.exp_pos 67072).le, mul_lt_mul_of_pos_left h16 (Real.exp_pos 67072)]

lemma finish [Fintype I] [Fintype J] [Fintype K] [Nonempty I] [Nonempty K] [DecidableEq J] [DecidableEq K]
    (a b : ℕ) (ha : Fintype.card I = a) (hk : Fintype.card K = b) (f : I → J → K → ℝ)
    (hpair : ∀ k d, ∑ i, ∑ j, f i j k * f i j d ≤ 2*(a:ℝ) + (if d=k then (a:ℝ)*b else 0))
    (hrow : ∀ x : J → K, ∑ i, max 0 (∑ j, f i j (x j)) ≤ 2*a)
    (est : ∀ i, 16 ≤ av (fun x : J → K => max 0 (∑ j, f i j (x j))) + 4 * ∑ j, av (f i j)^2) : False := by
  classical
  have en := av_mono (fun k => av_mono (hpair k))
  have e1 : ∀ (k : K), av (fun d : K => if d=k then (a:ℝ)*b else 0) = a := by
    intro k; simp [av,hk,show b ≠ 0 by rw [← hk]; exact Fintype.card_ne_zero]
  simp only [av_add, av_const, e1, av_sum, av_mul] at en
  have e2 (g : K → ℝ) : av (fun k => g k * av g) = (av g)^2 := by simp [av, ← sum_mul]; ring
  simp only [e2] at en
  have r := av_mono hrow
  rw [av_sum,av_const] at r
  have H := sum_le_sum (s := (univ : Finset I)) (fun i _ => est i)
  simp only [sum_const, card_univ, ha, nsmul_eq_mul, sum_add_distrib, ← mul_sum] at H
  have pos : 0 < (a:ℝ) := by exact_mod_cast (ha ▸ Fintype.card_pos (α := I))
  linarith

def bip (R : L → C → Prop) : SimpleGraph (L ⊕ C) where
  Adj
    | .inl x, .inr y => R x y
    | .inr y, .inl x => R x y
    | _, _ => False
  symm := ⟨by rintro (x|y) (x|y) h <;> exact h⟩
  loopless := ⟨by rintro (x|y) <;> exact id⟩
def pay (s : Finset C) (f : C → Bool) (b : Bool) := if ∀ x ∈ s, f x = b then s else ∅
lemma extract {L C : Type} [Fintype L] [Fintype C] (m n : ℕ) (R : L → C → Prop)
    (E : L ⊕ C ≃ Fin n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : ∀ u v, G.Adj (E u) (E v) ↔ (bip R).Adj u v)
    (color : Sym2 (Fin n) → Bool)
    (hc : ∀ S : Finset (Fin n), m ≤ (OMA.S_mo_330734.inducedEdges G S).card →
      ∃ e ∈ OMA.S_mo_330734.inducedEdges G S, ∃ f ∈ OMA.S_mo_330734.inducedEdges G S, color e ≠ color f) :
    ∃ col : L → C → Bool, ∀ (p : C → Prop) (nb : L → Finset C),
      (∀ l c, c ∈ nb l ↔ R l c ∧ p c) → ∀ b, (∑ l, (pay (nb l) (col l) b).card) < m := by
  classical
  let col (l : L) (c : C) := color s(E (Sum.inl l), E (Sum.inr c))
  refine ⟨col, ?_⟩
  intro p nb hn b
  let good l := ∀ c ∈ nb l, col l c = b
  let S : Finset (Fin n) := univ.filter fun v => Sum.elim good p (E.symm v)
  have hS (u : L ⊕ C) : E u ∈ S ↔ Sum.elim good p u := by simp [S]
  have memE (u v : L ⊕ C) : s(E u,E v) ∈ OMA.S_mo_330734.inducedEdges G S ↔
      (bip R).Adj u v ∧ Sum.elim good p u ∧ Sum.elim good p v := by
    simp [OMA.S_mo_330734.inducedEdges, Sym2.mem_iff, or_imp, forall_and, hG, hS]
  have mono : ∀ e ∈ OMA.S_mo_330734.inducedEdges G S, color e = b := by
    intro e
    induction e using Sym2.inductionOn with
    | _ u v =>
      obtain ⟨u, rfl⟩ := E.surjective u
      obtain ⟨v, rfl⟩ := E.surjective v
      cases u with
      | inl l =>
        cases v with
        | inl l' => exact fun h => False.elim ((memE _ _).1 h).1
        | inr c =>
          intro h
          obtain ⟨hr, hl, hp⟩ := (memE _ _).1 h
          exact hl c ((hn l c).2 ⟨hr, hp⟩)
      | inr c =>
        cases v with
        | inr c' => exact fun h => False.elim ((memE _ _).1 h).1
        | inl l =>
          intro h
          obtain ⟨hr, hp, hl⟩ := (memE _ _).1 h
          rw [Sym2.eq_swap]
          exact hl c ((hn l c).2 ⟨hr, hp⟩)
  have hl : (OMA.S_mo_330734.inducedEdges G S).card < m := by
    by_contra! h
    obtain ⟨e,he,f,hf,hd⟩ := hc S h
    exact hd ((mono e he).trans (mono f hf).symm)
  let T (l : L) := ↥(pay (nb l) (col l) b)
  have mem {l} (c : T l) : (R l c.val ∧ p c.val) ∧ good l := by
    have h := c.2
    change c.val ∈ pay _ _ _ at h
    unfold pay at h
    split at h
    · exact ⟨(hn _ _).1 h,by assumption⟩
    · simp at h
  let F : (l : L) × T l → ↥(OMA.S_mo_330734.inducedEdges G S) := fun ⟨l,c⟩ =>
    ⟨s(E (Sum.inl l), E (Sum.inr c.val)), (memE _ _).2 ⟨(mem c).1.1,(mem c).2,(mem c).1.2⟩⟩
  have inj : Function.Injective F := by
    rintro ⟨l,⟨c,hc⟩⟩ ⟨l',⟨c',hc'⟩⟩ h
    have h' := congrArg Subtype.val h
    simp [F, Sym2.eq_iff, E.injective.eq_iff] at h'
    obtain ⟨rfl,rfl⟩ := h'
    rfl
  have hh := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_sigma] at hh
  simp only [T, Fintype.card_coe] at hh
  exact hh.trans_lt hl

def score {A : Type*} [Ring A] (s : Finset C) (f : C → Bool) : A := ((pay s f false).card : A) + ((pay s f true).card : A) - 1
def sign {A : Type*} [One A] [Neg A] (b c : Bool) : A := if b = c then 1 else -1
@[simp] lemma score_one (x : C) (f : C → Bool) : score ({x} : Finset C) f = (0 : ℝ) := by cases h : f x <;> simp [score,pay,h]
lemma score_two [DecidableEq C] {x y : C} (hn : x ≠ y) (f : C → Bool) : (score {x,y} f : ℝ) = sign (f x) (f y) := by cases h : f x <;> cases h' : f y <;> norm_num [score,pay,sign,h,h',hn]
lemma sign_mul (a b c : Bool) : (sign a b : ℝ) * sign a c = sign b c := by cases a <;> cases b <;> cases c <;> norm_num [sign]
@[simp] lemma abs_sign (b c : Bool) : |(sign b c : ℝ)| = 1 := by unfold sign; split <;> norm_num
lemma capNat [Fintype I] (a b m : ℕ) (hm : 2*m ≤ a*b+2*a+2) (hc : Fintype.card I = a*b) (nb : I → Finset C) (f : I → C → Bool) (hp : ∀ q, ∑ l, (pay (nb l) (f l) q).card < m) : ∑ l, (score (nb l) (f l) : ℝ) ≤ 2*a := by
  have x := hp true
  have y := hp false
  have h : (∑ l, (pay (nb l) (f l) false).card) + (∑ l, (pay (nb l) (f l) true).card) ≤ a*b+2*a := by omega
  simp only [score, sum_sub_distrib, sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,hc,Nat.cast_mul]
  rw [sub_le_iff_le_add,add_comm (2*(a:ℝ))]; exact_mod_cast h

def rel (l : I × J) (c : I ⊕ (J × K)) := Sum.elim (fun i => i=l.1) (fun p => p.1=l.2) c
lemma gridtests [Fintype I] [Fintype J] [Fintype K] [DecidableEq K] (a b : ℕ)
    (ha : Fintype.card I = a) (hb : Fintype.card J = b)
    (col : (I × J) → I ⊕ (J × K) → Bool)
    (cap : ∀ (p : I ⊕ (J × K) → Prop) (nb : (I × J) → Finset (I ⊕ (J × K))),
      (∀ l c, c ∈ nb l ↔ rel l c ∧ p c) → ∑ l, (score (nb l) (col l) : ℝ) ≤ 2*a) :
    ∃ f : I → J → K → ℝ, (∀ i j k, |f i j k|=1) ∧
      (∀ k d, ∑ i, ∑ j, f i j k * f i j d ≤ 2*(a:ℝ) + (if d=k then (a:ℝ)*b else 0)) ∧
      ∀ x : J → K, ∑ i, max 0 (∑ j, f i j (x j)) ≤ 2*a := by
  classical
  let f (i : I) (j : J) (k : K) : ℝ := sign (col (i,j) (.inl i)) (col (i,j) (.inr (j,k)))
  refine ⟨f, fun i j k => abs_sign .., ?_, ?_⟩
  · intro k d
    by_cases h : d = k
    · subst d
      simp only [f,sign_mul]
      simp [sign,ha,hb]
    · let p : I ⊕ (J × K) → Prop := Sum.elim (fun _ => False) (fun z => z.2 = k ∨ z.2 = d)
      let nb (l : I × J) : Finset (I ⊕ (J × K)) := {.inr (l.2,k),.inr (l.2,d)}
      have H := cap p nb (by
        rintro ⟨i,j⟩ (v|⟨j',v⟩) <;> simp [p,nb,rel] <;> tauto)
      have he (l : I × J) : (score (nb l) (col l) : ℝ) = f l.1 l.2 k * f l.1 l.2 d := by
        simp [nb, score_two, Ne.symm h, f, sign_mul]
      simp only [he, Fintype.sum_prod_type] at H
      simpa [h] using H
  · intro x
    let s (i : I) : ℝ := ∑ j, f i j (x j)
    let p : I ⊕ (J × K) → Prop := Sum.elim (fun i => 0 ≤ s i) (fun z => z.2 = x z.1)
    let nb (l : I × J) : Finset (I ⊕ (J × K)) := if 0 ≤ s l.1 then {.inl l.1,.inr (l.2,x l.2)} else {.inr (l.2,x l.2)}
    have H := cap p nb (by
      rintro ⟨i,j⟩ (v|⟨j',v⟩) <;> by_cases hi : 0 ≤ s i <;> simp [nb,p,rel,hi] <;> grind)
    have he (l : I × J) : (score (nb l) (col l) : ℝ) = if 0 ≤ s l.1 then f l.1 l.2 (x l.2) else 0 := by
      by_cases hi : 0 ≤ s l.1 <;> simp [nb,hi,score_two,f]
    simp only [Fintype.sum_prod_type,he] at H
    convert H using 1
    apply sum_congr rfl; intro i _
    by_cases hi : 0 ≤ s i
    · rw [max_eq_right hi]; simp [hi] <;> rfl
    · rw [max_eq_left (le_of_not_ge hi)]; simp [hi]
end Grid

open Grid

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_330734.main) := by
  classical
  intro h
  obtain ⟨N, hN⟩ := exists_nat_gt (max 512 (64 * Real.exp 67072 / (Real.exp (-1536))^2))
  let w := 2*N
  let b := w*w
  let a := 2*b*b+1
  let I := Fin a
  let J := Fin b
  let V := (I × J) ⊕ (I ⊕ (J × J))
  have ha : Fintype.card I = a := by simp [I]
  have hb : Fintype.card J = b := by simp [J]
  let m := (a*b + a + b*b + 1)/2
  have hV : Fintype.card V = 2*m-1 := by
    simp only [V,Fintype.card_sum,Fintype.card_prod,ha,hb]
    dsimp [m,a,b,w]; ring_nf; omega
  have hm : 1 ≤ m := by dsimp [m,a]; omega
  let E : V ≃ Fin (2*m-1) := Fintype.equivFinOfCardEq hV
  let G := (bip (rel (K := J))).comap E.symm
  letI : DecidableRel G.Adj := Classical.decRel _
  obtain ⟨color,hc⟩ := h m hm G
  have hG (u v : V) : G.Adj (E u) (E v) ↔ (bip (rel (K := J))).Adj u v := by
    change (bip (rel (K := J))).Adj (E.symm (E u)) (E.symm (E v)) ↔ _
    rw [E.symm_apply_apply,E.symm_apply_apply]
  obtain ⟨col, hp⟩ := extract m _ (rel (K := J)) E G hG color hc
  have hcap : 2*m ≤ a*b+2*a+2 := by
    dsimp [m]; have hbb : b*b ≤ a := by dsimp [a]; nlinarith
    omega
  obtain ⟨f,hf,hpair,hrow⟩ := gridtests a b ha hb col (fun p nb hn => capNat a b m hcap (by simp [ha,hb]) nb col (hp p nb hn))
  have hW : 512 ≤ (w:ℝ) := by dsimp [w]; push_cast; linarith [(le_max_left _ _).trans hN.le]
  have hW' : 64*Real.exp 67072 < (w:ℝ)*(Real.exp (-1536))^2 := by
    rw [← div_lt_iff₀ (by positivity)]
    exact lt_of_lt_of_le (lt_of_le_of_lt (le_max_right ..) hN) (by dsimp [w]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) N])
  have hbW : (Fintype.card J : ℝ) = (w:ℝ)^2 := by rw [hb]; simp [b,pow_two]
  have hw : 0 < w := by exact_mod_cast (show 0 < (w:ℝ) by linarith)
  have : Nonempty J := Fintype.card_pos_iff.mp (by rw [hb]; exact Nat.mul_pos hw hw)
  have : Nonempty I := Fintype.card_pos_iff.mp (by rw [ha]; dsimp [a]; positivity)
  exact finish a b ha hb f hpair hrow (fun i => row (f i) (hf i) w hW hW' hbW)