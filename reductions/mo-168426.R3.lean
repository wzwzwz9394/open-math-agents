import OMAStatements.S_mo_168426

-- Credit: @micmor624
-- Related reflection split: https://github.com/lefttosolve2/open-math-agents/pull/209551

/-!
# Two discrete tests for the translation and cube walk

The reflection split in PR 209551 suggests treating magnitudes and signs
separately. Here both tests use a single bit per free reflection orbit.
In the sign test a value of zero is permitted only at a fixed point.
The finite coarea argument uses signed squares and all ordered pairs,
avoiding a choice of median. All the estimates on the cube edges are
one-sided, so no reindexing by the cube permutation is needed.
-/

namespace OMA.R_mo_168426_R3
open Finset

/-- Reflection-invariant cuts. -/
def H1 : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ (p : ℕ) [Fact p.Prime], p % 3 = 2 →
    ∀ u : ZMod p → ℝ, (∀ x, u (-x) = u x) → (∀ x, u x = 0 ∨ u x = 1) →
    (∑ x, ∑ y, |u x - u y|) ≤ (Fintype.card (ZMod p) : ℝ) * A *
      ∑ x, (|u (x+1) - u x| + |u (x^3) - u x|)

/-- Orient every two-element reflection orbit. -/
def H2 : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ (p : ℕ) [Fact p.Prime], p % 3 = 2 →
    ∀ s : ZMod p → ℝ, (∀ x, s (-x) = -s x) →
    (∀ x, -x ≠ x → s x = 1 ∨ s x = -1) →
    (∑ x, s x ^ 2) ≤ B * ∑ x, ((s (x+1) - s x)^2 + (s (x^3) - s x)^2)

variable {p : ℕ} [Fact p.Prime]

lemma coarea (K : ℝ)
    (cut : ∀ u : ZMod p → ℝ, (∀ x, u (-x) = u x) → (∀ x, u x = 0 ∨ u x = 1) →
    (∑ x, ∑ y, |u x - u y|) ≤ K * ∑ x, (|u (x+1) - u x| + |u (x^3) - u x|))
    (f : ZMod p → ℝ) (he : ∀ x, f (-x) = f x) (R : Finset ℝ) (hR : ∀ x, f x ∈ R) :
    (∑ x, ∑ y, |f x - f y|) ≤ K * ∑ x, (|f (x+1) - f x| + |f (x^3) - f x|) := by
  induction R using Finset.strongInductionOn generalizing f with
  | _ R ih =>
    obtain ⟨b,hb,hmax⟩ := R.exists_max_image id ⟨_,hR 0⟩
    by_cases hj : (R.erase b).Nonempty
    · obtain ⟨a,ha,hnext⟩ := (R.erase b).exists_max_image id hj
      have hab : a ≤ b := hmax a (mem_erase.mp ha).2
      let g := fun x => if f x = b then a else f x
      let u := fun x => if f x = b then (1:ℝ) else 0
      have gi (x) : g x ∈ R.erase b := by
        by_cases e : f x = b
        · simpa only [g, if_pos e] using ha
        · simpa only [g, if_neg e] using mem_erase.mpr ⟨e,hR x⟩
      have lower (x) (e : f x ≠ b) : f x ≤ a := hnext (f x) (mem_erase.mpr ⟨e,hR x⟩)
      have layer (x y) : |f x - f y| = |g x - g y| + (b-a) * |u x - u y| := by
        by_cases hx : f x = b <;> by_cases hy : f y = b
        · simp [u,g,hx,hy]
        · have hl := lower y hy
          simp only [u,g,if_pos hx,if_neg hy,hx,sub_zero,abs_one,mul_one,
            abs_of_nonneg (sub_nonneg.mpr (hl.trans hab)),abs_of_nonneg (sub_nonneg.mpr hl)]
          ring
        · have hl := lower x hx
          simp only [u,g,if_neg hx,if_pos hy,hy,zero_sub,abs_neg,abs_one,mul_one,
            abs_of_nonpos (sub_nonpos.mpr (hl.trans hab)),abs_of_nonpos (sub_nonpos.mpr hl)]
          ring
        · simp [u,g,hx,hy]
      have hG := ih (R.erase b) (erase_ssubset hb) g (fun x => by simp only [g,he]) gi
      have hU := cut u (fun x => by simp only [u,he]) (fun x => by unfold u; split <;> simp)
      simp only [layer, sum_add_distrib, ← mul_sum] at *
      linarith only [hG, mul_le_mul_of_nonneg_left hU (sub_nonneg.mpr hab)]
    · have h (x) : f x = b := by
        by_contra hn
        exact hj ⟨_,mem_erase.mpr ⟨hn,hR x⟩⟩
      simp [h]

lemma signedLower (a b : ℝ) : (a-b)^2 ≤ 2 * abs (a * |a| - b * |b|) := by
  have h := le_abs_self (a * |a| - b * |b|)
  have h' := neg_le_abs (a * |a| - b * |b|)
  rcases le_total 0 a with ha|ha <;> rcases le_total 0 b with hb|hb
  · rw [abs_of_nonneg ha,abs_of_nonneg hb] at *
    rcases le_total a b with hu|hu
    · nlinarith only [h',mul_nonneg ha (sub_nonneg.mpr hu)]
    · nlinarith only [h,mul_nonneg hb (sub_nonneg.mpr hu)]
  · rw [abs_of_nonneg ha,abs_of_nonpos hb] at *
    nlinarith only [h,sq_nonneg (a+b)]
  · rw [abs_of_nonpos ha,abs_of_nonneg hb] at *
    nlinarith only [h',sq_nonneg (a+b)]
  · rw [abs_of_nonpos ha,abs_of_nonpos hb] at *
    rcases le_total a b with hu|hu
    · nlinarith only [h',mul_nonpos_of_nonpos_of_nonneg hb (sub_nonneg.mpr hu)]
    · nlinarith only [h,mul_nonpos_of_nonpos_of_nonneg ha (sub_nonneg.mpr hu)]

lemma signedUpper (A : ℝ) (hA : 0 < A) (a b : ℝ) :
    4*A * abs (a * |a| - b * |b|) ≤ (4*A+16*A^2)*(a-b)^2 + b^2 := by
  have t : abs (a * |a| - b * |b|) ≤ |a-b| * (|a-b| + |b|) + |b| * |a-b| := by
    rw [show a * |a| - b * |b| = (a-b) * |a| + b * (|a| - |b|) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_abs]
    exact add_le_add (mul_le_mul_of_nonneg_left (by linarith only [abs_sub_abs_le_abs_sub a b])
      (abs_nonneg _)) (mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le a b) (abs_nonneg _))
  have z := sq_nonneg (4*A * |a-b| - |b|)
  have z' : (|a-b|)^2 = (a-b)^2 := sq_abs _
  have w : |b|^2 = b^2 := sq_abs _
  have zh := congrArg (fun x : ℝ => (4*A + 16*A^2)*x) z'
  linarith only [mul_le_mul_of_nonneg_left t (show 0 ≤ 4*A by positivity), z, zh, w]

set_option maxHeartbeats 800000 in
lemma evenGap (A : ℝ) (hA : 0 < A)
    (cut : ∀ u : ZMod p → ℝ, (∀ x, u (-x) = u x) → (∀ x, u x = 0 ∨ u x = 1) →
    (∑ x, ∑ y, |u x - u y|) ≤ (Fintype.card (ZMod p) : ℝ) * A *
      ∑ x, (|u (x+1) - u x| + |u (x^3) - u x|))
    (f : ZMod p → ℝ) (he : ∀ x, f (-x) = f x) (hf : ∑ x, f x = 0) :
    (∑ x, f x ^ 2) ≤ (2*A+8*A^2) * ∑ x, ((f (x+1) - f x)^2 + (f (x^3) - f x)^2) := by
  let q := fun x => f x * |f x|
  let n := (Fintype.card (ZMod p) : ℝ)
  have hn : 0 < n := by unfold n; positivity
  have hq := coarea (n*A) cut q (fun x => by simp [q,he]) (univ.image q)
    (fun x => mem_image.mpr ⟨x,mem_univ x,rfl⟩)
  have hl : n * (∑ x, f x ^ 2) ≤ ∑ x, ∑ y, |q x - q y| := by
    have h1 := sum_le_sum (s := univ) fun x _ =>
      sum_le_sum (s := univ) fun y _ => signedLower (f x) (f y)
    have e (x y : ZMod p) : (f x - f y)^2 = (f x)^2 + (f y)^2 - (2*f x)*f y := by ring
    simp only [e, sum_sub_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
      ← mul_sum, hf, mul_zero,sub_zero] at h1
    simp only [n, q]
    linarith only [h1]
  have h2 := le_of_mul_le_mul_left ((hl.trans hq).trans_eq (mul_assoc _ _ _)) hn
  have hu := sum_le_sum (s := univ) fun x _ =>
    add_le_add (signedUpper A hA (f (x+1)) (f x)) (signedUpper A hA (f (x^3)) (f x))
  simp only [q,sum_add_distrib, ← mul_sum] at h2 hu ⊢
  linarith only [hu,h2]

lemma orient (g : ZMod p → ℝ) (go : ∀ x, g (-x) = - g x) :
    ∃ s : ZMod p → ℝ, (∀ x, s (-x) = -s x) ∧
      (∀ x, -x ≠ x → s x = 1 ∨ s x = -1) ∧
      ∀ x m, (g x - m * s x)^2 ≤ (|g x| - m)^2 := by
  let s := fun x => if 0 < g x then (1:ℝ) else if g x < 0 then -1
      else if x.val < (-x).val then 1 else if (-x).val < x.val then -1 else 0
  refine ⟨s,?_,?_,?_⟩
  · intro x
    rcases lt_trichotomy 0 (g x) with h|h|h
    · simp [s,go,h,not_lt.mpr h.le]
    · rw [eq_comm] at h
      simp only [s,go,h,neg_zero,lt_self_iff_false,if_false, neg_neg]
      rcases lt_trichotomy x.val (-x).val with h'|h'|h'
      · simp [h',not_lt.mpr h'.le]
      · simp [h']
      · simp [h',not_lt.mpr h'.le]
    · simp [s,go,h,not_lt.mpr h.le]
  · intro x hx
    have ne : (-x).val ≠ x.val := fun e => hx (ZMod.val_injective p e)
    rcases lt_trichotomy 0 (g x) with h|h|h
    · exact .inl (by simp [s,h])
    · rw [eq_comm] at h
      rcases lt_or_gt_of_ne ne with t|t <;> simp [s,h,t,not_lt.mpr t.le]
    · exact .inr (by simp [s,h,not_lt.mpr h.le])
  · intro x m
    rcases lt_trichotomy 0 (g x) with h|h|h
    · simp [s,h,abs_of_pos h]
    · rw [eq_comm] at h
      simp only [s,h,lt_self_iff_false,if_false,abs_zero,zero_sub]
      split <;> simp
      split <;> simp [sq_nonneg]
    · simp [s,h,not_lt.mpr h.le,abs_of_neg h]
      nlinarith

lemma edge (a b s t m : ℝ) (ha : (a - m*s)^2 ≤ (|a|-m)^2)
    (hb : (b - m*t)^2 ≤ (|b|-m)^2) :
    m^2 * (s-t)^2 ≤ 9 * (a-b)^2 + 9 * (|b|-m)^2 := by
  have c : (|a|-m)^2 ≤ 2*(a-b)^2 + 2*(|b|-m)^2 := by
    nlinarith only [sq_le_sq.mpr (abs_abs_sub_abs_le a b),sq_nonneg (|a| - 2 * |b|+m)]
  have h (u v w : ℝ) : (u+v+w)^2 ≤ 3*u^2 + 3*v^2 + 3*w^2 := by
    nlinarith only [sq_nonneg (u-v),sq_nonneg (u-w),sq_nonneg (v-w)]
  linarith only [ha,hb,c,h (a-b) (m*s-a) (b-m*t)]

lemma oddGap (D B : ℝ) (hD : 0 < D) (hB : 0 < B)
    (ev : ∀ v : ZMod p → ℝ, (∀ x, v (-x) = v x) → (∑ x, v x) = 0 →
      (∑ x, v x ^ 2) ≤ D * ∑ x, ((v (x+1)-v x)^2 + (v (x^3)-v x)^2))
    (test : ∀ s : ZMod p → ℝ, (∀ x, s (-x) = -s x) →
      (∀ x, -x ≠ x → s x = 1 ∨ s x = -1) →
      (∑ x, s x ^ 2) ≤ B * ∑ x, ((s (x+1) - s x)^2 + (s (x^3) - s x)^2))
    (g : ZMod p → ℝ) (ho : ∀ x, g (-x) = -g x) :
    (∑ x, g x ^ 2) ≤ (2*D + 18*B + 36*B*D) *
      ∑ x, ((g (x+1)-g x)^2 + (g (x^3)-g x)^2) := by
  obtain ⟨s,so,st,hs⟩ := orient g ho
  let n := (Fintype.card (ZMod p) : ℝ)
  let m := (∑ x, |g x|) / n
  have hm : n*m = ∑ x, |g x| := mul_div_cancel₀ _ (show n ≠ 0 by unfold n; positivity)
  have centered : (∑ x, (|g x|-m)) = 0 := by
    rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul, ← hm]
    exact sub_self _
  have hv : (∑ x, (|g x|-m)^2) ≤ D * ∑ x, ((g (x+1)-g x)^2 + (g (x^3)-g x)^2) := by
    apply (ev (fun x => |g x|-m) (fun x => by rw [ho,abs_neg]) centered).trans
    apply mul_le_mul_of_nonneg_left _ hD.le
    apply sum_le_sum
    intro x _
    simp only [sub_sub_sub_cancel_right]
    exact add_le_add (sq_le_sq.mpr (abs_abs_sub_abs_le _ _))
      (sq_le_sq.mpr (abs_abs_sub_abs_le _ _))
  have he := sum_le_sum (s := univ) fun x _ =>
    add_le_add (edge _ _ _ _ _ (hs (x+1) m) (hs x m)) (edge _ _ _ _ _ (hs (x^3) m) (hs x m))
  have hr := sum_le_sum (s := univ) (f := fun x => g x ^ 2)
    (g := fun x => 2*(|g x|-m)^2 + 2*(m^2*s x^2)) (fun x _ => by
      nlinarith only [hs x m, sq_nonneg (g x - 2*m*s x)])
  have hu := mul_le_mul_of_nonneg_left (test s so st) (sq_nonneg m)
  have hw := mul_le_mul_of_nonneg_left he hB.le
  have hz := mul_le_mul_of_nonneg_left hv hB.le
  simp only [sum_add_distrib, ← mul_sum] at hu hr hw hv hz ⊢
  linarith only [hu,hr,hw,hv,hz]

lemma reflection (f : ZMod p → ℝ) :
    (∑ x, ((f (-(x+1)) - f (-x))^2 + (f (-(x^3)) - f (-x))^2)) =
    (∑ x, ((f (x+1) - f x)^2 + (f (x^3) - f x)^2)) := by
  rw [sum_add_distrib,sum_add_distrib]
  apply congrArg₂ (· + ·)
  · let e := Equiv.subLeft (-1 : ZMod p)
    rw [← e.sum_comp (fun x => (f (x+1)-f x)^2)]
    apply sum_congr rfl
    intro x _
    change _ = (f (-1-x+1)-f (-1-x))^2
    rw [show (-1:ZMod p)-x+1 = -x by ring, show (-1:ZMod p)-x = -(x+1) by ring]
    ring
  · rw [← Equiv.sum_comp (Equiv.neg (ZMod p)) (fun x => (f (x^3)-f x)^2)]
    apply sum_congr rfl
    intro x _
    change _ = (f ((-x)^3)-f (-x))^2
    rw [show (-x)^3 = -(x^3) by ring]

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → type_of% @OMA.S_mo_168426.main := by
  rintro ⟨A,hA,cuts⟩ ⟨B,hB,signs⟩
  let D := 2*A+8*A^2
  let L := 2*D + 18*B + 36*B*D
  have hD : 0 < D := by unfold D; positivity
  have hL : 0 < L := by unfold L; positivity
  refine ⟨2*(D+L),by positivity,?_⟩
  intro p inst hp f hf
  let e := fun x => f x + f (-x)
  let g := fun x => f x - f (-x)
  let E := fun u : ZMod p → ℝ => ∑ x, ((u (x+1)-u x)^2 + (u (x^3)-u x)^2)
  have nn (u) : 0 ≤ E u := sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have ev := fun v ve vz => evenGap A hA (cuts p hp) v ve vz
  have he : (∑ x, e x^2) ≤ D * E e := by
    apply ev e (fun x => by simp [e,add_comm])
    have r : (∑ x, f (-x)) = ∑ x, f x := Equiv.sum_comp (Equiv.neg (ZMod p)) f
    simp only [e,sum_add_distrib,r,hf,add_zero]
  have hg : (∑ x, g x^2) ≤ L * E g :=
    oddGap D B hD hB ev (signs p hp) g (fun x => by simp [g])
  have hM : 2 * ∑ x, f x ^ 2 ≤ (∑ x, e x ^ 2) + ∑ x, g x ^ 2 := by
    rw [mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro x _
    simp only [e,g]
    nlinarith only [sq_nonneg (f (-x))]
  have hE : E e + E g = 4 * E f := by
    have hr := reflection f
    change _ = E f at hr
    calc
      _ = 2 * E f + 2 * ∑ x, ((f (-(x+1)) - f (-x))^2 + (f (-(x^3)) - f (-x))^2) := by
        simp only [E,e,g,mul_sum,← sum_add_distrib]
        apply sum_congr rfl
        intro x _
        ring
      _ = _ := by rw [hr]; ring
  change _ ≤ 2*(D+L) * E f
  linarith only [hM,he,hg,mul_nonneg hD.le (nn g),mul_nonneg hL.le (nn e),
    congrArg (fun a : ℝ => (D+L)*a) hE]


/-- Each test is necessary. Thus failure of either discrete test is a genuine
obstruction and a counterexample family to the original spectral estimate. -/
lemma necessary : (type_of% @OMA.S_mo_168426.main) → H1 ∧ H2 := by
  rintro ⟨C,hC,h⟩
  constructor
  · refine ⟨2*C,by positivity,?_⟩
    intro p inst hp u _ bit
    let n := (Fintype.card (ZMod p) : ℝ)
    let m := (∑ x, u x) / n
    let v := fun x => u x - m
    have hm : n*m = ∑ x, u x := mul_div_cancel₀ _ (show n ≠ 0 by unfold n; positivity)
    have hv : (∑ x, v x) = 0 := by
      simp only [v,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
      exact sub_eq_zero.mpr hm.symm
    have bin (x y) : |u x - u y| = (v x - v y)^2 := by
      simp only [v,sub_sub_sub_cancel_right]
      rcases bit x with h₁|h₁ <;> rcases bit y with h₂|h₂ <;> simp [h₁,h₂]
    have expand (x y : ZMod p) : (v x - v y)^2 = v x ^ 2 + v y ^ 2 - (2*v x)*v y := by ring
    have pair : (∑ x, ∑ y, |u x - u y|) = 2*n * ∑ x, v x^2 := by
      simp only [bin,expand,sum_sub_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
        ← mul_sum,hv,mul_zero,sub_zero,n]
      ring
    rw [pair]
    simp only [bin]
    exact (mul_le_mul_of_nonneg_left (h p hp v hv) (show 0 ≤ 2*n by unfold n; positivity)).trans_eq
      (by unfold n; ring)
  · refine ⟨C,hC,?_⟩
    intro p inst hp s odd _
    apply h p hp s
    have r : (∑ x, s (-x)) = ∑ x, s x := Equiv.sum_comp (Equiv.neg (ZMod p)) s
    simp only [odd,sum_neg_distrib] at r
    linarith only [r]

end OMA.R_mo_168426_R3
