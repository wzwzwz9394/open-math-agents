import OMAReductions.R_wpc_entropy_influence_conjecture_R1

-- Reduction wpc-entropy-influence-conjecture.R1.H2.R3 of step wpc-entropy-influence-conjecture.R1.H2
-- Credit: @ktalreja01
/- The conditional entropy is measured in nats until the final change of base.
   H1 concerns the high information tail. A separate proof uses a Boolean
   derivative recursion and an exponential moment.
   H2 concerns only large multiplicities with a strict squared-magnitude
   drop on some nonzero superset. We pay for labelling a pair of degree
   and squared magnitude by the log of the number of pairs. This overhead
   disappears on taking independent copies of a fixed Boolean function.
   The finite-difference and determinant proofs below are adapted from
   ihor-sokoliuk's R1.H2.R2, with a fresh namespace. The older argument
   credits Potapov, arXiv:2609.21563, for the incidence matrix idea.
   The independent-copy identities adapt our earlier block calculations.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/wpc-entropy-influence-conjecture.R1.H2.R2.lean (via LTS Wiki)
open OMA.S_wpc_entropy_influence_conjecture Finset
namespace FEITailDet

variable {n : ℕ}

lemma sign_sq (a : Bool) : sgn a * sgn a = 1 := by cases a <;> norm_num [sgn]

lemma inversion (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) :
    (∑ T : Finset (Fin n), fourier f T * ∏ i ∈ T, sgn (x i)) = sgn (f x) := by
  simp only [OMA.S_wpc_entropy_influence_conjecture.fourier,mul_assoc,sum_mul,← mul_sum]
  rw [sum_comm]
  have horth (y : Fin n → Bool) :
      (∑ T : Finset (Fin n), (∏ i ∈ T, sgn (y i)) * ∏ i ∈ T, sgn (x i)) =
      if y = x then (2:ℝ)^n else 0 := by
    simp only [← prod_mul_distrib]
    rw [← powerset_univ (α:=Fin n),← prod_one_add]
    split
    · rename_i h
      subst y
      simp [sign_sq,show (1:ℝ)+1 = 2 by norm_num]
    · rename_i h
      obtain ⟨j,hj⟩ := Function.ne_iff.mp h
      refine prod_eq_zero (mem_univ j) ?_
      cases he : y j <;> cases he' : x j <;> simp_all [sgn]
  simp only [← mul_sum,horth]
  simp [mul_ite]
  field_simp

lemma parseval (f : (Fin n → Bool) → Bool) :
    ∑ T : Finset (Fin n), fourier f T ^ 2 = 1 := by
  calc
    _ = ∑ T : Finset (Fin n), (1 / (2:ℝ)^n) * ∑ x : Fin n → Bool,
          sgn (f x) * (fourier f T * ∏ i ∈ T, sgn (x i)) := by
      refine sum_congr rfl fun T _ => ?_
      rw [pow_two]
      conv_lhs => lhs; unfold OMA.S_wpc_entropy_influence_conjecture.fourier
      rw [mul_assoc,sum_mul]
      congr 1
      exact sum_congr rfl fun x _ => by ring
    _ = _ := by
      rw [← mul_sum,sum_comm]
      simp only [← mul_sum,inversion,sign_sq]
      simp
      
lemma flip (i : Fin n) (x : Fin n → Bool) (T : Finset (Fin n)) :
    (∏ j ∈ T, sgn (Function.update x i (!x i) j)) =
      if i ∈ T then -(∏ j ∈ T, sgn (x j)) else ∏ j ∈ T, sgn (x j) := by
  split
  · rename_i hi
    rw [← mul_prod_erase _ _ hi,← mul_prod_erase T (fun j => sgn (x j)) hi]
    have hs : sgn (!x i) = -sgn (x i) := by cases x i <;> norm_num [sgn]
    rw [Function.update_self,hs,neg_mul]
    congr 2
    exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  · rename_i hi
    exact prod_congr rfl fun j hj => by
      rw [Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)]

lemma face_integer (f : (Fin n → Bool) → Bool) (S : Finset (Fin n)) (x : Fin n → Bool) :
    ∃ z : ℤ, (∑ T : Finset (Fin n), if S ⊆ T then
      (2:ℝ)^S.card * fourier f T * (∏ j ∈ T, sgn (x j)) else 0) = z := by
  induction S using Finset.induction_on generalizing x with
  | empty =>
    simp only [empty_subset,if_true,card_empty,pow_zero,one_mul,inversion]
    cases h : f x
    · exact ⟨1,by simp [sgn]⟩
    · exact ⟨-1,by simp [sgn]⟩
  | @insert i S hi ih =>
    obtain ⟨a,ha⟩ := ih x
    obtain ⟨b,hb⟩ := ih (Function.update x i (!x i))
    refine ⟨a-b,?_⟩
    rw [Int.cast_sub,← ha,← hb,← sum_sub_distrib]
    refine sum_congr rfl fun T _ => ?_
    rw [flip,card_insert_of_notMem hi,pow_succ]
    by_cases hs : S ⊆ T <;> by_cases hm : i ∈ T <;> simp [insert_subset_iff,hs,hm]
    ring

/-- A support subfamily need only contain the nonzero supersets of its members. -/
lemma determinant {f : (Fin n → Bool) → Bool} (A : Finset (Finset (Fin n)))
    (hne : ∀ S ∈ A, fourier f S ≠ 0)
    (hup : ∀ S ∈ A, ∀ T, S ⊆ T → fourier f T ≠ 0 → T ∈ A) :
    1 ≤ |(∏ S ∈ A, (2:ℝ)^S.card) * (∏ S ∈ A, fourier f S) * (∏ S ∈ A, (2:ℝ)^S.card)| := by
  classical
  let Z : Matrix A A ℝ := Matrix.of fun i j =>
    if i.val ⊆ j.val then (2:ℝ)^i.val.card else 0
  let M := Z * Matrix.diagonal (fun i : A => fourier f i.val) * Z.transpose
  have hdet : Z.det = ∏ S ∈ A, (2:ℝ)^S.card := by
    rw [Matrix.det_apply,sum_eq_single (1 : Equiv.Perm A)]
    · rw [← prod_attach A (fun S => (2:ℝ)^S.card)]
      simp [Z]
    · intro σ _ hσ
      have he : ∃ i : A, ¬ (σ i).val ⊆ i.val := by
        by_contra! hh
        obtain ⟨i,hi⟩ := Function.ne_iff.mp (show (σ : A → A) ≠ id from fun e =>
          hσ (Equiv.ext (congrFun e)))
        have hlt : (∑ j : A, (σ j).val.card) < ∑ j : A, j.val.card :=
          sum_lt_sum (fun j _ => card_le_card (hh j))
            ⟨i,mem_univ i,card_lt_card ⟨hh i,fun eq =>
              hi (Subtype.ext (Subset.antisymm (hh i) eq))⟩⟩
        exact hlt.ne (Equiv.sum_comp σ (fun j : A => j.val.card))
      obtain ⟨i,hi⟩ := he
      have hzero : (∏ j : A, Z (σ j) j) = 0 :=
        prod_eq_zero (mem_univ i) (by simp only [Z,Matrix.of_apply,if_neg hi])
      rw [hzero,smul_zero]
    · simp
  have entries (i j : A) : ∃ z : ℤ, M i j = z := by
    let U := i.val ∪ j.val
    have hU : U.card ≤ i.val.card+j.val.card := card_union_le _ _
    obtain ⟨z,hz⟩ := face_integer f U (fun _ => false)
    simp only [sgn, Bool.false_eq_true, ↓reduceIte, prod_const_one,mul_one] at hz
    refine ⟨2^(i.val.card+j.val.card-U.card)*z,?_⟩
    rw [Int.cast_mul,Int.cast_pow,Int.cast_ofNat,← hz]
    change (Z * Matrix.diagonal (fun i : A => fourier f i.val) * Z.transpose) i j = _
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal,Matrix.transpose_apply]
    let g := fun T : Finset (Fin n) =>
      if U ⊆ T then (2:ℝ)^U.card * fourier f T else 0
    have hsum : ∑ T : Finset (Fin n), g T = ∑ T ∈ A, g T := by
      symm
      apply sum_subset (subset_univ _)
      intro T _ hT
      by_cases ht : U ⊆ T
      · have h0 : fourier f T = 0 := by
          by_contra h
          exact hT (hup _ i.property T (Subset.trans subset_union_left ht) h)
        simp [g,h0]
      · simp [g,ht]
    rw [hsum,mul_sum,← sum_attach A]
    apply sum_congr rfl
    intro t _
    have hpow : (2:ℝ)^(i.val.card+j.val.card-U.card) * 2^U.card =
        2^i.val.card * 2^j.val.card := by rw [← pow_add,Nat.sub_add_cancel hU,pow_add]
    by_cases ha : i.val ⊆ t.val <;> by_cases hb : j.val ⊆ t.val <;>
      simp only [Z,Matrix.of_apply,g,U,union_subset_iff,ha,hb,if_true,if_false,
        and_self,false_and,and_false,zero_mul,mul_zero]
    linear_combination -fourier f t.val * hpow
  choose z hz using entries
  let D : Matrix A A ℤ := Matrix.of z
  have hM : M = (Int.castRingHom ℝ).mapMatrix D := by
    ext i j
    exact hz i j
  have hd : M.det = (D.det : ℝ) := by rw [hM,← RingHom.map_det]; rfl
  have hd' : M.det = (∏ S ∈ A, (2:ℝ)^S.card) * (∏ S ∈ A, fourier f S) *
      (∏ S ∈ A, (2:ℝ)^S.card) := by
    dsimp only [M]
    rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,Matrix.det_diagonal,hdet,
      ← prod_attach A (fun S => fourier f S)]
    rfl
  have hne' : D.det ≠ 0 := by
    intro h
    have hp : (∏ S ∈ A, (2:ℝ)^S.card) ≠ 0 := by positivity
    rw [h,Int.cast_zero,hd'] at hd
    exact mul_ne_zero (mul_ne_zero hp (prod_ne_zero_iff.mpr hne)) hp hd
  rw [← hd',hd]
  exact_mod_cast Int.one_le_abs hne'

theorem support_entropy {f : (Fin n → Bool) → Bool} (A : Finset (Finset (Fin n)))
    (hne : ∀ S ∈ A, fourier f S ≠ 0)
    (hup : ∀ S ∈ A, ∀ T, S ⊆ T → fourier f T ≠ 0 → T ∈ A) :
    (∑ S ∈ A, Real.logb 2 (1 / fourier f S ^ 2)) ≤
      4 * ∑ S ∈ A, (S.card : ℝ) := by
  have hz : ∀ S ∈ A, (2:ℝ)^S.card ≠ 0 := by intros; positivity
  have hp := prod_ne_zero_iff.mpr hz
  have hq := prod_ne_zero_iff.mpr hne
  have h := Real.logb_nonneg (by norm_num : (1:ℝ)<2) (determinant A hne hup)
  have hb : Real.logb 2 2 = 1 :=
    div_self (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'
  rw [Real.logb_abs,Real.logb_mul (mul_ne_zero hp hq) hp,Real.logb_mul hp hq,
    Real.logb_prod _ _ hz,Real.logb_prod _ _ hne] at h
  simp only [Real.logb_pow,hb,mul_one] at h
  simp only [one_div,Real.logb_inv,Real.logb_pow,Nat.cast_ofNat,sum_neg_distrib,← mul_sum]
  linarith

/-- Finite layer-cake argument. Superlevel sets of w inside the support
are upward closed, so the determinant estimate applies to every layer. -/
theorem monotone_weight {f : (Fin n → Bool) → Bool} (A : Finset (Finset (Fin n)))
    (hne : ∀ S ∈ A, fourier f S ≠ 0)
    (hup : ∀ S ∈ A, ∀ T, S ⊆ T → fourier f T ≠ 0 → T ∈ A)
    (w : Finset (Fin n) → ℝ) (hw : ∀ S ∈ A, 0 ≤ w S)
    (hm : ∀ S ∈ A, ∀ T ∈ A, S ⊆ T → w S ≤ w T) :
    (∑ S ∈ A, w S * Real.logb 2 (1 / fourier f S ^ 2)) ≤
      4 * ∑ S ∈ A, w S * S.card := by
  classical
  induction A using Finset.strongInductionOn generalizing w with
  | _ A ih =>
    by_cases h : A.Nonempty
    · obtain ⟨s,hs,hmin⟩ := exists_min_image A w h
      let B := A.filter fun T => w s < w T
      have hsub : B ⊆ A := filter_subset _ _
      have hlt : B ⊂ A := (ssubset_iff_of_subset hsub).mpr
        ⟨s,hs,fun h => (lt_irrefl _) (mem_filter.mp h).2⟩
      have hb : ∀ S ∈ B, ∀ T, S ⊆ T → fourier f T ≠ 0 → T ∈ B := by
        intro S hS T hST hT
        have ht := hup S (hsub hS) T hST hT
        exact mem_filter.mpr ⟨ht,lt_of_lt_of_le (mem_filter.mp hS).2 (hm S (hsub hS) T ht hST)⟩
      have hr := ih B hlt (fun S hS => hne S (hsub hS)) hb (fun S => w S - w s)
        (fun S hS => sub_nonneg.mpr (hmin S (hsub hS)))
        (fun S hS T hT he => sub_le_sub (hm S (hsub hS) T (hsub hT) he) le_rfl)
      have hsum (g : Finset (Fin n) → ℝ) :
          (∑ S ∈ B, (w S - w s)*g S) =
            (∑ S ∈ A, w S*g S) - w s * ∑ S ∈ A, g S := by
        rw [mul_sum,← sum_sub_distrib]
        simp only [← sub_mul]
        apply sum_subset hsub
        intro i hi hn
        have he : w i = w s := le_antisymm
          (le_of_not_gt fun hl => hn (mem_filter.mpr ⟨hi,hl⟩)) (hmin i hi)
        rw [he,sub_self,zero_mul]
      rw [hsum (fun S => Real.logb 2 (1 / fourier f S ^ 2)),hsum (fun S => (S.card:ℝ))] at hr
      linarith [mul_le_mul_of_nonneg_left (support_entropy A hne hup) (hw s hs)]
    · rw [not_nonempty_iff_eq_empty.mp h]
      simp

/-- Largest increasing minorant on the nonzero spectrum. -/
lemma minorant (f : (Fin n → Bool) → Bool) :
    ∃ w : Finset (Fin n) → ℝ,
      (∀ S, 0 ≤ w S ∧ w S ≤ fourier f S ^ 2) ∧
      (∀ S T, S ⊆ T → fourier f T ≠ 0 → w S ≤ w T) ∧
      (∀ S, fourier f S ≠ 0 →
        ∃ T, S ⊆ T ∧ fourier f T ≠ 0 ∧ w S = fourier f T ^ 2) := by
  classical
  have choose_w (S : Finset (Fin n)) : ∃ x : ℝ, 0 ≤ x ∧ x ≤ fourier f S ^ 2 ∧
      (∀ T, S ⊆ T → fourier f T ≠ 0 → x ≤ fourier f T ^ 2) ∧
      (fourier f S ≠ 0 → ∃ T, S ⊆ T ∧ fourier f T ≠ 0 ∧ x = fourier f T ^ 2) := by
    by_cases hs : fourier f S = 0
    · exact ⟨0,le_rfl,sq_nonneg _,fun _ _ _ => sq_nonneg _,fun h => (h hs).elim⟩
    let A := univ.filter fun T => S ⊆ T ∧ fourier f T ≠ 0
    have hS : S ∈ A := mem_filter.mpr ⟨mem_univ _,Subset.rfl,hs⟩
    obtain ⟨T,hT,ht⟩ := exists_min_image A (fun U => fourier f U ^ 2) ⟨S,hS⟩
    exact ⟨_,sq_nonneg _,ht S hS,fun U h hU => ht U (mem_filter.mpr ⟨mem_univ _,h,hU⟩),
      fun _ => ⟨T,(mem_filter.mp hT).2.1,(mem_filter.mp hT).2.2,rfl⟩⟩
  choose w hw using choose_w
  refine ⟨w,fun S => ⟨(hw S).1,(hw S).2.1⟩,?_,fun S => (hw S).2.2.2⟩
  intro S T h hT
  obtain ⟨U,htu,hu,he⟩ := (hw T).2.2.2 hT
  rw [he]
  exact (hw S).2.2.1 U (Subset.trans h htu) hu

/-- Weighted bound for any subfamily whose coefficients do not decrease
by more than a factor K in squared magnitude along nonzero supersets. -/
theorem stable_bound (f : (Fin n → Bool) → Bool) (A : Finset (Finset (Fin n)))
    {K : ℝ} (hk : 0 ≤ K)
    (hA : ∀ S ∈ A, ∀ T, S ⊆ T → fourier f T ≠ 0 → fourier f S ^ 2 ≤ K * fourier f T ^ 2) :
    (∑ S ∈ A, fourier f S ^ 2 * Real.logb 2 (1 / fourier f S ^ 2)) ≤
      K * 4 * totalInfluence f := by
  classical
  obtain ⟨w,hb,hm,he⟩ := minorant f
  let B := univ.filter fun T => fourier f T ≠ 0
  have hne : ∀ S ∈ B, fourier f S ≠ 0 := fun _ h => (mem_filter.mp h).2
  have hu : ∀ S ∈ B, ∀ T, S ⊆ T → fourier f T ≠ 0 → T ∈ B :=
    fun _ _ _ _ h => mem_filter.mpr ⟨mem_univ _,h⟩
  have hl := monotone_weight B hne hu w (fun S _ => (hb S).1)
    (fun S _ T hT h => hm S T h (hne T hT))
  have hlog (S : Finset (Fin n)) (hs : fourier f S ≠ 0) :
      0 ≤ Real.logb 2 (1 / fourier f S ^ 2) := by
    have h1 : fourier f S ^ 2 ≤ 1 := by
      rw [← parseval f]
      exact single_le_sum (f:=fun T => fourier f T ^ 2) (fun _ _ => sq_nonneg _) (mem_univ _)
    exact Real.logb_nonneg (by norm_num)
      ((le_div_iff₀ (sq_pos_of_ne_zero hs)).mpr (by simpa using h1))
  have hi : (∑ S ∈ B, w S * (S.card:ℝ)) ≤ totalInfluence f := by
    unfold totalInfluence
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ B) (by intros; positivity))
    exact sum_le_sum fun S _ => by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (hb S).2 (by positivity)
  calc
    _ = ∑ S ∈ B, if S ∈ A then fourier f S ^ 2 * Real.logb 2 (1 / fourier f S ^ 2)
        else 0 := by
      dsimp only [B]
      have heq : A = univ.filter (fun S => S ∈ A) := by ext; simp
      conv_lhs => rw [heq,sum_filter]
      rw [sum_filter]
      refine sum_congr rfl fun S _ => ?_
      by_cases h : fourier f S = 0 <;> simp [h]
    _ ≤ K * ∑ S ∈ B, w S * Real.logb 2 (1 / fourier f S ^ 2) := by
      rw [mul_sum]
      refine sum_le_sum fun S hS => ?_
      split
      · rename_i h
        obtain ⟨T,hst,ht,eq⟩ := he S (hne S hS)
        rw [← mul_assoc,eq]
        exact mul_le_mul_of_nonneg_right (hA S h T hst ht) (hlog S (hne S hS))
      · exact mul_nonneg hk (mul_nonneg (hb S).1 (hlog S (hne S hS)))
    _ ≤ K * 4 * totalInfluence f := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hl.trans (mul_le_mul_of_nonneg_left hi (by norm_num))) hk

end FEITailDet

open scoped Classical

namespace FEITypes

/- Independent copies, identified with a Boolean function on a single cube. -/
lemma blocks {n : ℕ} (f : (Fin n → Bool) → Bool) (r : ℕ) :
    ∃ (g : (Fin (r*n) → Bool) → Bool)
      (E : (Fin r → Finset (Fin n)) ≃ Finset (Fin (r*n))),
      (∀ S, (E S).card = ∑ a, (S a).card) ∧
      (∀ S, fourier g (E S) ^ 2 = ∏ a, fourier f (S a) ^ 2) := by
  let V : (Fin r → Fin n → Bool) ≃ (Fin (r*n) → Bool) :=
    { toFun := fun x j => x (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2
      invFun := fun z a j => z (finProdFinEquiv (a,j))
      left_inv := by intro x; funext a j; simp
      right_inv := by intro z; funext j; exact congrArg z (finProdFinEquiv.apply_symm_apply j) }
  let cells := fun S : Fin r → Finset (Fin n) =>
    univ.filter (fun p : Fin r × Fin n => p.2 ∈ S p.1)
  let E : (Fin r → Finset (Fin n)) ≃ Finset (Fin (r*n)) :=
    { toFun := fun S => (cells S).map finProdFinEquiv.toEmbedding
      invFun := fun T a => univ.filter (fun j => finProdFinEquiv (a,j) ∈ T)
      left_inv := by intro S; funext a; ext j; simp [cells]
      right_inv := by
        intro T
        ext j
        simp only [mem_map_equiv,cells,mem_filter,mem_univ,true_and,Prod.mk.eta,Equiv.apply_symm_apply] }
  let g := fun y => decide ((∏ a, sgn (f (V.symm y a))) = -1)
  refine ⟨g,E,fun S => ?_,fun S => ?_⟩
  · change ((cells S).map finProdFinEquiv.toEmbedding).card = _
    rw [card_map,card_eq_sum_ones,sum_finset_product (cells S) univ S (by intro j; simp [cells])]
    simp
  have hg (x : Fin r → Fin n → Bool) : sgn (g (V x)) = ∏ a, sgn (f (x a)) := by
    have hs : (∏ a, sgn (f (x a)))^2 = 1 := by
      rw [← prod_pow]
      simp [pow_two,FEITailDet.sign_sq]
    simp at hs
    simp only [g,Equiv.symm_apply_apply]
    rcases hs with h|h <;> rw [h] <;> norm_num [sgn]
  rw [prod_pow]
  congr 1
  unfold OMA.S_wpc_entropy_influence_conjecture.fourier
  simp_rw [mul_sum]
  rw [← Equiv.sum_comp V,Fintype.prod_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [hg]
  change (1 / (2:ℝ)^(r*n)) * ((∏ a, sgn (f (x a))) *
    ∏ i ∈ (cells S).map finProdFinEquiv.toEmbedding, sgn (V x i)) = _
  rw [prod_map,prod_finset_product (cells S) univ S (by intro j; simp [cells])]
  have hv (a : Fin r) (j : Fin n) : V x (finProdFinEquiv.toEmbedding (a,j)) = x a j := by
    change x (finProdFinEquiv.symm (finProdFinEquiv (a,j))).1
      (finProdFinEquiv.symm (finProdFinEquiv (a,j))).2 = _
    rw [Equiv.symm_apply_apply]
  simp only [hv,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
    one_div,inv_pow,← pow_mul,Nat.mul_comm n r]

lemma productSum {α : Type} [Fintype α] (p : α → ℝ) (hp : ∑ x, p x = 1)
    (r : ℕ) (g : α → ℝ) :
    (∑ S : Fin r → α, (∏ a, p (S a)) * ∑ a, g (S a)) =
    (r:ℝ) * ∑ x, p x * g x := by
  have stat (a : Fin r) :
      ∑ S : Fin r → α, (∏ b, p (S b)) * g (S a) = ∑ x, p x * g x := by
    let u (b : Fin r) (x : α) := p x * (if b = a then g x else 1)
    have hu (b : Fin r) : ∑ x, u b x = if b = a then ∑ x, p x * g x else 1 := by
      by_cases h : b = a <;> simp [u,h,hp]
    calc
      _ = ∑ S : Fin r → α, ∏ b, u b (S b) := by
        refine sum_congr rfl fun S _ => ?_
        simp only [u,prod_mul_distrib,prod_ite_eq',mem_univ,if_true]
      _ = ∏ b, ∑ x, u b x := (Fintype.prod_sum u).symm
      _ = _ := by simp [hu,prod_ite_eq']
  simp_rw [mul_sum]
  rw [sum_comm]
  simp [stat,mul_sum]

/- There are polynomially many possible pairs (degree, squared coefficient)
   as the number r of copies grows with the base function fixed. -/
lemma copies {n : ℕ} (f : (Fin n → Bool) → Bool) (r : ℕ) :
    ∃ g : (Fin (r*n) → Bool) → Bool,
      totalInfluence g = r * totalInfluence f ∧
      (∑ S, fourier g S ^ 2 * Real.log (1 / fourier g S ^ 2)) =
        (r:ℝ) * ∑ S, fourier f S ^ 2 * Real.log (1 / fourier f S ^ 2) ∧
      (univ.image (fun S : Finset (Fin (r*n)) => (S.card,fourier g S ^ 2))).card ≤
        (r+1)^Fintype.card (Finset (Fin n)) := by
  obtain ⟨g,E,hk,hw⟩ := blocks f r
  let p := fun S => fourier f S ^ 2
  have hp : ∑ S, p S = 1 := FEITailDet.parseval f
  refine ⟨g,?_,?_,?_⟩
  · unfold totalInfluence
    rw [← Equiv.sum_comp E]
    simp only [hk,hw,Nat.cast_sum]
    simpa only [p,mul_comm] using productSum p hp r (fun S => (S.card : ℝ))
  · rw [← Equiv.sum_comp E, ← productSum p hp r (fun S => Real.log (1 / p S))]
    refine sum_congr rfl fun S _ => ?_
    rw [hw]
    by_cases he : (∏ a, p (S a)) = 0
    · simp only [p] at *
      simp [he]
    simp only [one_div, ← prod_inv_distrib]
    simp only [p] at he
    rw [Real.log_prod (fun a ha => inv_ne_zero (prod_ne_zero_iff.mp he a ha))]
  let sig := fun u : Finset (Fin n) → Fin (r+1) =>
    (∑ T, (u T).val * T.card, ∏ T, (p T) ^ (u T).val)
  have sub : univ.image (fun S : Finset (Fin (r*n)) => (S.card,fourier g S ^ 2)) ⊆
      univ.image sig := by
    intro y hy
    obtain ⟨T,_,rfl⟩ := mem_image.mp hy
    obtain ⟨S,rfl⟩ := E.surjective T
    let u : Finset (Fin n) → Fin (r+1) := fun U =>
      ⟨(univ.filter fun a => S a = U).card, Nat.lt_succ_of_le
        ((card_filter_le _ _).trans (by simp))⟩
    refine mem_image.mpr ⟨u,mem_univ _,?_⟩
    rw [hk,hw]
    apply Prod.ext
    · simpa only [sig,u,sum_const,smul_eq_mul] using sum_fiberwise' univ S Finset.card
    · simpa only [sig,u,p,prod_const] using prod_fiberwise' univ S p
  apply (card_le_card sub).trans
  apply card_image_le.trans
  simp
end FEITypes

namespace FEITypes

lemma classCount {α : Type} [Fintype α] (p : α → ℝ) (k : α → ℕ)
    (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1) :
    let m := fun x => ((univ.filter (fun y => k y = k x ∧ p y = p x)).card : ℝ)
    let B : ℝ := (univ.image (fun x => (k x,p x))).card
    (∑ x, p x * (Real.log (1 / p x) - Real.log (m x))) ≤ Real.log B := by
  intro m B
  let label := fun x => (k x,p x)
  let A := univ.image label
  let M := fun v => ((univ.filter fun y => label y = v).card : ℝ)
  have hm (x : α) : M (label x) = m x := by simp [M,m,label,Prod.mk.injEq]
  have hn (v) (hv : v ∈ A) : 0 < M v := by
    obtain ⟨x,hx,h⟩ := mem_image.mp hv
    exact Nat.cast_pos.mpr (card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,h⟩⟩)
  have hB : 0 < B := by
    by_contra! he
    have h : A = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero (by change (A.card:ℝ) ≤ 0 at he; exact_mod_cast he))
    have hu : (univ : Finset α) = ∅ := by simpa [A] using h
    simp [hu] at hs
  have counts : ∑ x, 1 / m x = B := by
    simp_rw [← hm]
    rw [← sum_fiberwise_of_maps_to' (s := univ) (t := A) (g := label)
      (fun x hx => mem_image_of_mem label hx) (fun v => 1 / M v)]
    calc
      _ = ∑ _v ∈ A, (1:ℝ) := by
        refine sum_congr rfl fun v hv => ?_
        rw [sum_const,nsmul_eq_mul]
        change M v * (1 / M v) = 1
        exact mul_one_div_cancel (hn v hv).ne'
      _ = B := by simp [B,A,label]
  have h (x : α) : p x * (Real.log (1 / p x) - Real.log (m x)) ≤
      (1 / m x) / B - p x + p x * Real.log B := by
    have hmx : 0 < m x := (hm x) ▸ hn _ (show label x ∈ A from mem_image_of_mem _ (mem_univ x))
    rcases (hp x).eq_or_lt with h|h
    · rw [← h]
      simp only [zero_mul,sub_zero,add_zero]
      positivity
    have hlog := Real.log_le_sub_one_of_pos
      (by positivity : 0 < (1/p x) / m x / B)
    rw [Real.log_div (by positivity) hB.ne', Real.log_div (by positivity) hmx.ne'] at hlog
    have e : p x * (1 / p x / m x / B) = 1 / m x / B := by field_simp
    linarith only [mul_le_mul_of_nonneg_left hlog h.le,e]
  apply (sum_le_sum (s:=univ) (fun x _ => h x)).trans
  rw [sum_add_distrib,sum_sub_distrib,← sum_div,← sum_mul,counts,hs,div_self hB.ne']
  simp

lemma removeLoss (x D : ℝ) (hD : 0 ≤ D)
    (h : ∀ r : ℕ, (r:ℝ) * x ≤ D * Real.log ((r:ℝ)+1)) : x ≤ 0 := by
  by_contra! hx
  obtain ⟨j,hj⟩ := exists_nat_gt (2*D/x)
  have hj' := (div_lt_iff₀ hx).mp hj
  have hj0 : (0:ℝ) < j := (div_nonneg (by positivity : 0 ≤ 2*D) hx.le).trans_lt hj
  have hl : Real.log (((j^2 : ℕ) : ℝ)+1) ≤ 2*j := by
    rw [Nat.cast_pow]
    apply (Real.log_le_log (by positivity) (show (j:ℝ)^2+1 ≤ ((j:ℝ)+1)^2 by nlinarith)).trans
    rw [Real.log_pow]
    push_cast
    linarith only [Real.log_le_sub_one_of_pos (by positivity : 0 < (j:ℝ)+1)]
  have he := (h (j^2)).trans (mul_le_mul_of_nonneg_left hl hD)
  rw [Nat.cast_pow] at he
  linarith only [he,mul_lt_mul_of_pos_left hj' hj0]

end FEITypes

namespace OMA.R_wpc_entropy_influence_conjecture_R1_H2_R3

open OMA.S_wpc_entropy_influence_conjecture Finset
open scoped Classical

/- Contribution of the upper tail, measured in nats. -/
def H1 : Prop :=
  ∀ (n : ℕ) (f : (Fin n → Bool) → Bool),
    (∑ S : Finset (Fin n),
      let k : ℝ := S.card
      let p := fourier f S ^ 2
      let z := Real.log ((∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) =>
        T.card = S.card), fourier f T ^ 2) / p)
      p * (if (2 * (k * Real.log k) + 4 * (k * Real.log (1 + Real.log k))) ≤ z then z else 0)) ≤
      390*Real.exp (7/2)*totalInfluence f

/- Only atoms with a drop on a nonzero superset are charged. Their
   multiplicity contributes more than 8 nats per coordinate, and at
   least half of the full information. The high tail is excluded. -/
def H2 : Prop :=
  ∃ C : ℝ, ∀ (n : ℕ) (f : (Fin n → Bool) → Bool),
    (∑ S ∈ univ.filter (fun S : Finset (Fin n) =>
         ∃ T : Finset (Fin n), S ⊆ T ∧ fourier f T ≠ 0 ∧
           2 * fourier f T ^ 2 < fourier f S ^ 2),
      let k : ℝ := S.card
      let p := fourier f S ^ 2
      let W := ∑ T ∈ univ.filter (fun T : Finset (Fin n) =>
        T.card = S.card), fourier f T ^ 2
      let m : ℝ := (univ.filter (fun T : Finset (Fin n) =>
        T.card = S.card ∧ fourier f T ^ 2 = p)).card
      let z := Real.log (W / p)
      let b := Real.log m
      p * (if 8*k < b ∧ z < 2*(k*Real.log k) + 4*(k*Real.log (1+Real.log k)) ∧
        Real.log (1/p) ≤ 2*b then b else 0)) ≤ C * totalInfluence f

lemma split_cost (h z b k t : ℝ) (hb : b ≤ z) (hz : z ≤ h)
    (hk : 0 ≤ k) (_hn : 0 ≤ b) :
    h ≤ 2*(h-b) + (if 8*k < b ∧ z < t ∧ h ≤ 2*b then b else 0) +
        8*k + (if t ≤ z then z else 0) := by
  by_cases ht : t ≤ z
  · simp only [if_pos ht,not_lt.mpr ht,false_and,and_false,if_false]
    linarith
  rw [if_neg ht]
  by_cases hl : 8*k < b
  · simp only [hl,lt_of_not_ge ht,true_and]
    split <;> linarith
  rw [if_neg fun e => hl e.1]
  linarith

/- First retain an additive term for the number of different pairs.
   All statements here are uniform in dimension. -/
lemma withLoss (tail : H1) (middle : H2) :
    ∃ C : ℝ, ∀ n : ℕ, ∀ f : (Fin n → Bool) → Bool,
    (∑ S, fourier f S ^ 2 * Real.log (1 / fourier f S ^ 2)) ≤
      C * totalInfluence f +
        2 * Real.log ((univ.image fun S : Finset (Fin n) => (S.card,fourier f S ^ 2)).card : ℝ) := by
  obtain ⟨c,hc⟩ := middle
  refine ⟨c+8+390*Real.exp (7/2)+8*Real.log 2, ?_⟩
  intro n f
  let bad := fun S : Finset (Fin n) => (∃ T : Finset (Fin n), S ⊆ T ∧ fourier f T ≠ 0 ∧
        2 * fourier f T ^ 2 < fourier f S ^ 2)
  let p := fun S : Finset (Fin n) => fourier f S ^ 2
  let k := fun S : Finset (Fin n) => (S.card : ℝ)
  let m := fun S : Finset (Fin n) => ((univ.filter (fun T : Finset (Fin n) =>
        T.card = S.card ∧ fourier f T ^ 2 = p S)).card : ℝ)
  let W := fun S : Finset (Fin n) => ∑ T ∈ univ.filter
    (fun T : Finset (Fin n) => T.card = S.card), fourier f T ^ 2
  let z := fun S => Real.log (W S / p S)
  let h := fun S => Real.log (1 / p S)
  let b := fun S => Real.log (m S)
  let t := fun S => 2*(k S*Real.log (k S)) + 4*(k S*Real.log (1+Real.log (k S)))
  let part := fun S => p S * (if 8*k S < b S ∧ z S < t S ∧ h S ≤ 2*b S then b S else 0)
  let high := fun S => p S * (if t S ≤ z S then z S else 0)
  let cost := fun S => k S * p S
  let loss := fun S => p S * (h S - b S)
  let g := fun S => p S * h S
  let B : ℝ := (univ.image (fun S : Finset (Fin n) => (S.card,p S))).card
  have hlog := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have stable : ∑ S ∈ univ.filter (fun S => ¬ bad S), g S ≤
      8*Real.log 2*totalInfluence f := by
    have hs := FEITailDet.stable_bound f (univ.filter fun S => ¬ bad S) (K:=2) (by norm_num)
      (fun S hS T e hT => le_of_not_gt fun ht => (mem_filter.mp hS).2 ⟨T,e,hT,ht⟩)
    simp only [Real.logb,← mul_div_assoc,← sum_div] at hs
    change (∑ S ∈ univ.filter (fun S => ¬ bad S), fourier f S ^ 2 *
      Real.log (1 / fourier f S ^ 2)) ≤ _
    linarith only [(div_le_iff₀ hlog).mp hs]
  have compare (S) (hp : 0 < p S) : 0 ≤ b S ∧ b S ≤ z S ∧ z S ≤ h S := by
    let A := univ.filter (fun T : Finset (Fin n) => T.card = S.card ∧ fourier f T ^ 2 = p S)
    have hm : 1 ≤ m S :=
      Nat.one_le_cast.mpr (card_pos.mpr ⟨S,mem_filter.mpr ⟨mem_univ _,rfl,rfl⟩⟩)
    have hmp : m S * p S ≤ W S := by
      calc
        _ = ∑ _T ∈ A, p S := by simp [m,A]
        _ = ∑ T ∈ A, fourier f T ^ 2 :=
          sum_congr rfl fun _ ht => (mem_filter.mp ht).2.2.symm
        _ ≤ W S := sum_le_sum_of_subset_of_nonneg
          (fun T ht => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ht).2.1⟩)
          (fun _ _ _ => sq_nonneg _)
    have hw : W S ≤ 1 := by
      rw [← FEITailDet.parseval f]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
    have hm' := zero_lt_one.trans_le hm
    exact ⟨Real.log_nonneg hm,Real.log_le_log hm' ((le_div_iff₀ hp).mpr hmp),
      Real.log_le_log (div_pos ((mul_pos hm' hp).trans_le hmp) hp)
        (div_le_div_of_nonneg_right hw hp.le)⟩
  have loss_le : ∑ S ∈ univ.filter bad, loss S ≤ Real.log B := by
    apply le_trans _ (FEITypes.classCount p Finset.card (fun S => sq_nonneg _) (FEITailDet.parseval f))
    apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    intro S _ _
    change 0 ≤ p S * (h S - b S)
    rcases (show 0 ≤ p S from sq_nonneg _).eq_or_lt with he|he
    · rw [← he,zero_mul]
    obtain ⟨_,h₁,h₂⟩ := compare S he
    exact mul_nonneg he.le (sub_nonneg.mpr (h₁.trans h₂))
  have point (S : Finset (Fin n)) (hs : S ∈ univ.filter bad) :
      g S ≤ 2*loss S + part S + 8*cost S + high S := by
    obtain ⟨T,_,_,ht⟩ := (mem_filter.mp hs).2
    have hp : 0 < p S := lt_of_le_of_lt (by positivity) ht
    obtain ⟨hn,hb,hz⟩ := compare S hp
    apply (mul_le_mul_of_nonneg_left
      (split_cost _ _ _ (k S) (t S) hb hz (Nat.cast_nonneg _) hn) hp.le).trans
    dsimp only [part,loss,cost,high]
    exact le_of_eq (by ring)
  have high_le : ∑ S ∈ univ.filter bad, high S ≤ 390*Real.exp (7/2)*totalInfluence f := by
    apply le_trans _ (show ∑ S, high S ≤ _ from tail n f)
    apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    intro S _ _
    rcases (show 0 ≤ p S from sq_nonneg _).eq_or_lt with he|he
    · change 0 ≤ p S * _
      rw [← he,zero_mul]
    obtain ⟨hn,hb,_⟩ := compare S he
    apply mul_nonneg he.le
    split
    · exact hn.trans hb
    exact le_rfl
  have cost_le : ∑ S ∈ univ.filter bad, cost S ≤ totalInfluence f := by
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun S _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
  have ca : ∑ S ∈ univ.filter bad, part S ≤ c * totalInfluence f := hc n f
  have H := sum_le_sum point
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum] at H
  change (∑ S, g S) ≤ _ + 2 * Real.log B
  rw [← sum_filter_add_sum_filter_not univ bad g]
  linarith only [H,ca,high_le,cost_le,loss_le,stable]

/- Tensor powers remove the class cost. Taking r = j² suffices. -/
lemma amplified (tail : H1) (middle : H2) :
    ∃ C : ℝ, ∀ n : ℕ, ∀ f : (Fin n → Bool) → Bool,
      (∑ S, fourier f S ^ 2 * Real.log (1 / fourier f S ^ 2)) ≤ C * totalInfluence f := by
  obtain ⟨C,hC⟩ := withLoss tail middle
  refine ⟨C,fun n f => ?_⟩
  let H := ∑ S, fourier f S ^ 2 * Real.log (1 / fourier f S ^ 2)
  let d := Fintype.card (Finset (Fin n))
  apply sub_nonpos.mp
  refine FEITypes.removeLoss (H - C * totalInfluence f) (2*(d:ℝ)) (by positivity) ?_
  intro r
  obtain ⟨g,hi,he,hb⟩ := FEITypes.copies f r
  let A := univ.image (fun S : Finset (Fin (r*n)) => (S.card,fourier g S ^ 2))
  have ht := hC _ g
  rw [hi,he] at ht
  change (r:ℝ)*H ≤ C*(r*totalInfluence f)+2*Real.log (A.card:ℝ) at ht
  have ha : 0 < (A.card:ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr (univ_nonempty.image _))
  have hb' : (A.card:ℝ) ≤ ((r:ℝ)+1)^d := by
    change A.card ≤ (r+1)^d at hb
    exact_mod_cast hb
  have hl := Real.log_le_log ha hb'
  rw [Real.log_pow] at hl
  linarith only [ht,hl]

theorem main : H1 → H2 → OMA.R_wpc_entropy_influence_conjecture_R1.H2 := by
  intro tail middle
  obtain ⟨C,hC⟩ := amplified tail middle
  refine ⟨C / Real.log 2, fun n f => ?_⟩
  simp only [Real.logb,← mul_div_assoc,← Finset.sum_div,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num : (1:ℝ) < 2)).le
  apply le_trans _ (hC n f)
  refine sum_le_sum fun S _ => ?_
  by_cases he : fourier f S = 0
  · simp [he]
  let A := univ.filter (fun T : Finset (Fin n) => T.card = S.card)
  have hu : (∑ T ∈ A, fourier f T ^ 2) ≤ 1 := by
    rw [← FEITailDet.parseval f]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun T _ _ => sq_nonneg _)
  have hl : 0 < ∑ T ∈ A, fourier f T ^ 2 :=
    sum_pos' (fun T _ => sq_nonneg _) ⟨S,mem_filter.mpr ⟨mem_univ _,rfl⟩,sq_pos_of_ne_zero he⟩
  exact mul_le_mul_of_nonneg_left
    (Real.log_le_log (div_pos hl (sq_pos_of_ne_zero he))
      (div_le_div_of_nonneg_right hu (sq_nonneg _))) (sq_nonneg _)

end OMA.R_wpc_entropy_influence_conjecture_R1_H2_R3
