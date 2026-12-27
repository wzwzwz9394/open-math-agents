import OMAReductions.R_wpc_entropy_influence_conjecture_R1

/-!
# Fourier entropy on spectra ordered by inclusion

For any upward-closed part A of the nonzero Fourier support, the matrix with
entries 2^(|S|+|U|) times the sum of the Fourier coefficients on supersets of
S ∪ U has integer entries, by taking finite differences of the Boolean function.
Its determinant is the product of the coefficients times 2^(2 ∑ |S|).
It is nonzero. Taking logarithms gives an unweighted entropy estimate on A.

The incidence matrix argument is inspired by Potapov, "On the Fourier
Entropy-Influence Conjecture for Boolean Plateaued Functions", arXiv:2609.21563.
Here the determinant uses the actual signed coefficients. Applying its estimate
to successive superlevel sets gives a weighted inequality for general spectra.

For every Boolean function, the contribution of all S satisfying
p(S) ≤ K p(T) for each nonzero superset T is at most 4 K I, where p(S)=f̂(S)².
In particular K=1 works on a flat spectrum or a support antichain.
With K=2, only S with a strict drop by a factor greater than two remain.
On this residual set we separate the contribution of the squared magnitude
class within a level from the contribution of multiplicity inside that class.
-/

open OMA.S_wpc_entropy_influence_conjecture Finset
namespace WalshDet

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

/-- Passing from full to within-level entropy costs nothing on any subfamily. -/
theorem stable_conditional (f : (Fin n → Bool) → Bool) (A : Finset (Finset (Fin n)))
    {K : ℝ} (hk : 0 ≤ K)
    (hA : ∀ S ∈ A, ∀ T, S ⊆ T → fourier f T ≠ 0 → fourier f S ^ 2 ≤ K * fourier f T ^ 2) :
    (∑ S ∈ A, fourier f S ^ 2 * Real.logb 2
      ((∑ T ∈ univ.filter (fun T : Finset (Fin n) => T.card=S.card), fourier f T ^ 2) /
        fourier f S ^ 2)) ≤ K * 4 * totalInfluence f := by
  refine le_trans ?_ (stable_bound f A hk hA)
  refine sum_le_sum fun S _ => ?_
  by_cases h : fourier f S = 0
  · simp [h]
  let F := univ.filter (fun T : Finset (Fin n) => T.card=S.card)
  have h1 : (∑ T ∈ F, fourier f T ^ 2) ≤ 1 := by
    rw [← parseval f]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  have hpos : 0 < ∑ T ∈ F, fourier f T ^ 2 := by
    exact sum_pos' (fun _ _ => sq_nonneg _)
      ⟨S,mem_filter.mpr ⟨mem_univ _,rfl⟩,sq_pos_of_ne_zero h⟩
  exact mul_le_mul_of_nonneg_left
    (Real.logb_le_logb_of_le (by norm_num) (div_pos hpos (sq_pos_of_ne_zero h))
      (div_le_div_of_nonneg_right h1 (sq_nonneg _))) (sq_nonneg _)


end WalshDet
namespace OMA.R_wpc_entropy_influence_conjecture_R1_H2_R2

open OMA.S_wpc_entropy_influence_conjecture Finset
open scoped Classical

/-- Contribution of the squared magnitude classes, conditional on the Fourier level,
from sets with a substantially smaller nonzero coefficient on a superset. -/
def H1 : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, ∀ f : (Fin n → Bool) → Bool,
    ∑ S ∈ univ.filter (fun S : Finset (Fin n) => (∃ T : Finset (Fin n), S ⊆ T ∧ fourier f T ≠ 0 ∧
        2 * fourier f T ^ 2 < fourier f S ^ 2)),
      fourier f S ^ 2 * Real.logb 2
        ((∑ T ∈ univ.filter (fun T : Finset (Fin n) => T.card = S.card), fourier f T ^ 2) /
        (((univ.filter (fun T : Finset (Fin n) =>
        T.card = S.card ∧ fourier f T ^ 2 = fourier f S ^ 2)).card : ℝ) * fourier f S ^ 2))
      ≤ C * totalInfluence f

/-- Contribution of multiplicity inside a fixed level and squared magnitude class,
restricted to the same sets with a substantially smaller coefficient above them. -/
def H2 : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, ∀ f : (Fin n → Bool) → Bool,
    ∑ S ∈ univ.filter (fun S : Finset (Fin n) => (∃ T : Finset (Fin n), S ⊆ T ∧ fourier f T ≠ 0 ∧
        2 * fourier f T ^ 2 < fourier f S ^ 2)),
      fourier f S ^ 2 * Real.logb 2 ((univ.filter (fun T : Finset (Fin n) =>
        T.card = S.card ∧ fourier f T ^ 2 = fourier f S ^ 2)).card : ℝ)
      ≤ C * totalInfluence f

theorem main : H1 → H2 → OMA.R_wpc_entropy_influence_conjecture_R1.H2 := by
  rintro ⟨c,hc⟩ ⟨d,hd⟩
  refine ⟨c+d+2*4,?_⟩
  intro n f
  let bad := fun S : Finset (Fin n) => (∃ T : Finset (Fin n), S ⊆ T ∧ fourier f T ≠ 0 ∧
        2 * fourier f T ^ 2 < fourier f S ^ 2)
  let m := fun S : Finset (Fin n) => ((univ.filter (fun T : Finset (Fin n) =>
        T.card = S.card ∧ fourier f T ^ 2 = fourier f S ^ 2)).card : ℝ)
  let W := fun S : Finset (Fin n) => (∑ T ∈ univ.filter (fun T : Finset (Fin n) => T.card = S.card), fourier f T ^ 2)
  let g := fun S : Finset (Fin n) => fourier f S ^ 2 * Real.logb 2 (W S / fourier f S ^ 2)
  have eq (S : Finset (Fin n)) :
      g S = fourier f S ^ 2 * Real.logb 2 (W S / (m S * fourier f S ^ 2)) +
        fourier f S ^ 2 * Real.logb 2 (m S) := by
    dsimp only [g]
    by_cases hz : fourier f S = 0
    · simp [hz]
    have hp := sq_pos_of_ne_zero hz
    have hm : 0 < m S := by
      dsimp only [m]
      apply Nat.cast_pos.mpr
      exact card_pos.mpr ⟨S,mem_filter.mpr ⟨mem_univ _,rfl,rfl⟩⟩
    have hw : 0 < W S :=
      sum_pos' (fun _ _ => sq_nonneg _) ⟨S,mem_filter.mpr ⟨mem_univ _,rfl⟩,hp⟩
    rw [← mul_add,← Real.logb_mul (div_ne_zero hw.ne' (mul_ne_zero hm.ne' hp.ne')) hm.ne']
    congr 2
    field_simp
  have residual : ∑ S ∈ univ.filter bad, g S ≤ (c+d)*totalInfluence f := by
    simp only [eq,sum_add_distrib,add_mul]
    exact add_le_add (hc n f) (hd n f)
  have stable : ∑ S ∈ univ.filter (fun S => ¬ bad S), g S ≤ 2*4*totalInfluence f := by
    apply WalshDet.stable_conditional f _ (by norm_num)
    intro S hS T h hT
    exact le_of_not_gt fun hbad => (mem_filter.mp hS).2 ⟨T,h,hT,hbad⟩
  change (∑ S, g S) ≤ _
  rw [← sum_filter_add_sum_filter_not univ bad g,add_mul]
  exact add_le_add residual stable

end OMA.R_wpc_entropy_influence_conjecture_R1_H2_R2
