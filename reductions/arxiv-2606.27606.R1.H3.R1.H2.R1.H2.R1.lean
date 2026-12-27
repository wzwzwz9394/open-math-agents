import OMAReductions.R_arxiv_2606_27606_R1_H3_R1_H2_R1

-- Reduction arxiv-2606.27606.R1.H3.R1.H2.R1.H2.R1 of arxiv-2606.27606.R1.H3.R1.H2.R1.H2
-- Source: https://arxiv.org/pdf/2606.27606#page=7
-- Credit: @flash631

/-!
Replace positive real profiles and unknown weights by finite integer arrays.
For a fixed support, a strict failure has a witness at some finite scale d.
The exponent constraints bound K from above for the rows, and from below
for the missing indices. Integer subtraction is truncated in both tests.

H1 gives a lower bound on total payments in terms of the diagonal mass
in any short multiplicative interval. Compare K in both orders with
sqrt (min i j / max i j), then sum the associated energy. The diameter
on a log scale is at most 4s/r. No closure properties of J are required.

H2 only concerns supports with ratio above 54. Every subset must pass a
strict test on its share of the mass, or H1 already implies the result.
Only finite sums, products, natural powers and integer comparisons remain.
The scale d is unrestricted. See remaining_iff for the reverse implication
and DiscretePeng.common_clipped_direction for uniformity in the profile.
-/

namespace OMA.R_arxiv_2606_27606_R1_H3_R1_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ J : Finset ℕ, 0 ∉ J → ∀ d : ℕ, 0 < d → ∀ C U V B : ℕ → ℕ → ℕ,
      (∀ a ∈ J, ∀ b ∈ J,
        (U a b)^3*(a+b)^5 ≤ d^3*b^5 ∧ (V a b)^3*b^4 ≤ d^3*(b-a)^4 ∧
        2*b*d ≤ 2*a*C a b + b*(U a b + V a b)) →
      (∀ i ∈ J, ∀ j ∈ J, B i j = B j i) →
      (∀ i ∈ J, ∀ j ∈ J, B i j ^ 2 ≤ B i i * B j j) →
      let P (i j : ℕ) := B i j ^ 2
      let D (k : ℕ) := ∑ i ∈ J, (C k i * P i i + 2 * C i k * P i k)
      ∀ T : Finset ℕ, T ⊆ J → ∀ hT : T.Nonempty, ∀ r s : ℕ, 0 < r →
        (T.max' hT)^r ≤ 54^s * (T.min' hT)^r →
        d * (6*r*(∑ i ∈ T, B i i)^2 + 10*(r+s)*(∑ i ∈ J, ∑ j ∈ J, P i j)) ≤
        (r+s) * (6*(∑ k ∈ J, D k) + d*(∑ i ∈ J, B i i)^2)

def H2 : Prop :=
  ∀ J : Finset ℕ, 0 ∉ J → ∀ hne : J.Nonempty,
    let N := J.max' hne
    let I := Icc 1 N
    54 * J.min' hne < N →
    (∀ I : Finset ℕ, I ⊆ J → I.Nonempty →
      (∀ i ∈ J, ∀ j ∈ J, i+j ∈ J → (i ∈ I ↔ j ∈ I) ∧ (i ∈ I ↔ i+j ∈ I)) → I = J) →
    (∀ e : ℕ, (∀ i ∈ J, e ∣ i) → e = 1) →
    (∃ i ∈ J, ∃ e Z : ℕ, ∃ L R U V : ℕ → ℕ, 0 < e ∧ e^3 ≤ Z^3*N^2 ∧
      (∀ g ∈ I \ J, R g ^ 3 * g^2 ≤ e^3 ∧
        (L g = 0 ∨ (e^3*i^5 ≤ U g ^ 3 * (g+i)^5 ∧
          e^3*(i-g)^4 ≤ V g ^ 3 * i^4 ∧ 2*g*L g + i*(U g + V g) ≤ 2*i*e))) ∧
      9*e^2 + 4*i*Z*e < 24 * ∑ g ∈ I \ J, L g * R g) →
    (∃ i ∈ J, ∃ j ∈ J, ∃ k ∈ J,
        (i+j) ∈ J ∧ ((i-j)+(j-i)) ∈ J ∧ (4*i < j ∨ 4*j < i) ∧
        (i+k) ∈ J ∧ ((i-k)+(k-i)) ∈ J ∧ (4*i < k ∨ 4*k < i) ∧
        (j+k) ∈ J ∧ ((j-k)+(k-j)) ∈ J) →
    ∀ d : ℕ, 0 < d → ∀ C U V B : ℕ → ℕ → ℕ,
      (∀ a ∈ J, ∀ b ∈ J,
        (U a b)^3*(a+b)^5 ≤ d^3*b^5 ∧ (V a b)^3*b^4 ≤ d^3*(b-a)^4 ∧
        2*b*d ≤ 2*a*C a b + b*(U a b + V a b)) →
      (∀ i ∈ J, i ≤ d ∧ B i i ≤ d) →
      (∀ i ∈ J, 0 < B i i) →
      (∀ i ∈ J, ∀ j ∈ J, B i j = B j i) →
      (∀ i ∈ J, ∀ j ∈ J, B i j ^ 2 ≤ B i i * B j j) →
      let P (i j : ℕ) := B i j ^ 2
      let D (k : ℕ) := ∑ i ∈ J, (C k i * P i i + 2 * C i k * P i k)
      let R (k : ℕ) := ∑ i ∈ J, ∑ j ∈ J, ((if i+j = k then P i j else 0) +
        (if (i-j)+(j-i) = k then P i j else 0))
      (∀ T : Finset ℕ, T ⊆ J → ∀ hT : T.Nonempty, ∀ r s : ℕ, 0 < r →
        (T.max' hT)^r ≤ 54^s * (T.min' hT)^r →
        6*r*(∑ i ∈ T, B i i)^2 + 10*(r+s)*(∑ i ∈ J, ∑ j ∈ J, P i j) <
        (r+s)*((∑ i ∈ J, B i i)^2 + 6*(∑ k ∈ J, R k))) →
      ∃ k ∈ J, d * R k ≤ D k

section

open Finset OMA.R_arxiv_2606_27606_R1_H3_R1_H2_R1

namespace DiscretePeng

lemma matrix_mixture (J : Finset ℕ) {m : ℕ} (w : Fin m → ℝ)
    (P : Fin m → ℕ → ℕ → ℝ) (hw : ∀ a, 0 ≤ w a)
    (hn : ∀ a, ∀ i ∈ J, ∀ j ∈ J, 0 ≤ P a i j)
    (hs : ∀ a, ∀ i ∈ J, ∀ j ∈ J, P a i j = P a j i)
    (hp : ∀ a, ∀ i ∈ J, ∀ j ∈ J, P a i j ^ 2 ≤ P a i i * P a j j) :
    let Q (i j : ℕ) := ∑ a, w a * P a i j
    (∀ i ∈ J, ∀ j ∈ J, 0 ≤ Q i j) ∧
    (∀ i ∈ J, ∀ j ∈ J, Q i j = Q j i) ∧
    (∀ i ∈ J, ∀ j ∈ J, Q i j ^ 2 ≤ Q i i * Q j j) := by
  intro Q
  have hq (i : ℕ) (hi : i ∈ J) (j : ℕ) (hj : j ∈ J) : 0 ≤ Q i j :=
    sum_nonneg fun a _ => mul_nonneg (hw a) (hn a i hi j hj)
  refine ⟨hq, fun i hi j hj => sum_congr rfl fun a _ => ?_, ?_⟩
  · rw [hs a i hi j hj]
  intro i hi j hj
  let z (a : Fin m) (k : ℕ) := Real.sqrt (P a k k)
  have he (k : ℕ) (hk : k ∈ J) : (∑ a, w a * z a k ^ 2) = Q k k := by
    apply sum_congr rfl
    intro a _
    rw [show z a k ^ 2 = P a k k from Real.sq_sqrt (hn a k hk k hk)]
  have h := covariance_bound w z hw i j
  rw [he i hi, he j hj, ← Real.sqrt_mul (hq i hi i hi)] at h
  have bound : Q i j ≤ Real.sqrt (Q i i * Q j j) := by
    refine le_trans (sum_le_sum fun a _ => ?_) h
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (hw a)
    unfold z
    rw [← Real.sqrt_mul (hn a i hi i hi)]
    exact (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.le.trans
      (Real.sqrt_le_sqrt (hp a i hi j hj)))
  exact (pow_le_pow_left₀ (hq i hi j hj) bound 2).trans_eq
    (Real.sq_sqrt (mul_nonneg (hq i hi i hi) (hq j hj j hj)))

lemma axis_mixture (J : Finset ℕ) (K : ℕ → ℕ → ℝ) {m : ℕ} (w : Fin m → ℝ)
    (P : Fin m → ℕ → ℕ → ℝ) (k : ℕ) :
    let cost (P : ℕ → ℕ → ℝ) (k : ℕ) :=
      ∑ i ∈ J, ∑ j ∈ J, ((if i+j = k then P i j else 0) +
        (if (i-j)+(j-i) = k then P i j else 0))
    let pay (P : ℕ → ℕ → ℝ) (k : ℕ) :=
      ∑ i ∈ J, (K k i * P i i + 2 * K i k * P i k)
    let Q (i j : ℕ) := ∑ a, w a * P a i j
    pay Q k - cost Q k = ∑ a, w a * (pay (P a) k - cost (P a) k) := by
  intro cost pay Q
  simp only [mul_sub, sum_sub_distrib]
  congr 1
  · unfold pay Q
    simp only [mul_sum]
    rw [sum_comm (s := univ)]
    exact sum_congr rfl (fun i _ => by
      simp only [← sum_add_distrib]; exact sum_congr rfl fun a _ => by ring)
  · unfold cost Q
    simp only [mul_sum]
    rw [sum_comm (s := univ)]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm (s := univ)]
    refine sum_congr rfl fun j _ => ?_
    split_ifs <;> simp [mul_add, sum_add_distrib]

end DiscretePeng

end

section

open Finset OMA.R_arxiv_2606_27606_R1_H3_R1_H2_R1

namespace DiscretePeng

lemma axis_evaluation (J : Finset ℕ) (K : ℕ → ℕ → ℝ) (P : ℕ → ℕ → ℝ)
    (hs : ∀ i ∈ J, ∀ j ∈ J, P i j = P j i)
    (h : ℕ → ℝ) (h0 : ∀ i, i ∉ J → h i = 0) :
    let cost (P : ℕ → ℕ → ℝ) (k : ℕ) :=
      ∑ i ∈ J, ∑ j ∈ J, ((if i+j = k then P i j else 0) +
        (if (i-j)+(j-i) = k then P i j else 0))
    let pay (P : ℕ → ℕ → ℝ) (k : ℕ) :=
      ∑ i ∈ J, (K k i * P i i + 2 * K i k * P i k)
    let M (i j : ℕ) := K i j * h j + K j i * h i - h (i+j) - h ((i-j)+(j-i))
    (∑ k ∈ J, h k * (pay P k - cost P k)) =
      ∑ i ∈ J, ∑ j ∈ J, (K j i * h j * P i i + M i j * P i j) := by
  intro cost pay M
  have link (l : ℕ) (x : ℝ) :
      (∑ k ∈ J, h k * (if l = k then x else 0)) = h l * x := by
    by_cases hl : l ∈ J
    · simp [mul_ite,hl]
    · simp [mul_ite,hl,h0 l hl]
  have hc : (∑ k ∈ J, h k * cost P k) =
      ∑ i ∈ J, ∑ j ∈ J, (h (i+j) + h ((i-j)+(j-i))) * P i j := by
    simp only [cost, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    simp only [mul_add, sum_add_distrib, link, add_mul]
  have hp : (∑ k ∈ J, h k * pay P k) =
      ∑ i ∈ J, ∑ j ∈ J, (K j i * h j * P i i + (K i j * h j + K j i * h i) * P i j) := by
    let B (i j : ℕ) := K i j * h j * P i j
    have hb : (∑ i ∈ J, ∑ j ∈ J, B j i) = ∑ i ∈ J, ∑ j ∈ J, B i j := sum_comm
    calc
      _ = ∑ i ∈ J, ∑ j ∈ J, (K j i * h j * P i i + B i j + B i j) := by
        simp only [pay, mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        unfold B
        ring
      _ = ∑ i ∈ J, ∑ j ∈ J, (K j i * h j * P i i + B i j + B j i) := by
        simp only [sum_add_distrib, hb]
      _ = _ := by
        refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
        unfold B
        rw [hs j hj i hi]
        ring
  simp only [mul_sub, sum_sub_distrib, hc, hp]
  simp only [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold M
  ring

lemma realize_clip (J : Finset ℕ) (K : ℕ → ℕ → ℝ) (h : ℕ → ℝ)
    (h0 : ∀ i, i ∉ J → h i = 0) (y : ℕ → ℝ) (hy : ∀ i ∈ J, 0 ≤ y i) :
    let cost (P : ℕ → ℕ → ℝ) (k : ℕ) :=
      ∑ i ∈ J, ∑ j ∈ J, ((if i+j = k then P i j else 0) +
        (if (i-j)+(j-i) = k then P i j else 0))
    let pay (P : ℕ → ℕ → ℝ) (k : ℕ) :=
      ∑ i ∈ J, (K k i * P i i + 2 * K i k * P i k)
    let M (i j : ℕ) := K i j * h j + K j i * h i - h (i+j) - h ((i-j)+(j-i))
    ∃ P : ℕ → ℕ → ℝ, (∀ i ∈ J, ∀ j ∈ J, 0 ≤ P i j) ∧
      (∀ i ∈ J, ∀ j ∈ J, P i j = P j i) ∧
      (∀ i ∈ J, ∀ j ∈ J, P i j ^ 2 ≤ P i i * P j j) ∧
      (∑ k ∈ J, h k * (pay P k - cost P k)) =
      (∑ i ∈ J, ∑ j ∈ J, (K j i * h j * y i ^ 2 +
        (if i = j then M i j else min 0 (M i j)) * y i * y j)) := by
  intro cost pay M
  let P (i j : ℕ) := if i = j ∨ M i j ≤ 0 then y i * y j else 0
  have hd (i : ℕ) : P i i = y i^2 := by simp [P, pow_two]
  have hs : ∀ i ∈ J, ∀ j ∈ J, P i j = P j i := by
    intro i _ j _
    have hm : M j i = M i j := by
      dsimp only [M]
      rw [Nat.add_comm j i, Nat.add_comm (j-i) (i-j), add_comm (K j i * h i)]
    dsimp only [P]
    rw [hm, mul_comm (y j)]
    simp only [eq_comm (a := j) (b := i)]
  refine ⟨P, ?_, hs, ?_, ?_⟩
  · intro i hi j hj
    unfold P
    split
    · exact mul_nonneg (hy i hi) (hy j hj)
    · exact le_rfl
  · intro i _ j _
    rw [hd i, hd j]
    unfold P
    split
    · rw [mul_pow]
    · simp only [zero_pow (by decide : 2 ≠ 0)]
      positivity
  · refine (axis_evaluation J K P hs h h0).trans ?_
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [hd]
    change _ + M i j * P i j = _
    by_cases hij : i = j
    · simp only [P, hij, if_true, true_or, mul_assoc]
    by_cases hm : M i j ≤ 0
    · simp only [P, hm, or_true, if_true, if_neg hij, min_eq_right hm, mul_assoc]
    · simp only [P, if_neg (not_or.mpr ⟨hij,hm⟩), if_neg hij, min_eq_left (le_of_not_ge hm),
        mul_zero, zero_mul]

end DiscretePeng

end

section

open Finset OMA.R_arxiv_2606_27606_R1_H3_R1_H2_R1

namespace DiscretePeng

theorem dual_suffices (J : Finset ℕ) (K : ℕ → ℕ → ℝ) :
    let cost (P : ℕ → ℕ → ℝ) (k : ℕ) :=
      ∑ i ∈ J, ∑ j ∈ J, ((if i+j = k then P i j else 0) +
        (if (i-j)+(j-i) = k then P i j else 0))
    let pay (P : ℕ → ℕ → ℝ) (k : ℕ) :=
      ∑ i ∈ J, (K k i * P i i + 2 * K i k * P i k)
    (∀ P : ℕ → ℕ → ℝ, (∀ i ∈ J, ∀ j ∈ J, 0 ≤ P i j) →
       (∀ i ∈ J, ∀ j ∈ J, P i j = P j i) →
       (∀ i ∈ J, ∀ j ∈ J, P i j ^ 2 ≤ P i i * P j j) →
       ∃ k ∈ J, cost P k ≤ pay P k) →
    ∃ h : ℕ → ℝ, (∀ i, 0 ≤ h i) ∧ (∀ i, i ∉ J → h i = 0) ∧ (∃ i ∈ J, 0 < h i) ∧
      ∀ y : ℕ → ℝ, (∀ i ∈ J, 0 ≤ y i) →
      let M (i j : ℕ) := K i j * h j + K j i * h i - h (i+j) - h ((i-j)+(j-i))
      0 ≤ (∑ i ∈ J, ∑ j ∈ J, (K j i * h j * y i ^ 2 +
        (if i = j then M i j else min 0 (M i j)) * y i * y j)) := by
  intro cost pay hg
  let X := {P : ℕ → ℕ → ℝ // (∀ i ∈ J, ∀ j ∈ J, 0 ≤ P i j) ∧
    (∀ i ∈ J, ∀ j ∈ J, P i j = P j i) ∧
    (∀ i ∈ J, ∀ j ∈ J, P i j ^ 2 ≤ P i i * P j j)}
  let A (p : X) (l : J) := pay p.val l.val - cost p.val l.val
  have zero : ∃ p, A p = 0 := by
    refine ⟨⟨fun _ _ => 0, by simp⟩, ?_⟩
    funext l
    simp [A, pay, cost]
  have good : ∀ v ∈ convexHull ℝ (Set.range A), ∃ i, 0 ≤ v i := by
    intro v hv
    obtain ⟨m,x,w,hw,_,hv⟩ := exists_fin_combination_of_mem_convexHull_range A hv
    let P (r : Fin m) := (x r).val
    let Q (i j : ℕ) := ∑ r, w r * P r i j
    obtain ⟨h0,hs,hp⟩ := matrix_mixture J w P hw (fun a => (x a).property.1)
      (fun a => (x a).property.2.1) (fun a => (x a).property.2.2)
    obtain ⟨k,hk,hgood⟩ := hg Q h0 hs hp
    refine ⟨⟨k,hk⟩, ?_⟩
    rw [hv]
    exact (sub_nonneg.mpr hgood).trans_eq (axis_mixture J K w P k)
  obtain ⟨g,hg,⟨i,hi⟩,hgood⟩ := orthant_alternative A zero good
  let h (n : ℕ) := if hn : n ∈ J then g ⟨n,hn⟩ else 0
  have he (j : J) : h j = g j := by simp [h, j.property]
  have h0 (n : ℕ) (hn : n ∉ J) : h n = 0 := by simp [h, hn]
  refine ⟨h, ?_, h0, ⟨i, i.property, hi.trans_eq (he i).symm⟩, ?_⟩
  · intro n
    by_cases hn : n ∈ J
    · exact (hg ⟨n,hn⟩).trans_eq (he ⟨n,hn⟩).symm
    · exact (h0 n hn).symm.le
  intro y hy M
  obtain ⟨P,hP,hS,hB,hE⟩ := realize_clip J K h h0 y hy
  refine LE.le.trans_eq ?_ hE
  change 0 ≤ ∑ k ∈ J, h k * (pay P k - cost P k)
  rw [← Finset.sum_coe_sort]
  simp_rw [he]
  exact hgood ⟨P,hP,hS,hB⟩

end DiscretePeng

end

section

namespace DiscretePeng

-- The two powers come from @flash631's kernel for Peng's problem.
-- Natural subtraction gives zero in the second power whenever a ≥ b.
lemma kernel_components :
    let w (n : ℕ) : ℝ := (n : ℝ) ^ (5/3 : ℝ)
    let K : ℕ → ℕ → ℝ := fun (a b : ℕ) =>
      (2 * (b : ℝ)^3 - (b : ℝ)^3 * w b / w (a+b) -
        (if a < b then ((b-a : ℕ) : ℝ)^3 * w b / w (b-a) else 0)) /
      (2 * (a : ℝ) * (b : ℝ)^2)
    ∀ a b : ℕ, 0 < a → 0 < b →
      let x := ((b : ℝ) / ((a+b : ℕ) : ℝ)) ^ (5/3 : ℝ)
      let y := (((b-a : ℕ) : ℝ) / (b : ℝ)) ^ (4/3 : ℝ)
      0 ≤ x ∧ 0 ≤ y ∧ x^3 * ((a+b : ℕ) : ℝ)^5 = (b:ℝ)^5 ∧
      y^3 * (b:ℝ)^4 = ((b-a : ℕ) : ℝ)^4 ∧ 0 ≤ K a b ∧
      2*(b:ℝ) = 2*(a:ℝ)*K a b + (b:ℝ)*(x+y) := by
  intro w K a b ha hb x y
  have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  have hp : 0 < ((a+b : ℕ) : ℝ) := by positivity
  have hx : 0 ≤ x := by unfold x; positivity
  have hy : 0 ≤ y := by unfold y; positivity
  refine ⟨hx, hy, ?_, ?_, ?_⟩
  · unfold x
    rw [← Real.rpow_mul_natCast (by positivity),
      show (5/3:ℝ) * (↑(3:ℕ):ℝ) = 5 by norm_num, Real.rpow_ofNat, div_pow,
      div_mul_cancel₀ _ (pow_ne_zero _ hp.ne')]
  · unfold y
    rw [← Real.rpow_mul_natCast (by positivity),
      show (4/3:ℝ) * (↑(3:ℕ):ℝ) = 4 by norm_num, Real.rpow_ofNat, div_pow,
      div_mul_cancel₀ _ (pow_ne_zero _ hb'.ne')]
  have hx1 : x ≤ 1 := by
    apply Real.rpow_le_one (by positivity) _ (by norm_num)
    rw [div_le_iff₀ hp, one_mul]
    exact_mod_cast Nat.le_add_left b a
  have hy1 : y ≤ 1 := by
    apply Real.rpow_le_one (by positivity) _ (by norm_num)
    rw [div_le_iff₀ hb', one_mul]
    exact_mod_cast Nat.sub_le b a
  have hsum : (b:ℝ)^3 * w b / w (a+b) = (b:ℝ)^3 * x := by
    unfold x w
    rw [Real.div_rpow hb'.le hp.le, mul_div_assoc]
  have hdiff : (if a < b then ((b-a : ℕ) : ℝ)^3 * w b / w (b-a) else 0) =
      (b:ℝ)^3 * y := by
    by_cases h : a < b
    · have hh : 0 < ((b-a : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt h
      have hpow : (b:ℝ)^3 = (b:ℝ) ^ (5/3 : ℝ) * (b:ℝ) ^ (4/3 : ℝ) := by
        rw [← Real.rpow_add hb', show (5/3 : ℝ) + 4/3 = 3 by norm_num, Real.rpow_ofNat]
      rw [if_pos h]
      unfold y w
      rw [mul_comm (((b-a : ℕ) : ℝ)^3), mul_div_assoc,
        ← Real.rpow_ofNat ((b-a : ℕ) : ℝ) 3, ← Real.rpow_sub hh,
        show (3 : ℝ) - 5/3 = 4/3 by norm_num, Real.div_rpow hh.le hb'.le, hpow]
      field_simp [ne_of_gt (Real.rpow_pos_of_pos hb' (4/3 : ℝ))]
    · simp [h, y, Nat.sub_eq_zero_of_le (le_of_not_gt h),
        Real.zero_rpow (by norm_num : (4/3 : ℝ) ≠ 0)]
  have heq : 2*(b:ℝ) = 2*(a:ℝ)*K a b + (b:ℝ)*(x+y) := by
    unfold K
    rw [hsum, hdiff]
    field_simp
    ring
  refine ⟨?_, heq⟩
  apply le_of_mul_le_mul_left _ (show 0 < 2*(a:ℝ) by positivity)
  linarith only [heq, mul_le_mul_of_nonneg_left (add_le_add hx1 hy1) hb'.le]

lemma cube_test (n d p q k : ℕ) (hp : 0 < p) (x : ℝ) (hx : 0 ≤ x)
    (he : x^3 * (p:ℝ)^k = (q:ℝ)^k) :
    n^3 * p^k ≤ d^3 * q^k ↔ (n:ℝ) ≤ (d:ℝ)*x := by
  rw [← Nat.cast_le (α := ℝ)]
  simp only [Nat.cast_mul, Nat.cast_pow]
  rw [← he, ← mul_assoc, ← mul_pow, mul_le_mul_iff_left₀ (by positivity)]
  exact pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide)

lemma rounded_limit (b : ℕ) (k : ℝ) (hk : 0 ≤ k) :
    Filter.Tendsto (fun n : ℕ => ((⌊(((n:ℝ)+1)*k)⌋₊ + b + 1 : ℕ) : ℝ) / ((n:ℝ)+1))
      Filter.atTop (nhds k) := by
  have hd : Filter.Tendsto (fun n : ℕ => (n:ℝ)+1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop
  have hz : Filter.Tendsto (fun n : ℕ => ((b:ℝ)+1)/((n:ℝ)+1)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hd
  have hlim : Filter.Tendsto (fun n : ℕ => k + ((b:ℝ)+1)/((n:ℝ)+1))
      Filter.atTop (nhds k) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := k)).add hz
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim ?_ ?_
  · intro n
    rw [le_div_iff₀ (by positivity)]
    push_cast
    linarith only [Nat.lt_floor_add_one (((n:ℝ)+1)*k), Nat.cast_nonneg (α := ℝ) b]
  · intro n
    dsimp only
    rw [div_le_iff₀ (by positivity), add_mul k,
      div_mul_cancel₀ _ (show (n:ℝ)+1 ≠ 0 by positivity)]
    push_cast
    linarith only [Nat.floor_le (show 0 ≤ ((n:ℝ)+1)*k by positivity)]

lemma kernel_upper :
    let w (n : ℕ) : ℝ := (n : ℝ) ^ (5/3 : ℝ)
    let K : ℕ → ℕ → ℝ := fun (a b : ℕ) =>
      (2 * (b : ℝ)^3 - (b : ℝ)^3 * w b / w (a+b) -
        (if a < b then ((b-a : ℕ) : ℝ)^3 * w b / w (b-a) else 0)) /
      (2 * (a : ℝ) * (b : ℝ)^2)
    ∀ a b d u v c : ℕ, 0 < a → 0 < b → 0 < d →
      u^3*(a+b)^5 ≤ d^3*b^5 →
      v^3*b^4 ≤ d^3*(b-a)^4 →
      2*b*d ≤ 2*a*c + b*(u+v) →
      K a b ≤ (c:ℝ)/(d:ℝ) := by
  intro w K a b d u v c ha hb hd hu hv hc
  let x := ((b : ℝ) / ((a+b : ℕ) : ℝ)) ^ (5/3 : ℝ)
  let y := (((b-a : ℕ) : ℝ) / (b : ℝ)) ^ (4/3 : ℝ)
  obtain ⟨hx, hy, hx3, hy3, _, heq⟩ := kernel_components a b ha hb
  have hu' := (cube_test u d (a+b) b 5 (by omega) x hx hx3).mp hu
  have hv' := (cube_test v d b (b-a) 4 hb y hy hy3).mp hv
  have hb' : 0 ≤ (b:ℝ) := by positivity
  have hc' : 2*(b:ℝ)*d ≤ 2*(a:ℝ)*c + (b:ℝ)*((u:ℝ)+v) := by exact_mod_cast hc
  have he : 2*(b:ℝ) = 2*(a:ℝ)*K a b + (b:ℝ)*(x+y) := heq
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < 2*(a:ℝ) by positivity)
  linarith only [congrArg (fun z : ℝ => z * d) he, hc',
    mul_le_mul_of_nonneg_left (add_le_add hu' hv') hb']

-- The two downward roundings lose less than 2b in the linear constraint.
-- Adding b+1 to the rounded kernel pays for both losses since a ≥ 1.
lemma rounded_linear (a b d : ℕ) (ha : 0 < a) (k x y : ℝ)
    (he : 2*(b:ℝ) = 2*(a:ℝ)*k + (b:ℝ)*(x+y)) :
    2*b*d ≤ 2*a*(⌊(d:ℝ)*k⌋₊ + b + 1) + b*(⌊(d:ℝ)*x⌋₊ + ⌊(d:ℝ)*y⌋₊) := by
  rw [← Nat.cast_le (α := ℝ)]
  push_cast
  have hab : (b:ℝ) ≤ (a:ℝ)*b := by
    exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast ha)
  have h₁ := mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one ((d:ℝ)*k)).le
    (show 0 ≤ 2*(a:ℝ) by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (add_le_add
    (Nat.lt_floor_add_one ((d:ℝ)*x)).le (Nat.lt_floor_add_one ((d:ℝ)*y)).le)
    (show 0 ≤ (b:ℝ) by positivity)
  linarith only [hab, h₁, h₂, congrArg (fun z : ℝ => z * d) he]

lemma kernel_rounding :
    let w (n : ℕ) : ℝ := (n : ℝ) ^ (5/3 : ℝ)
    let K : ℕ → ℕ → ℝ := fun (a b : ℕ) =>
      (2 * (b : ℝ)^3 - (b : ℝ)^3 * w b / w (a+b) -
        (if a < b then ((b-a : ℕ) : ℝ)^3 * w b / w (b-a) else 0)) /
      (2 * (a : ℝ) * (b : ℝ)^2)
    ∃ C U V : ℕ → ℕ → ℕ → ℕ,
      (∀ n : ℕ, ∀ a b : ℕ, 0 < a → 0 < b →
        (U n a b)^3*(a+b)^5 ≤ (n+1)^3*b^5 ∧
        (V n a b)^3*b^4 ≤ (n+1)^3*(b-a)^4 ∧
        2*b*(n+1) ≤ 2*a*C n a b + b*(U n a b + V n a b)) ∧
      (∀ a b : ℕ, 0 < a → 0 < b →
        Filter.Tendsto (fun n : ℕ => (C n a b : ℝ) / ((n:ℝ)+1)) Filter.atTop (nhds (K a b))) := by
  intro w K
  let x (a b : ℕ) := ((b : ℝ) / ((a+b : ℕ) : ℝ)) ^ (5/3 : ℝ)
  let y (a b : ℕ) := (((b-a : ℕ) : ℝ) / (b : ℝ)) ^ (4/3 : ℝ)
  refine ⟨fun n a b => ⌊((n+1 : ℕ):ℝ)*K a b⌋₊ + b + 1,
    fun n a b => ⌊((n+1 : ℕ):ℝ)*x a b⌋₊,
    fun n a b => ⌊((n+1 : ℕ):ℝ)*y a b⌋₊, ?_, ?_⟩
  · intro n a b ha hb
    obtain ⟨hx, hy, hx3, hy3, _, heq⟩ := kernel_components a b ha hb
    refine ⟨?_, ?_, rounded_linear a b (n+1) ha (K a b) (x a b) (y a b) heq⟩
    · apply (cube_test _ (n+1) (a+b) b 5 (by omega) (x a b) hx hx3).mpr
      exact Nat.floor_le (mul_nonneg (by positivity) hx)
    · apply (cube_test _ (n+1) b (b-a) 4 hb (y a b) hy hy3).mpr
      exact Nat.floor_le (mul_nonneg (by positivity) hy)
  · intro a b ha hb
    obtain ⟨_, _, _, _, hk, _⟩ := kernel_components a b ha hb
    simpa only [Nat.cast_add, Nat.cast_one] using rounded_limit b (K a b) hk

end DiscretePeng

end

section

namespace DiscretePeng

open Filter

lemma matrix_rounding (J : Finset ℕ) (P : ℕ → ℕ → ℝ)
    (h0 : ∀ i ∈ J, ∀ j ∈ J, 0 ≤ P i j)
    (hs : ∀ i ∈ J, ∀ j ∈ J, P i j = P j i)
    (hb : ∀ i ∈ J, ∀ j ∈ J, P i j ^ 2 ≤ P i i * P j j) :
    ∃ Q : ℕ → ℕ → ℕ → ℕ, (∀ n, ∀ i ∈ J, 0 < Q n i i) ∧
      (∀ n, ∀ i ∈ J, ∀ j ∈ J, Q n i j = Q n j i) ∧
      (∀ n, ∀ i ∈ J, ∀ j ∈ J, Q n i j ^ 2 ≤ Q n i i * Q n j j) ∧
      (∀ i ∈ J, ∀ j ∈ J, Filter.Tendsto (fun n : ℕ => (Q n i j : ℝ) / ((n:ℝ)+1))
        Filter.atTop (nhds (P i j))) := by
  let Q := fun (n i j : ℕ) =>
    if i = j then ⌊P i j * ((n : ℝ) + 1)⌋₊ + 1 else ⌊P i j * ((n : ℝ) + 1)⌋₊
  have hd (n i : ℕ) : P i i * ((n : ℝ) + 1) ≤ (Q n i i : ℝ) := by
    simp only [Q, if_pos rfl, Nat.cast_add, Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  refine ⟨Q, ?_, ?_, ?_, ?_⟩
  · intro n i _
    simp [Q]
  · intro n i hi j hj
    simp only [Q, hs i hi j hj, eq_comm (a := i) (b := j)]
  · intro n i hi j hj
    by_cases he : i = j
    · subst j
      exact le_of_eq (sq _)
    have hn : 0 ≤ (n : ℝ) + 1 := by positivity
    have hu : (Q n i j : ℝ) ≤ P i j * ((n : ℝ) + 1) := by
      simp only [Q, if_neg he]
      exact Nat.floor_le (mul_nonneg (h0 i hi j hj) hn)
    have hh : (Q n i j : ℝ) ^ 2 ≤ (Q n i i : ℝ) * (Q n j j : ℝ) := by
      calc
        _ ≤ (P i j * ((n : ℝ) + 1)) ^ 2 := pow_le_pow_left₀ (by positivity) hu 2
        _ = P i j ^ 2 * ((n : ℝ) + 1) ^ 2 := mul_pow _ _ _
        _ ≤ P i i * P j j * ((n : ℝ) + 1) ^ 2 :=
          mul_le_mul_of_nonneg_right (hb i hi j hj) (sq_nonneg _)
        _ = (P i i * ((n : ℝ) + 1)) * (P j j * ((n : ℝ) + 1)) := by ring
        _ ≤ _ := mul_le_mul (hd n i) (hd n j) (mul_nonneg (h0 j hj j hj) hn) (by positivity)
    exact_mod_cast hh
  · intro i hi j hj
    have ht : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    have hf : Tendsto (fun n : ℕ =>
        (⌊P i j * ((n : ℝ) + 1)⌋₊ : ℝ) / ((n : ℝ) + 1)) atTop (nhds (P i j)) :=
      (tendsto_nat_floor_mul_div_atTop (h0 i hi j hj)).comp ht
    by_cases he : i = j
    · simpa only [Q, if_pos he, Nat.cast_add, Nat.cast_one, add_div, add_zero] using
        hf.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    · simpa only [Q, if_neg he] using hf

lemma square_rounding (J : Finset ℕ) (P : ℕ → ℕ → ℝ)
    (h0 : ∀ i ∈ J, ∀ j ∈ J, 0 ≤ P i j)
    (hs : ∀ i ∈ J, ∀ j ∈ J, P i j = P j i)
    (hb : ∀ i ∈ J, ∀ j ∈ J, P i j ^ 2 ≤ P i i * P j j) :
    ∃ Q : ℕ → ℕ → ℕ → ℕ, (∀ n, ∀ i ∈ J, 0 < Q n i i) ∧
      (∀ n, ∀ i ∈ J, ∀ j ∈ J, Q n i j = Q n j i) ∧
      (∀ n, ∀ i ∈ J, ∀ j ∈ J, Q n i j ^ 2 ≤ Q n i i * Q n j j) ∧
      (∀ i ∈ J, ∀ j ∈ J, Filter.Tendsto
        (fun n : ℕ => ((Q n i j ^ 2 : ℕ) : ℝ) / ((n : ℝ) + 1) ^ 2)
        Filter.atTop (nhds (P i j))) := by
  have hroot (i : ℕ) (hi : i ∈ J) (j : ℕ) (hj : j ∈ J) :
      Real.sqrt (P i j) ^ 2 ≤ Real.sqrt (P i i) * Real.sqrt (P j j) := by
    have h := Real.sqrt_le_sqrt (hb i hi j hj)
    rw [Real.sqrt_sq (h0 i hi j hj), Real.sqrt_mul (h0 i hi i hi)] at h
    rw [Real.sq_sqrt (h0 i hi j hj)]
    exact h
  obtain ⟨Q, hp, hsym, hpair, hlim⟩ :=
    matrix_rounding J (fun i j => Real.sqrt (P i j))
      (fun _ _ _ _ => Real.sqrt_nonneg _)
      (fun i hi j hj => congrArg Real.sqrt (hs i hi j hj)) hroot
  refine ⟨Q, hp, hsym, hpair, ?_⟩
  · intro i hi j hj
    simpa only [Nat.cast_pow, div_pow, Real.sq_sqrt (h0 i hi j hj)] using
      (hlim i hi j hj).pow 2

end DiscretePeng

end

section

open Finset OMA.R_arxiv_2606_27606_R1_H3_R1_H2_R1

namespace DiscretePeng

lemma nat_scaling (J : Finset ℕ) (k d : ℕ) (hd : 0 < d) (e : ℝ) (he : 0 < e)
    (C Q : ℕ → ℕ → ℕ) :
    let costN (P : ℕ → ℕ → ℕ) (k : ℕ) :=
      ∑ i ∈ J, ∑ j ∈ J, ((if i+j = k then P i j else 0) +
        (if (i-j)+(j-i) = k then P i j else 0))
    let payN (K P : ℕ → ℕ → ℕ) (k : ℕ) :=
      ∑ i ∈ J, (K k i * P i i + 2 * K i k * P i k)
    let cost (P : ℕ → ℕ → ℝ) (k : ℕ) :=
      ∑ i ∈ J, ∑ j ∈ J, ((if i+j = k then P i j else 0) +
        (if (i-j)+(j-i) = k then P i j else 0))
    let pay (K P : ℕ → ℕ → ℝ) (k : ℕ) :=
      ∑ i ∈ J, (K k i * P i i + 2 * K i k * P i k)
    (d * costN Q k ≤ payN C Q k) ↔
      (cost (fun i j => (Q i j : ℝ)/e) k ≤
        pay (fun i j => (C i j : ℝ)/(d:ℝ)) (fun i j => (Q i j : ℝ)/e) k) := by
  intro costN payN cost pay
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hcost : cost (fun i j => (Q i j : ℝ)/e) k = (costN Q k : ℝ) / e := by
    simp only [cost, costN, Nat.cast_sum, div_eq_mul_inv, sum_mul]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    split_ifs <;> simp [add_mul]
  have hpay : pay (fun i j => (C i j : ℝ)/(d:ℝ)) (fun i j => (Q i j : ℝ)/e) k =
      (payN C Q k : ℝ)/((d:ℝ)*e) := by
    simp only [pay, payN, Nat.cast_sum, div_eq_mul_inv, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    push_cast
    rw [mul_inv]
    ring
  rw [hcost, hpay, le_div_iff₀ (mul_pos hd' he)]
  rw [show ((costN Q k : ℝ) / e) * (d * e) = d * (costN Q k : ℝ) by field_simp]
  norm_cast

end DiscretePeng

end

section

open Filter
open Finset OMA.R_arxiv_2606_27606_R1_H3_R1_H2_R1

namespace DiscretePeng

lemma dual_limit (J : Finset ℕ) (K P : ℕ → ℕ → ℝ) (B Q : ℕ → ℕ → ℕ → ℝ)
    (hK : ∀ i ∈ J, ∀ j ∈ J, Tendsto (fun n => B n i j) atTop (nhds (K i j)))
    (hP : ∀ i ∈ J, ∀ j ∈ J, Tendsto (fun n => Q n i j) atTop (nhds (P i j))) :
    let cost (P : ℕ → ℕ → ℝ) (k : ℕ) :=
      ∑ i ∈ J, ∑ j ∈ J, ((if i+j = k then P i j else 0) +
        (if (i-j)+(j-i) = k then P i j else 0))
    let pay (K P : ℕ → ℕ → ℝ) (k : ℕ) :=
      ∑ i ∈ J, (K k i * P i i + 2 * K i k * P i k)
    (∀ᶠ n in atTop, ∃ k ∈ J, cost (Q n) k ≤ pay (B n) (Q n) k) →
    ∃ k ∈ J, cost P k ≤ pay K P k := by
  intro cost pay h
  by_contra! bad
  have ev : ∀ᶠ n in atTop, ∀ k ∈ J, pay (B n) (Q n) k < cost (Q n) k := by
    rw [eventually_all_finset]
    intro k hk
    have hl : Tendsto (fun n => pay (B n) (Q n) k) atTop (nhds (pay K P k)) := by
      unfold pay
      refine tendsto_finsetSum J fun i hi => ?_
      exact ((hK k hk i hi).mul (hP i hi i hi)).add
        ((tendsto_const_nhds.mul (hK i hi k hk)).mul (hP i hi k hk))
    have hr : Tendsto (fun n => cost (Q n) k) atTop (nhds (cost P k)) := by
      unfold cost
      refine tendsto_finsetSum J fun i hi => tendsto_finsetSum J fun j hj => ?_
      apply Tendsto.add
      · by_cases he : i+j = k
        · simpa only [if_pos he] using hP i hi j hj
        · simp only [if_neg he]
          exact tendsto_const_nhds
      · by_cases he : (i-j)+(j-i) = k
        · simpa only [if_pos he] using hP i hi j hj
        · simp only [if_neg he]
          exact tendsto_const_nhds
    exact hl.eventually_lt hr (bad k hk)
  obtain ⟨n, ⟨k,hk,hle⟩, hbad⟩ := (h.and ev).exists
  exact (hbad k hk).not_ge hle

end DiscretePeng

end

section

open Filter
open Finset OMA.R_arxiv_2606_27606_R1_H3_R1_H2_R1

namespace DiscretePeng

lemma natural_implies_real (J : Finset ℕ) (hp : 0 ∉ J) :
    let w (n : ℕ) : ℝ := (n : ℝ) ^ (5/3 : ℝ)
    let K : ℕ → ℕ → ℝ := fun (a b : ℕ) =>
      (2 * (b : ℝ)^3 - (b : ℝ)^3 * w b / w (a+b) -
        (if a < b then ((b-a : ℕ) : ℝ)^3 * w b / w (b-a) else 0)) /
      (2 * (a : ℝ) * (b : ℝ)^2)
    let costN (P : ℕ → ℕ → ℕ) (k : ℕ) :=
      ∑ i ∈ J, ∑ j ∈ J, ((if i+j = k then P i j else 0) +
        (if (i-j)+(j-i) = k then P i j else 0))
    let payN (K P : ℕ → ℕ → ℕ) (k : ℕ) :=
      ∑ i ∈ J, (K k i * P i i + 2 * K i k * P i k)
    let cost (P : ℕ → ℕ → ℝ) (k : ℕ) :=
      ∑ i ∈ J, ∑ j ∈ J, ((if i+j = k then P i j else 0) +
        (if (i-j)+(j-i) = k then P i j else 0))
    let pay (P : ℕ → ℕ → ℝ) (k : ℕ) :=
      ∑ i ∈ J, (K k i * P i i + 2 * K i k * P i k)
    (∀ d : ℕ, 0 < d → ∀ C U V B : ℕ → ℕ → ℕ,
      (∀ a ∈ J, ∀ b ∈ J,
        (U a b)^3*(a+b)^5 ≤ d^3*b^5 ∧ (V a b)^3*b^4 ≤ d^3*(b-a)^4 ∧
        2*b*d ≤ 2*a*C a b + b*(U a b + V a b)) →
      (∀ i ∈ J, i ≤ d ∧ B i i ≤ d) →
      (∀ i ∈ J, 0 < B i i) →
      (∀ i ∈ J, ∀ j ∈ J, B i j = B j i) →
      (∀ i ∈ J, ∀ j ∈ J, B i j ^ 2 ≤ B i i * B j j) →
      ∃ k ∈ J, d * costN (fun i j => B i j ^ 2) k ≤ payN C (fun i j => B i j ^ 2) k) →
    (∀ P : ℕ → ℕ → ℝ, (∀ i ∈ J, ∀ j ∈ J, 0 ≤ P i j) →
       (∀ i ∈ J, ∀ j ∈ J, P i j = P j i) →
       (∀ i ∈ J, ∀ j ∈ J, P i j ^ 2 ≤ P i i * P j j) →
       ∃ k ∈ J, cost P k ≤ pay P k) := by
  intro w K costN payN cost pay hc P hP hs hb
  have pos : ∀ i ∈ J, 0 < i := fun i hi => Nat.pos_of_ne_zero (fun h => hp (h ▸ hi))
  obtain ⟨C,U,V,hc₁,hc₂⟩ := kernel_rounding
  obtain ⟨B,hb₁,hb₂,hb₃,hb₄⟩ := square_rounding J P hP hs hb
  let S (m i j : ℕ) : ℝ := ((B m i j ^ 2 : ℕ) : ℝ) / ((m : ℝ)+1) ^ 2
  let T (n i j : ℕ) : ℝ := (C n i j : ℝ) / ((n:ℝ)+1)
  refine dual_limit J K P (fun _ => K) S (fun _ _ _ _ => tendsto_const_nhds) hb₄ ?_
  refine Eventually.of_forall fun m => ?_
  refine dual_limit J K (S m) T (fun _ => S m)
    (fun i hi j hj => hc₂ i j (pos i hi) (pos j hj))
    (fun _ _ _ _ => tendsto_const_nhds) ?_
  have large : ∀ᶠ n : ℕ in atTop, ∀ i ∈ J, i ≤ n+1 ∧ B m i i ≤ n+1 := by
    rw [eventually_all_finset]
    intro i _
    exact (eventually_ge_atTop (max i (B m i i))).mono fun n hn => by omega
  refine large.mono fun n hn => ?_
  obtain ⟨k,hk,hineq⟩ := hc (n+1) (Nat.succ_pos _) (C n) (U n) (V n) (B m)
    (fun i hi j hj => hc₁ n i j (pos i hi) (pos j hj)) hn (hb₁ m) (hb₂ m) (hb₃ m)
  refine ⟨k,hk,?_⟩
  have hr := (nat_scaling J k (n+1) (Nat.succ_pos _) (((m:ℝ)+1)^2) (by positivity)
    (C n) (fun i j => B m i j ^ 2)).mp hineq
  simp only [Nat.cast_add, Nat.cast_one] at hr
  exact hr

theorem natural_suffices (J : Finset ℕ) (hp : 0 ∉ J) :
    let w (n : ℕ) : ℝ := (n : ℝ) ^ (5/3 : ℝ)
    let K : ℕ → ℕ → ℝ := fun (a b : ℕ) =>
      (2 * (b : ℝ)^3 - (b : ℝ)^3 * w b / w (a+b) -
        (if a < b then ((b-a : ℕ) : ℝ)^3 * w b / w (b-a) else 0)) /
      (2 * (a : ℝ) * (b : ℝ)^2)
    let costN (P : ℕ → ℕ → ℕ) (k : ℕ) :=
      ∑ i ∈ J, ∑ j ∈ J, ((if i+j = k then P i j else 0) +
        (if (i-j)+(j-i) = k then P i j else 0))
    let payN (K P : ℕ → ℕ → ℕ) (k : ℕ) :=
      ∑ i ∈ J, (K k i * P i i + 2 * K i k * P i k)
    (∀ d : ℕ, 0 < d → ∀ C U V B : ℕ → ℕ → ℕ,
      (∀ a ∈ J, ∀ b ∈ J,
        (U a b)^3*(a+b)^5 ≤ d^3*b^5 ∧ (V a b)^3*b^4 ≤ d^3*(b-a)^4 ∧
        2*b*d ≤ 2*a*C a b + b*(U a b + V a b)) →
      (∀ i ∈ J, i ≤ d ∧ B i i ≤ d) →
      (∀ i ∈ J, 0 < B i i) →
      (∀ i ∈ J, ∀ j ∈ J, B i j = B j i) →
      (∀ i ∈ J, ∀ j ∈ J, B i j ^ 2 ≤ B i i * B j j) →
      ∃ k ∈ J, d * costN (fun i j => B i j ^ 2) k ≤ payN C (fun i j => B i j ^ 2) k) →
    ∃ h : ℕ → ℝ, (∀ i, 0 ≤ h i) ∧ (∀ i, i ∉ J → h i = 0) ∧ (∃ i ∈ J, 0 < h i) ∧
      ∀ y : ℕ → ℝ, (∀ i ∈ J, 0 ≤ y i) →
      let M (i j : ℕ) := K i j * h j + K j i * h i - h (i+j) - h ((i-j)+(j-i))
      0 ≤ (∑ i ∈ J, ∑ j ∈ J, (K j i * h j * y i ^ 2 +
        (if i = j then M i j else min 0 (M i j)) * y i * y j)) := by
  intro w K costN payN hc
  exact dual_suffices J K (natural_implies_real J hp hc)

end DiscretePeng

end

section

open Finset OMA.R_arxiv_2606_27606_R1_H3_R1_H2_R1

namespace DiscretePeng

lemma mask_comparison (J : Finset ℕ) (K P : ℕ → ℕ → ℝ)
    (y : ℕ → ℝ) (hs : ∀ i ∈ J, ∀ j ∈ J, P i j = P j i)
    (hd : ∀ i ∈ J, P i i = y i^2)
    (hb : ∀ i ∈ J, ∀ j ∈ J, 0 ≤ P i j ∧ P i j ≤ y i * y j) :
    let cost (P : ℕ → ℕ → ℝ) (k : ℕ) :=
      ∑ i ∈ J, ∑ j ∈ J, ((if i+j = k then P i j else 0) +
        (if (i-j)+(j-i) = k then P i j else 0))
    let pay (P : ℕ → ℕ → ℝ) (k : ℕ) :=
      ∑ i ∈ J, (K k i * P i i + 2 * K i k * P i k)
    (∃ h : ℕ → ℝ, (∀ i, 0 ≤ h i) ∧ (∀ i, i ∉ J → h i = 0) ∧ (∃ i ∈ J, 0 < h i) ∧
      let M (i j : ℕ) := K i j * h j + K j i * h i - h (i+j) - h ((i-j)+(j-i))
      0 ≤ (∑ i ∈ J, ∑ j ∈ J, (K j i * h j * y i ^ 2 +
        (if i = j then M i j else min 0 (M i j)) * y i * y j))) → ∃ k ∈ J, cost P k ≤ pay P k := by
  intro cost pay hg
  obtain ⟨h,hh,h0,⟨k,hk,hpos⟩,hint⟩ := hg
  let M (i j : ℕ) := K i j * h j + K j i * h i - h (i+j) - h ((i-j)+(j-i))
  have hclip (i : ℕ) (hi : i ∈ J) (j : ℕ) (hj : j ∈ J) :
      (if i = j then M i j else min 0 (M i j)) * y i * y j ≤ M i j * P i j := by
    rw [mul_assoc]
    by_cases hne : i = j
    · subst j
      rw [if_pos rfl, hd i hi, pow_two]
    rw [if_neg hne]
    exact (mul_le_mul_of_nonpos_left (hb i hi j hj).2 (min_le_left 0 (M i j))).trans
      (mul_le_mul_of_nonneg_right (min_le_right 0 (M i j)) (hb i hi j hj).1)
  have havg : 0 ≤ ∑ k ∈ J, h k * (pay P k - cost P k) := by
    refine LE.le.trans_eq (hint.trans ?_) (axis_evaluation J K P hs h h0).symm
    refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
    rw [hd i hi]
    exact add_le_add le_rfl (hclip i hi j hj)
  by_contra! hneg
  apply (not_lt_of_ge havg)
  refine sum_neg' (fun i hi => mul_nonpos_of_nonneg_of_nonpos (hh i)
    (sub_nonpos.mpr (hneg i hi).le)) ?_
  exact ⟨k,hk,mul_neg_of_pos_of_neg hpos (sub_neg.mpr (hneg k hk))⟩

lemma real_implies_natural (J : Finset ℕ) (hp : 0 ∉ J) :
    let w (n : ℕ) : ℝ := (n : ℝ) ^ (5/3 : ℝ)
    let K : ℕ → ℕ → ℝ := fun (a b : ℕ) =>
      (2 * (b : ℝ)^3 - (b : ℝ)^3 * w b / w (a+b) -
        (if a < b then ((b-a : ℕ) : ℝ)^3 * w b / w (b-a) else 0)) /
      (2 * (a : ℝ) * (b : ℝ)^2)
    let costN (P : ℕ → ℕ → ℕ) (k : ℕ) :=
      ∑ i ∈ J, ∑ j ∈ J, ((if i+j = k then P i j else 0) +
        (if (i-j)+(j-i) = k then P i j else 0))
    let payN (K P : ℕ → ℕ → ℕ) (k : ℕ) :=
      ∑ i ∈ J, (K k i * P i i + 2 * K i k * P i k)
    (∀ y : ℕ → ℝ, (∀ i ∈ J, 0 < y i) → (∀ i, i ∉ J → y i = 0) →
    (∃ h : ℕ → ℝ, (∀ i, 0 ≤ h i) ∧ (∀ i, i ∉ J → h i = 0) ∧ (∃ i ∈ J, 0 < h i) ∧
      let M (i j : ℕ) := K i j * h j + K j i * h i - h (i+j) - h ((i-j)+(j-i))
      0 ≤ (∑ i ∈ J, ∑ j ∈ J, (K j i * h j * y i ^ 2 +
        (if i = j then M i j else min 0 (M i j)) * y i * y j)))) →
    (∀ d : ℕ, 0 < d → ∀ C U V B : ℕ → ℕ → ℕ,
      (∀ a ∈ J, ∀ b ∈ J,
        (U a b)^3*(a+b)^5 ≤ d^3*b^5 ∧ (V a b)^3*b^4 ≤ d^3*(b-a)^4 ∧
        2*b*d ≤ 2*a*C a b + b*(U a b + V a b)) →
      (∀ i ∈ J, i ≤ d ∧ B i i ≤ d) →
      (∀ i ∈ J, 0 < B i i) →
      (∀ i ∈ J, ∀ j ∈ J, B i j = B j i) →
      (∀ i ∈ J, ∀ j ∈ J, B i j ^ 2 ≤ B i i * B j j) →
      ∃ k ∈ J, d * costN (fun i j => B i j ^ 2) k ≤ payN C (fun i j => B i j ^ 2) k) := by
  intro w K costN payN hg d hd C U V B hk _ hB hs hb
  let y (i : ℕ) := if i ∈ J then (B i i : ℝ) else 0
  let Q (i j : ℕ) := B i j ^ 2
  let P (i j : ℕ) := (Q i j : ℝ)/1
  have hy (i : ℕ) (hi : i ∈ J) : y i = (B i i : ℝ) := if_pos hi
  have hypos (i : ℕ) (hi : i ∈ J) : 0 < y i := by
    rw [hy i hi]
    exact_mod_cast hB i hi
  have hsym (i : ℕ) (hi : i ∈ J) (j : ℕ) (hj : j ∈ J) : P i j = P j i := by
    dsimp only [P,Q]
    rw [hs i hi j hj]
  have hdiag (i : ℕ) (hi : i ∈ J) : P i i = y i ^ 2 := by simp [P,Q,hy i hi]
  have hbox (i : ℕ) (hi : i ∈ J) (j : ℕ) (hj : j ∈ J) :
      0 ≤ P i j ∧ P i j ≤ y i * y j := by
    simp only [P,Q,hy i hi,hy j hj,div_one]
    exact ⟨by positivity, by exact_mod_cast hb i hi j hj⟩
  obtain ⟨k,hj,hle⟩ := mask_comparison J K P y hsym hdiag hbox
    (hg y hypos (fun _ hi => if_neg hi))
  have pos : ∀ i ∈ J, 0 < i := fun i hi => Nat.pos_of_ne_zero (fun h => hp (h ▸ hi))
  have hupper (i : ℕ) (hi : i ∈ J) (j : ℕ) (hj : j ∈ J) :
      K i j ≤ (C i j : ℝ) / (d:ℝ) := by
    obtain ⟨u,v,l⟩ := hk i hi j hj
    exact kernel_upper i j d (U i j) (V i j) (C i j) (pos i hi) (pos j hj) hd u v l
  refine ⟨k,hj,(nat_scaling J k d hd 1 zero_lt_one C Q).mpr (hle.trans ?_)⟩
  refine sum_le_sum fun i hi => add_le_add ?_ ?_
  · exact mul_le_mul_of_nonneg_right (hupper k hj i hi) (hbox i hi i hi).1
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (hupper i hi k hj) (by norm_num)) (hbox i hi k hj).1

end DiscretePeng

end

section

open Finset

namespace DiscretePeng

theorem integer_criterion (J : Finset ℕ) (hp : 0 ∉ J) :
    let w (n : ℕ) : ℝ := (n : ℝ) ^ (5/3 : ℝ)
    let K : ℕ → ℕ → ℝ := fun (a b : ℕ) =>
      (2 * (b : ℝ)^3 - (b : ℝ)^3 * w b / w (a+b) -
        (if a < b then ((b-a : ℕ) : ℝ)^3 * w b / w (b-a) else 0)) /
      (2 * (a : ℝ) * (b : ℝ)^2)
    let costN (P : ℕ → ℕ → ℕ) (k : ℕ) :=
      ∑ i ∈ J, ∑ j ∈ J, ((if i+j = k then P i j else 0) +
        (if (i-j)+(j-i) = k then P i j else 0))
    let payN (K P : ℕ → ℕ → ℕ) (k : ℕ) :=
      ∑ i ∈ J, (K k i * P i i + 2 * K i k * P i k)
    (∀ y : ℕ → ℝ, (∀ i ∈ J, 0 < y i) → (∀ i, i ∉ J → y i = 0) →
    (∃ h : ℕ → ℝ, (∀ i, 0 ≤ h i) ∧ (∀ i, i ∉ J → h i = 0) ∧ (∃ i ∈ J, 0 < h i) ∧
      let M (i j : ℕ) := K i j * h j + K j i * h i - h (i+j) - h ((i-j)+(j-i))
      0 ≤ (∑ i ∈ J, ∑ j ∈ J, (K j i * h j * y i ^ 2 +
        (if i = j then M i j else min 0 (M i j)) * y i * y j)))) ↔
    (∀ d : ℕ, 0 < d → ∀ C U V B : ℕ → ℕ → ℕ,
      (∀ a ∈ J, ∀ b ∈ J,
        (U a b)^3*(a+b)^5 ≤ d^3*b^5 ∧ (V a b)^3*b^4 ≤ d^3*(b-a)^4 ∧
        2*b*d ≤ 2*a*C a b + b*(U a b + V a b)) →
      (∀ i ∈ J, i ≤ d ∧ B i i ≤ d) →
      (∀ i ∈ J, 0 < B i i) →
      (∀ i ∈ J, ∀ j ∈ J, B i j = B j i) →
      (∀ i ∈ J, ∀ j ∈ J, B i j ^ 2 ≤ B i i * B j j) →
      ∃ k ∈ J, d * costN (fun i j => B i j ^ 2) k ≤ payN C (fun i j => B i j ^ 2) k) := by
  intro w K costN payN
  refine ⟨real_implies_natural J hp, ?_⟩
  intro hc y hy _
  obtain ⟨h,hn,h0,hp',hv⟩ := natural_suffices J hp hc
  exact ⟨h,hn,h0,hp',hv y (fun i hi => (hy i hi).le)⟩

theorem common_clipped_direction (J : Finset ℕ) (hp : 0 ∉ J) :
    let w (n : ℕ) : ℝ := (n : ℝ) ^ (5/3 : ℝ)
    let K : ℕ → ℕ → ℝ := fun (a b : ℕ) =>
      (2 * (b : ℝ)^3 - (b : ℝ)^3 * w b / w (a+b) -
        (if a < b then ((b-a : ℕ) : ℝ)^3 * w b / w (b-a) else 0)) /
      (2 * (a : ℝ) * (b : ℝ)^2)
    (∀ y : ℕ → ℝ, (∀ i ∈ J, 0 < y i) → (∀ i, i ∉ J → y i = 0) →
    (∃ h : ℕ → ℝ, (∀ i, 0 ≤ h i) ∧ (∀ i, i ∉ J → h i = 0) ∧ (∃ i ∈ J, 0 < h i) ∧
      let M (i j : ℕ) := K i j * h j + K j i * h i - h (i+j) - h ((i-j)+(j-i))
      0 ≤ (∑ i ∈ J, ∑ j ∈ J, (K j i * h j * y i ^ 2 +
        (if i = j then M i j else min 0 (M i j)) * y i * y j)))) →
    ∃ h : ℕ → ℝ, (∀ i, 0 ≤ h i) ∧ (∀ i, i ∉ J → h i = 0) ∧ (∃ i ∈ J, 0 < h i) ∧
      ∀ y : ℕ → ℝ, (∀ i ∈ J, 0 ≤ y i) →
      let M (i j : ℕ) := K i j * h j + K j i * h i - h (i+j) - h ((i-j)+(j-i))
      0 ≤ (∑ i ∈ J, ∑ j ∈ J, (K j i * h j * y i ^ 2 +
        (if i = j then M i j else min 0 (M i j)) * y i * y j)) := by
  intro w K h
  exact natural_suffices J hp (real_implies_natural J hp h)

end DiscretePeng

end

section

open Finset Filter

namespace DiscretePeng

lemma cube_test_upper (n d p q k : ℕ) (hp : 0 < p) (x : ℝ) (hx : 0 ≤ x)
    (he : x^3 * (p:ℝ)^k = (q:ℝ)^k) :
    d^3 * q^k ≤ n^3 * p^k ↔ (d:ℝ)*x ≤ (n:ℝ) := by
  rw [← Nat.cast_le (α := ℝ)]
  simp only [Nat.cast_mul, Nat.cast_pow]
  rw [← he, ← mul_assoc, ← mul_pow, mul_le_mul_iff_left₀ (by positivity)]
  exact pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide)

lemma gap_power (a : ℕ) (ha : 0 < a) :
    let r := 1 / (a:ℝ)^(2/3:ℝ)
    0 ≤ r ∧ r^3 * (a:ℝ)^2 = ((1:ℕ):ℝ)^2 := by
  intro r
  unfold r
  refine ⟨by positivity, ?_⟩
  rw [div_pow, ← Real.rpow_mul_natCast (by positivity),
    show (2/3:ℝ) * (↑(3:ℕ):ℝ) = 2 by norm_num, Real.rpow_ofNat,
    div_mul_cancel₀ _ (by positivity)]
  norm_num

lemma gap_scaled (S : Finset ℕ) (i e Z : ℕ) (L R : ℕ → ℕ) (he : 0 < e) :
    9*e^2 + 4*i*Z*e < 24 * ∑ g ∈ S, L g * R g ↔
    9 + 4*(i:ℝ)*((Z:ℝ)/e) < 24 * ∑ g ∈ S, ((L g:ℝ)/e)*((R g:ℝ)/e) := by
  rw [← Nat.cast_lt (α := ℝ)]
  push_cast
  have hsum : (∑ g ∈ S, ((L g:ℝ)/e)*((R g:ℝ)/e)) =
      (∑ g ∈ S, (L g:ℝ)*(R g:ℝ))/((e:ℝ)*e) := by
    simp only [div_mul_div_comm]
    simp only [div_eq_mul_inv, sum_mul]
  rw [hsum, ← mul_div_assoc (24:ℝ), lt_div_iff₀ (by positivity)]
  have hl : (9 + 4*(i:ℝ)*((Z:ℝ)/e)) * ((e:ℝ)*e) =
      9*(e:ℝ)^2 + 4*i*Z*(e:ℝ) := by
    field_simp
  rw [hl]

lemma gap_rounded_limit (b : ℕ) (k : ℝ) (hk : 0 ≤ k) :
    Tendsto (fun n : ℕ => ((⌊((n+1 : ℕ):ℝ)*k⌋₊ - b : ℕ) : ℝ) / ((n+1 : ℕ):ℝ))
      atTop (nhds k) := by
  have hd : Tendsto (fun n : ℕ => ((n+1 : ℕ):ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.cast_le.mpr (Nat.le_succ n)) tendsto_natCast_atTop_atTop
  have hz : Tendsto (fun n : ℕ => ((b:ℝ)+1)/((n+1 : ℕ):ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hd
  have hlim : Tendsto (fun n : ℕ => k - ((b:ℝ)+1)/((n+1 : ℕ):ℝ)) atTop (nhds k) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := k)).sub hz
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds ?_ ?_
  · intro n
    dsimp only
    rw [le_div_iff₀ (by positivity), sub_mul k,
      div_mul_cancel₀ _ (show ((n+1 : ℕ):ℝ) ≠ 0 by positivity)]
    let z := ((n+1 : ℕ):ℝ)*k
    have hsub : (⌊z⌋₊ : ℝ) ≤ ((⌊z⌋₊ - b : ℕ):ℝ) + b := by
      exact_mod_cast (show ⌊z⌋₊ ≤ ⌊z⌋₊ - b + b by omega)
    unfold z at hsub
    linarith only [hsub, Nat.lt_floor_add_one (((n+1 : ℕ):ℝ)*k)]
  · intro n
    dsimp only
    rw [div_le_iff₀ (by positivity), mul_comm k]
    exact (Nat.cast_le.mpr (Nat.sub_le _ b)).trans (Nat.floor_le (by positivity))

lemma gap_strict (S : Finset ℕ) (i : ℕ) (k r : ℕ → ℝ) (z : ℝ)
    (hk : ∀ g ∈ S, 0 ≤ k g) (hr : ∀ g ∈ S, 0 ≤ r g) (hz : 0 ≤ z)
    (h : 9 + 4*(i:ℝ)*z < 24 * ∑ g ∈ S, k g*r g) :
    ∃ e : ℕ, 0 < e ∧
      9*e^2 + 4*i*(⌊(e:ℝ)*z⌋₊+1)*e <
        24 * ∑ g ∈ S, (⌊(e:ℝ)*k g⌋₊-i)*⌊(e:ℝ)*r g⌋₊ := by
  let d (n : ℕ) : ℝ := ((n+1 : ℕ):ℝ)
  have hu : Tendsto (fun n : ℕ => ((⌊d n*z⌋₊+1 : ℕ):ℝ)/d n) atTop (nhds z) := by
    simpa only [d, Nat.cast_add, Nat.cast_one, Nat.add_zero, add_zero, Nat.cast_zero] using
      rounded_limit 0 z hz
  have hs : Tendsto (fun n : ℕ => ∑ g ∈ S,
      (((⌊d n*k g⌋₊-i : ℕ):ℝ)/d n) * ((⌊d n*r g⌋₊:ℝ)/d n))
      atTop (nhds (∑ g ∈ S, k g*r g)) := by
    refine tendsto_finsetSum S fun g hg => ?_
    simpa only [d, Nat.sub_zero] using
      (gap_rounded_limit i (k g) (hk g hg)).mul (gap_rounded_limit 0 (r g) (hr g hg))
  have hlo := (tendsto_const_nhds (x := (9:ℝ))).add
    ((tendsto_const_nhds (x := 4*(i:ℝ))).mul hu)
  have hhi := (tendsto_const_nhds (x := (24:ℝ))).mul hs
  obtain ⟨n, hn⟩ := (hlo.eventually_lt hhi h).exists
  exact ⟨n+1, Nat.zero_lt_succ n,
    (gap_scaled S i (n+1) (⌊d n*z⌋₊+1) (fun g => ⌊d n*k g⌋₊-i)
      (fun g => ⌊d n*r g⌋₊) (Nat.zero_lt_succ n)).mpr hn⟩

-- A positive lower coefficient pays for rounding each of the two powers up.
-- For a zero coefficient the real lower bound follows directly from positivity.
lemma gap_kernel :
    let w (n : ℕ) : ℝ := (n : ℝ) ^ (5/3 : ℝ)
    let K : ℕ → ℕ → ℝ := fun (a b : ℕ) =>
      (2 * (b : ℝ)^3 - (b : ℝ)^3 * w b / w (a+b) -
        (if a < b then ((b-a : ℕ) : ℝ)^3 * w b / w (b-a) else 0)) /
      (2 * (a : ℝ) * (b : ℝ)^2)
    ∀ g i e : ℕ, 0 < g → 0 < i → 0 < e →
      let x := ((i : ℝ) / ((g+i : ℕ) : ℝ)) ^ (5/3 : ℝ)
      let y := (((i-g : ℕ) : ℝ) / (i : ℝ)) ^ (4/3 : ℝ)
      let l := ⌊(e:ℝ)*K g i⌋₊ - i
      let u := ⌊(e:ℝ)*x⌋₊ + 1
      let v := ⌊(e:ℝ)*y⌋₊ + 1
      (l = 0 ∨ (e^3*i^5 ≤ u^3*(g+i)^5 ∧ e^3*(i-g)^4 ≤ v^3*i^4 ∧
        2*g*l + i*(u+v) ≤ 2*i*e)) ∧
      (∀ l u v : ℕ, (l = 0 ∨ (e^3*i^5 ≤ u^3*(g+i)^5 ∧ e^3*(i-g)^4 ≤ v^3*i^4 ∧
        2*g*l + i*(u+v) ≤ 2*i*e)) → (l:ℝ)/e ≤ K g i) := by
  intro w K g i e hg hi he x y l u v
  obtain ⟨hx, hy, hx3, hy3, hk, heq⟩ := kernel_components g i hg hi
  have heq' : 2*(i:ℝ) = 2*(g:ℝ)*K g i + (i:ℝ)*(x+y) := heq
  have h₁ (m : ℕ) := cube_test_upper m e (g+i) i 5 (by omega) x hx hx3
  have h₂ (m : ℕ) := cube_test_upper m e i (i-g) 4 hi y hy hy3
  constructor
  · by_cases hl : l = 0
    · exact Or.inl hl
    refine Or.inr ⟨(h₁ u).mpr ?_, (h₂ v).mpr ?_, ?_⟩
    · simpa only [u, Nat.cast_add, Nat.cast_one] using (Nat.lt_floor_add_one ((e:ℝ)*x)).le
    · simpa only [v, Nat.cast_add, Nat.cast_one] using (Nat.lt_floor_add_one ((e:ℝ)*y)).le
    have hi' : i ≤ ⌊(e:ℝ)*K g i⌋₊ := by unfold l at hl; omega
    have hgi : (i:ℝ) ≤ (g:ℝ)*i := le_mul_of_one_le_left (by positivity) (by exact_mod_cast hg)
    have hl' := mul_le_mul_of_nonneg_left (Nat.floor_le
      (show 0 ≤ (e:ℝ)*K g i from mul_nonneg (by positivity) hk))
      (show 0 ≤ 2*(g:ℝ) by positivity)
    have huv := mul_le_mul_of_nonneg_left (add_le_add
      (Nat.floor_le (show 0 ≤ (e:ℝ)*x from mul_nonneg (by positivity) hx))
      (Nat.floor_le (show 0 ≤ (e:ℝ)*y from mul_nonneg (by positivity) hy)))
      (show 0 ≤ (i:ℝ) by positivity)
    rw [← Nat.cast_le (α := ℝ)]
    simp only [l, u, v, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hi', Nat.cast_one, Nat.cast_ofNat]
    linarith only [hgi, hl', huv, congrArg (fun z : ℝ => z * e) heq']
  · intro L U V h
    rcases h with hz | ⟨hu,hv,hl⟩
    · rw [hz, Nat.cast_zero, zero_div]
      exact hk
    have hl' : 2*(g:ℝ)*L + (i:ℝ)*((U:ℝ)+V) ≤ 2*(i:ℝ)*e := by exact_mod_cast hl
    have huv := mul_le_mul_of_nonneg_left (add_le_add ((h₁ U).mp hu) ((h₂ V).mp hv))
      (show 0 ≤ (i:ℝ) by positivity)
    rw [div_le_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ (show 0 < 2*(g:ℝ) by positivity)
    linarith only [hl', huv, congrArg (fun z : ℝ => z * e) heq']

lemma missing_integer (J : Finset ℕ) (h0 : 0 ∉ J) (hne : J.Nonempty) :
    let w (n : ℕ) : ℝ := (n : ℝ) ^ (5/3 : ℝ)
    let K : ℕ → ℕ → ℝ := fun (a b : ℕ) =>
      (2 * (b : ℝ)^3 - (b : ℝ)^3 * w b / w (a+b) -
        (if a < b then ((b-a : ℕ) : ℝ)^3 * w b / w (b-a) else 0)) /
      (2 * (a : ℝ) * (b : ℝ)^2)
    let N := J.max' hne
    let I := Icc 1 N
    let rho : ℕ → ℝ := fun j => if j ∈ I then 1 / (j : ℝ)^(2/3 : ℝ) else 0
    let b : ℕ → ℝ := fun i => 3/8 + (i : ℝ) / (6 * (N : ℝ)^(2/3 : ℝ))
    (∃ i ∈ J, b i < ∑ j ∈ I \ J, K j i * rho j) ↔
    (∃ i ∈ J, ∃ e Z : ℕ, ∃ L R U V : ℕ → ℕ, 0 < e ∧ e^3 ≤ Z^3*N^2 ∧
      (∀ g ∈ I \ J, R g ^ 3 * g^2 ≤ e^3 ∧
        (L g = 0 ∨ (e^3*i^5 ≤ U g ^ 3 * (g+i)^5 ∧
          e^3*(i-g)^4 ≤ V g ^ 3 * i^4 ∧ 2*g*L g + i*(U g + V g) ≤ 2*i*e))) ∧
      9*e^2 + 4*i*Z*e < 24 * ∑ g ∈ I \ J, L g * R g) := by
  intro w K N I rho b
  let z := 1 / (N:ℝ)^(2/3:ℝ)
  have hpos (i : ℕ) (hi : i ∈ J) : 0 < i :=
    Nat.pos_of_ne_zero (fun he => h0 (he ▸ hi))
  have hN : 0 < N := hpos N (J.max'_mem hne)
  have hg (g : ℕ) (h : g ∈ I \ J) : 0 < g :=
    (mem_Icc.mp (mem_sdiff.mp h).1).1
  have hr (g : ℕ) (h : g ∈ I \ J) :
      0 ≤ rho g ∧ (rho g)^3*(g:ℝ)^2 = ((1:ℕ):ℝ)^2 := by
    unfold rho
    rw [if_pos (mem_sdiff.mp h).1]
    exact gap_power g (hg g h)
  obtain ⟨hz, hz3⟩ := gap_power N hN
  have hZ (e Z : ℕ) : e^3 ≤ Z^3*N^2 ↔ (e:ℝ)*z ≤ (Z:ℝ) := by
    simpa only [one_pow, mul_one] using cube_test_upper Z e N 1 2 hN z hz hz3
  have hR (g : ℕ) (h : g ∈ I \ J) (e R : ℕ) :
      R^3*g^2 ≤ e^3 ↔ (R:ℝ) ≤ (e:ℝ)*rho g := by
    simpa only [one_pow, mul_one] using cube_test R e g 1 2 (hg g h) (rho g) (hr g h).1 (hr g h).2
  have hb (i : ℕ) (t : ℝ) : b i < t ↔ 9 + 4*(i:ℝ)*z < 24*t := by
    have hh : 9 + 4*(i:ℝ)*z = 24*b i := by
      unfold z b
      ring
    rw [hh, mul_lt_mul_iff_right₀ (by norm_num : (0:ℝ) < 24)]
  constructor
  · rintro ⟨i, hi, hgap⟩
    have hi' := hpos i hi
    have hk (g : ℕ) (h : g ∈ I \ J) : 0 ≤ K g i := by
      obtain ⟨_, _, _, _, hk', _⟩ := kernel_components g i (hg g h) hi'
      exact hk'
    obtain ⟨e, he, hstrict⟩ := gap_strict (I \ J) i (fun g => K g i) rho z hk
      (fun g h => (hr g h).1) hz ((hb i _).mp hgap)
    let x (g : ℕ) := ((i : ℝ) / ((g+i : ℕ) : ℝ)) ^ (5/3 : ℝ)
    let y (g : ℕ) := (((i-g : ℕ) : ℝ) / (i : ℝ)) ^ (4/3 : ℝ)
    refine ⟨i, hi, e, ⌊(e:ℝ)*z⌋₊+1, fun g => ⌊(e:ℝ)*K g i⌋₊-i,
      fun g => ⌊(e:ℝ)*rho g⌋₊, fun g => ⌊(e:ℝ)*x g⌋₊+1,
      fun g => ⌊(e:ℝ)*y g⌋₊+1, he, (hZ e _).mpr ?_, ?_, hstrict⟩
    · simpa only [Nat.cast_add, Nat.cast_one] using (Nat.lt_floor_add_one ((e:ℝ)*z)).le
    · intro g h
      exact ⟨(hR g h e _).mpr (Nat.floor_le (mul_nonneg (by positivity) (hr g h).1)),
        (gap_kernel g i e (hg g h) hi' he).1⟩
  · rintro ⟨i, hi, e, Z, L, R, U, V, he, hZ', hdata, hstrict⟩
    refine ⟨i, hi, (hb i _).mpr ?_⟩
    have hz' : z ≤ (Z:ℝ)/e := by
      rw [le_div_iff₀ (by positivity), mul_comm z]
      exact (hZ e Z).mp hZ'
    refine lt_of_le_of_lt (add_le_add le_rfl (mul_le_mul_of_nonneg_left hz' (by positivity)))
      (lt_of_lt_of_le ((gap_scaled (I \ J) i e Z L R he).mp hstrict) ?_)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine sum_le_sum fun g h => ?_
    have hl : (L g:ℝ)/e ≤ K g i :=
      (gap_kernel g i e (hg g h) (hpos i hi) he).2 (L g) (U g) (V g) (hdata g h).2
    have hR' : (R g:ℝ)/e ≤ rho g := by
      rw [div_le_iff₀ (by positivity), mul_comm (rho g)]
      exact (hR g h e (R g)).mp (hdata g h).1
    exact mul_le_mul hl hR' (by positivity) (le_trans (by positivity) hl)

end DiscretePeng

end

lemma no_wide_test (J : Finset ℕ) (hn : J.Nonempty) (B : ℕ → ℕ → ℕ)
    (hb : ∀ i ∈ J, ∀ j ∈ J, B i j ^ 2 ≤ B i i * B j j)
    (hs : J.max' hn ≤ 54 * J.min' hn) :
    let P (i j : ℕ) := B i j ^ 2
    let R (k : ℕ) := ∑ i ∈ J, ∑ j ∈ J, ((if i+j = k then P i j else 0) +
      (if (i-j)+(j-i) = k then P i j else 0))
    ¬ (∀ T : Finset ℕ, T ⊆ J → ∀ hT : T.Nonempty, ∀ r s : ℕ, 0 < r →
      (T.max' hT)^r ≤ 54^s * (T.min' hT)^r →
      6*r*(∑ i ∈ T, B i i)^2 + 10*(r+s)*(∑ i ∈ J, ∑ j ∈ J, P i j) <
      (r+s)*((∑ i ∈ J, B i i)^2 + 6*(∑ k ∈ J, R k))) := by
  intro P R hbad
  have hP : (∑ i ∈ J, ∑ j ∈ J, P i j) ≤ (∑ i ∈ J, B i i)^2 := by
    rw [sq, sum_mul_sum]
    exact sum_le_sum fun i hi => sum_le_sum (hb i hi)
  have hR : (∑ k ∈ J, R k) ≤ 2 * (∑ i ∈ J, ∑ j ∈ J, P i j) := by
    have hit (a v : ℕ) : (if a ∈ J then v else 0) ≤ v := by split <;> simp
    dsimp only [R]
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [sum_add_distrib, sum_ite_eq, sum_ite_eq, two_mul]
    exact add_le_add (hit _ _) (hit _ _)
  have htest := hbad J (Subset.refl _) hn 1 1 (by decide) (by simpa only [pow_one] using hs)
  omega

theorem main : H1 → H2 → OMA.R_arxiv_2606_27606_R1_H3_R1_H2_R1.H2 := by
  intro h₁ h₂ J hp hn N I rho b conn prim gap tri
  apply (DiscretePeng.integer_criterion J hp).mpr
  intro d hd C U V B hc hbnd hpos hs hb
  let P (i j : ℕ) := B i j ^ 2
  let R (k : ℕ) := ∑ i ∈ J, ∑ j ∈ J, ((if i+j = k then P i j else 0) +
    (if (i-j)+(j-i) = k then P i j else 0))
  let D (k : ℕ) := ∑ i ∈ J, (C k i * P i i + 2 * C i k * P i k)
  change ∃ k ∈ J, d * R k ≤ D k
  by_contra hbad
  have ht : (∑ k ∈ J, D k) < d * ∑ k ∈ J, R k := by
    rw [mul_sum]
    exact sum_lt_sum_of_nonempty hn fun k hk => lt_of_not_ge fun h => hbad ⟨k,hk,h⟩
  have hdiff : ∀ T : Finset ℕ, T ⊆ J → ∀ hT : T.Nonempty, ∀ r s : ℕ, 0 < r →
      (T.max' hT)^r ≤ 54^s * (T.min' hT)^r →
      6*r*(∑ i ∈ T, B i i)^2 + 10*(r+s)*(∑ i ∈ J, ∑ j ∈ J, P i j) <
      (r+s)*((∑ i ∈ J, B i i)^2 + 6*(∑ k ∈ J, R k)) := by
    intro T hT hne r s hr hw
    apply (Nat.mul_lt_mul_left hd).mp
    calc
      _ ≤ (r+s) * (6*(∑ k ∈ J, D k) + d*(∑ i ∈ J, B i i)^2) :=
        h₁ J hp d hd C U V B hc hs hb T hT hne r s hr hw
      _ < (r+s) * (6*(d * ∑ k ∈ J, R k) + d*(∑ i ∈ J, B i i)^2) :=
        Nat.mul_lt_mul_of_pos_left
          (Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left ht (by decide)) _) (by omega)
      _ = _ := by ring
  have hw : 54 * J.min' hn < J.max' hn :=
    lt_of_not_ge fun h => no_wide_test J hn B hb h hdiff
  exact hbad (h₂ J hp hn hw conn prim ((DiscretePeng.missing_integer J hp hn).mp gap)
    tri d hd C U V B hc hbnd hpos hs hb hdiff)

-- A counterexample to the second integer statement refutes this exact step.
theorem remaining_iff (h₁ : H1) : H2 ↔ OMA.R_arxiv_2606_27606_R1_H3_R1_H2_R1.H2 := by
  refine ⟨main h₁, ?_⟩
  intro h J hp hn N I _ conn prim gap tri d hd C U V B hc hbnd hpos hs hb P D R _
  have hy := h J hp hn conn prim ((DiscretePeng.missing_integer J hp hn).mpr gap) tri
  exact DiscretePeng.real_implies_natural J hp hy d hd C U V B hc hbnd hpos hs hb

end OMA.R_arxiv_2606_27606_R1_H3_R1_H2_R1_H2_R1
